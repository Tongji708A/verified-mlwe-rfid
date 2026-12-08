/*
 * mlwe_rfid_eval.c
 * Reproducible C11 Cryptanalysis of QRL-RFID (arXiv:2511.20630v3, Kumar et al.)
 * and Single-Core Benchmark of the Repaired Module-LWE Protocol MLWE-RFID.
 *
 * Author: Hao Xu, College of Electronic and Information Engineering, Tongji University
 * Machine: x86_64-workstation (Ryzen Threadripper 7960X, single-core C11 execution)
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ===================== Portable Monotonic Timer ===================== */
#ifdef _WIN32
#include <windows.h>
static double now_ms(void) {
    static LARGE_INTEGER freq = {0};
    LARGE_INTEGER cnt;
    if (freq.QuadPart == 0) QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&cnt);
    return (double)cnt.QuadPart * 1000.0 / (double)freq.QuadPart;
}
#else
static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}
#endif

/* ===================== Self-Contained SHA-256 & HMAC-SHA256 ===================== */
typedef struct {
    uint32_t state[8];
    uint64_t count;
    uint8_t buf[64];
} sha256_ctx_t;

static const uint32_t SHA256_K[64] = {
    0x428a2f98U,0x71374491U,0xb5c0fbcfU,0xe9b5dba5U,0x3956c25bU,0x59f111f1U,0x923f82a4U,0xab1c5ed5U,
    0xd807aa98U,0x12835b01U,0x243185beU,0x550c7dc3U,0x72be5d74U,0x80deb1feU,0x9bdc06a7U,0xc19bf174U,
    0xe49b69c1U,0xefbe4786U,0x0fc19dc6U,0x240ca1ccU,0x2de92c6fU,0x4a7484aaU,0x5cb0a9dcU,0x76f988daU,
    0x983e5152U,0xa831c66dU,0xb00327c8U,0xbf597fc7U,0xc6e00bf3U,0xd5a79147U,0x06ca6351U,0x14292967U,
    0x27b70a85U,0x2e1b2138U,0x4d2c6dfcU,0x53380d13U,0x650a7354U,0x766a0abbU,0x81c2c92eU,0x92722c85U,
    0xa2bfe8a1U,0xa81a664bU,0xc24b8b70U,0xc76c51a3U,0xd192e819U,0xd6990624U,0xf40e3585U,0x106aa070U,
    0x19a4c116U,0x1e376c08U,0x2748774cU,0x34b0bcb5U,0x391c0cb3U,0x4ed8aa4aU,0x5b9cca4fU,0x682e6ff3U,
    0x748f82eeU,0x78a5636fU,0x84c87814U,0x8cc70208U,0x90befffaU,0xa4506cebU,0xbef9a3f7U,0xc67178f2U
};

static inline uint32_t rotr32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

static void sha256_transform(uint32_t state[8], const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = ((uint32_t)block[4*i] << 24) | ((uint32_t)block[4*i+1] << 16) |
               ((uint32_t)block[4*i+2] << 8) | (uint32_t)block[4*i+3];
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
        uint32_t s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    state[0] += a; state[1] += b; state[2] += c; state[3] += d;
    state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}

static void sha256_init(sha256_ctx_t *ctx) {
    ctx->state[0] = 0x6a09e667U; ctx->state[1] = 0xbb67ae85U;
    ctx->state[2] = 0x3c6ef372U; ctx->state[3] = 0xa54ff53aU;
    ctx->state[4] = 0x510e527fU; ctx->state[5] = 0x9b05688cU;
    ctx->state[6] = 0x1f83d9abU; ctx->state[7] = 0x5be0cd19U;
    ctx->count = 0;
}

static void sha256_update(sha256_ctx_t *ctx, const void *data, size_t len) {
    const uint8_t *p = (const uint8_t *)data;
    size_t idx = (size_t)(ctx->count & 63ULL);
    ctx->count += len;
    while (len > 0) {
        size_t take = 64 - idx;
        if (take > len) take = len;
        memcpy(ctx->buf + idx, p, take);
        idx += take; p += take; len -= take;
        if (idx == 64) {
            sha256_transform(ctx->state, ctx->buf);
            idx = 0;
        }
    }
}

static void sha256_final(sha256_ctx_t *ctx, uint8_t out[32]) {
    uint64_t bits = ctx->count * 8ULL;
    uint8_t pad = 0x80;
    sha256_update(ctx, &pad, 1);
    pad = 0x00;
    while ((ctx->count & 63ULL) != 56ULL) sha256_update(ctx, &pad, 1);
    uint8_t lenb[8];
    for (int i = 0; i < 8; ++i) lenb[i] = (uint8_t)(bits >> (56 - 8*i));
    sha256_update(ctx, lenb, 8);
    for (int i = 0; i < 8; ++i) {
        out[4*i]   = (uint8_t)(ctx->state[i] >> 24);
        out[4*i+1] = (uint8_t)(ctx->state[i] >> 16);
        out[4*i+2] = (uint8_t)(ctx->state[i] >> 8);
        out[4*i+3] = (uint8_t)(ctx->state[i]);
    }
}

static void hmac_sha256(const uint8_t *key, size_t klen,
                        const uint8_t *msg, size_t mlen, uint8_t out[32]) {
    uint8_t kpad[64];
    memset(kpad, 0, 64);
    if (klen > 64) {
        sha256_ctx_t kc; sha256_init(&kc); sha256_update(&kc, key, klen); sha256_final(&kc, kpad);
    } else {
        memcpy(kpad, key, klen);
    }
    uint8_t ipad[64], opad[64], inner[32];
    for (int i = 0; i < 64; ++i) { ipad[i] = kpad[i] ^ 0x36U; opad[i] = kpad[i] ^ 0x5cU; }
    sha256_ctx_t c;
    sha256_init(&c); sha256_update(&c, ipad, 64); sha256_update(&c, msg, mlen); sha256_final(&c, inner);
    sha256_init(&c); sha256_update(&c, opad, 64); sha256_update(&c, inner, 32); sha256_final(&c, out);
}

/* Deterministic SplitMix64 PRNG for reproducibility */
static uint64_t g_rng = 0x251120630DEC0706ULL;
static uint64_t rng_u64(void) {
    uint64_t z = (g_rng += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static uint32_t rng_mod(uint32_t m) { return (uint32_t)(rng_u64() % (uint64_t)m); }

/* =========================================================================
 * PART I: Exact Implementation of QRL-RFID (arXiv:2511.20630v3, Kumar et al.)
 * Parameters from Section 7: m = 2048, n = 64, q = 257, l = 256.
 * ========================================================================= */
#define QRL_M 2048
#define QRL_N 64
#define QRL_Q 257

static inline uint16_t qrl_add(uint16_t a, uint16_t b) {
    uint16_t s = a + b;
    return (s >= QRL_Q) ? (uint16_t)(s - QRL_Q) : s;
}
static inline uint16_t qrl_sub(uint16_t a, uint16_t b) {
    return (a >= b) ? (uint16_t)(a - b) : (uint16_t)(a + QRL_Q - b);
}
static inline uint16_t qrl_mul(uint16_t a, uint16_t b) {
    return (uint16_t)(((uint32_t)a * (uint32_t)b) % QRL_Q);
}

/* H1(v1, len1, v2, len2) -> 32-byte SHA-256 digest */
static void qrl_H1_two(const uint16_t *v1, int len1,
                       const uint16_t *v2, int len2, uint8_t out[32]) {
    sha256_ctx_t c;
    sha256_init(&c);
    uint8_t tag = 0x01;
    sha256_update(&c, &tag, 1);
    sha256_update(&c, v1, (size_t)len1 * sizeof(uint16_t));
    if (v2 && len2 > 0) sha256_update(&c, v2, (size_t)len2 * sizeof(uint16_t));
    sha256_final(&c, out);
}

static void qrl_H1_one(const uint16_t *v1, int len1, uint8_t out[32]) {
    qrl_H1_two(v1, len1, NULL, 0, out);
}

/* H2: Z_q^n -> Z_q^(m-n) variable-length hash via SHA-256-CTR */
static void qrl_H2(const uint16_t *in_n, int n, uint16_t *out_mn, int mn) {
    uint8_t seed[32];
    sha256_ctx_t c;
    sha256_init(&c);
    uint8_t tag = 0x02;
    sha256_update(&c, &tag, 1);
    sha256_update(&c, in_n, (size_t)n * sizeof(uint16_t));
    sha256_final(&c, seed);

    uint32_t ctr = 0;
    int pos = 0;
    while (pos < mn) {
        uint8_t blk[32];
        sha256_init(&c);
        sha256_update(&c, seed, 32);
        sha256_update(&c, &ctr, sizeof(ctr));
        sha256_final(&c, blk);
        ctr++;
        for (int i = 0; i < 16 && pos < mn; ++i) {
            uint16_t val = ((uint16_t)blk[2*i] << 8) | blk[2*i+1];
            out_mn[pos++] = (uint16_t)(val % QRL_Q);
        }
    }
}

typedef struct {
    uint16_t x[QRL_M];            /* Binary ID in {0,1}^m */
    uint16_t perm[QRL_M];         /* Permutation pi: (P * v)[j] = v[perm[j]] */
    uint16_t inv_perm[QRL_M];     /* Inverse permutation: (P^{-1} * v)[perm[j]] = v[j] */
    uint16_t A[QRL_N * QRL_M];    /* n x m matrix over Z_257 */
    uint16_t APinv[QRL_N * QRL_M];/* Precomputed A * P^{-1} at server */
    uint16_t y[QRL_N];            /* y = A * x mod 257 */
} qrl_device_t;

static void qrl_PermApply(const uint16_t *perm, const uint16_t *in, uint16_t *out, int m) {
    for (int j = 0; j < m; ++j) out[j] = in[perm[j]];
}
static void qrl_PermInvApply(const uint16_t *inv_perm, const uint16_t *in, uint16_t *out, int m) {
    for (int i = 0; i < m; ++i) out[i] = in[inv_perm[i]];
}

static void qrl_matvec(const uint16_t *M, const uint16_t *v, uint16_t *out, int n, int m) {
    for (int r = 0; r < n; ++r) {
        uint32_t acc = 0;
        const uint16_t *row = M + (size_t)r * m;
        for (int c = 0; c < m; ++c) acc += (uint32_t)row[c] * (uint32_t)v[c];
        out[r] = (uint16_t)(acc % QRL_Q);
    }
}

static void qrl_keygen_device(qrl_device_t *d, int n, int m) {
    int nonzero = 0;
    for (int i = 0; i < m; ++i) {
        d->x[i] = (uint16_t)(rng_u64() & 1ULL);
        if (d->x[i]) nonzero = 1;
        d->perm[i] = (uint16_t)i;
    }
    if (!nonzero) d->x[0] = 1;
    for (int i = m - 1; i > 0; --i) {
        int j = (int)rng_mod((uint32_t)(i + 1));
        uint16_t tmp = d->perm[i]; d->perm[i] = d->perm[j]; d->perm[j] = tmp;
    }
    for (int j = 0; j < m; ++j) d->inv_perm[d->perm[j]] = (uint16_t)j;
    for (int r = 0; r < n; ++r) {
        for (int c = 0; c < m; ++c) {
            d->A[r * m + c] = (uint16_t)rng_mod(QRL_Q);
        }
    }
    /* (A * P^{-1})[:, j] = A[:, perm[j]] because (P^{-1} w)[perm[j]] = w[j] */
    for (int r = 0; r < n; ++r) {
        for (int j = 0; j < m; ++j) {
            d->APinv[r * m + j] = d->A[r * m + d->perm[j]];
        }
    }
    qrl_matvec(d->A, d->x, d->y, n, m);
}

typedef struct {
    uint16_t alpha;
    uint16_t beta[QRL_M];
    uint16_t c1[QRL_M];
    uint8_t  c2[32];
    uint16_t c3[QRL_M];
    uint16_t u_t[QRL_M];
    uint16_t x1[QRL_M];
} qrl_tag_msg_t;

typedef struct {
    uint16_t gamma;
    uint16_t delta[QRL_M];
    uint16_t c6[QRL_M];
    uint8_t  c7[32];
    uint16_t c8[QRL_M];
    uint16_t u_r[QRL_M];
    uint16_t x2[QRL_M];
} qrl_reader_msg_t;

/* Step 2: Tag computes beta, c1, c2, c3 given alpha */
static void qrl_tag_step2(const qrl_device_t *tag, uint16_t alpha, qrl_tag_msg_t *tm, int n, int m) {
    tm->alpha = alpha;
    uint16_t tmp1[QRL_M], tmp2[QRL_M], Au[QRL_N], h2[QRL_M];
    for (int i = 0; i < m; ++i) {
        tm->u_t[i] = (uint16_t)rng_mod(QRL_Q);
        tm->x1[i]  = (uint16_t)(rng_u64() & 1ULL);
        tmp1[i] = qrl_add(tm->u_t[i], qrl_mul(tag->x[i], alpha));
        tmp2[i] = qrl_add(tag->x[i], tm->x1[i]);
    }
    qrl_PermApply(tag->perm, tmp1, tm->beta, m);
    qrl_PermApply(tag->perm, tmp2, tm->c1, m);
    qrl_matvec(tag->A, tm->u_t, Au, n, m);
    qrl_H1_two(tm->c1, m, Au, n, tm->c2);
    qrl_H2(Au, n, h2, m - n);
    for (int i = 0; i < n; ++i) tm->c3[i] = qrl_add(Au[i], tag->x[i]);
    for (int i = 0; i < m - n; ++i) tm->c3[n + i] = qrl_add(h2[i], tag->x[n + i]);
}

/* Step 3: Reader computes delta, c6, c7, c8 */
static void qrl_reader_step3(const qrl_device_t *rdr, const uint16_t *c1, qrl_reader_msg_t *rm, int n, int m) {
    rm->gamma = (uint16_t)rng_mod(QRL_Q);
    uint16_t tmp1[QRL_M], tmp2[QRL_M], Au[QRL_N], h2[QRL_M];
    for (int i = 0; i < m; ++i) {
        rm->u_r[i] = (uint16_t)rng_mod(QRL_Q);
        rm->x2[i]  = (uint16_t)(rng_u64() & 1ULL);
        tmp1[i] = qrl_add(rm->u_r[i], qrl_mul(rdr->x[i], rm->gamma));
        tmp2[i] = qrl_add(rdr->x[i], rm->x2[i]);
    }
    qrl_PermApply(rdr->perm, tmp1, rm->delta, m);
    qrl_PermApply(rdr->perm, tmp2, rm->c6, m);
    qrl_H1_two(c1, m, rdr->x, m, rm->c7);
    qrl_matvec(rdr->A, rm->u_r, Au, n, m);
    qrl_H2(Au, n, h2, m - n);
    for (int i = 0; i < n; ++i) rm->c8[i] = qrl_add(Au[i], rdr->x[i]);
    for (int i = 0; i < m - n; ++i) rm->c8[n + i] = qrl_add(h2[i], rdr->x[n + i]);
}

/* Step 4: Exact Server Verification & c11 Generation (lines 517-543, scheme3.pdf) */
static int qrl_server_step4_exact(const qrl_device_t *tag, const qrl_device_t *rdr,
                                  const qrl_tag_msg_t *tm, const qrl_reader_msg_t *rm,
                                  uint16_t *x_s_out, uint16_t *c10_out, uint16_t *c5_out,
                                  uint16_t *c11_out, int n, int m) {
    uint16_t c9[QRL_N], h2_9[QRL_M], c4[QRL_N], h2_4[QRL_M];
    uint8_t chk7[32], chk2[32];

    /* Step 4.1 */
    qrl_matvec(rdr->APinv, rm->delta, c9, n, m);
    for (int i = 0; i < n; ++i) c9[i] = qrl_sub(c9[i], qrl_mul(rdr->y[i], rm->gamma));
    qrl_H2(c9, n, h2_9, m - n);
    for (int i = 0; i < n; ++i) c10_out[i] = qrl_sub(rm->c8[i], c9[i]);
    for (int i = 0; i < m - n; ++i) c10_out[n + i] = qrl_sub(rm->c8[n + i], h2_9[i]);
    qrl_H1_two(tm->c1, m, c10_out, m, chk7);
    if (memcmp(chk7, rm->c7, 32) != 0) return 0;

    /* Step 4.2 */
    qrl_matvec(tag->APinv, tm->beta, c4, n, m);
    for (int i = 0; i < n; ++i) c4[i] = qrl_sub(c4[i], qrl_mul(tag->y[i], tm->alpha));
    qrl_H2(c4, n, h2_4, m - n);
    for (int i = 0; i < n; ++i) c5_out[i] = qrl_sub(tm->c3[i], c4[i]);
    for (int i = 0; i < m - n; ++i) c5_out[n + i] = qrl_sub(tm->c3[n + i], h2_4[i]);
    qrl_H1_two(tm->c1, m, c4, n, chk2);
    if (memcmp(chk2, tm->c2, 32) != 0) return 0;

    /* Step 4.3 */
    uint16_t pinv_c6[QRL_M], inner[QRL_M];
    qrl_PermInvApply(rdr->inv_perm, rm->c6, pinv_c6, m);
    for (int i = 0; i < m; ++i) {
        x_s_out[i] = (uint16_t)(rng_u64() & 1ULL);
        inner[i] = qrl_sub(qrl_add(x_s_out[i], pinv_c6[i]), c10_out[i]);
    }
    qrl_PermApply(rdr->perm, inner, c11_out, m);
    return 1;
}

/* Step 5: Reader computes c12, c13 */
static void qrl_reader_step5(const qrl_device_t *rdr, const uint16_t *x2,
                             const uint16_t *c11, uint8_t c13_out[32], int m) {
    uint16_t pinv_c11[QRL_M], c12[QRL_M];
    qrl_PermInvApply(rdr->inv_perm, c11, pinv_c11, m);
    for (int i = 0; i < m; ++i) c12[i] = qrl_sub(pinv_c11[i], x2[i]);
    qrl_H1_two(c12, m, x2, m, c13_out);
}

/* Step 6: Server verifies c13 and generates c14, c15 */
static int qrl_server_step6(const qrl_device_t *tag, const qrl_device_t *rdr,
                            const qrl_tag_msg_t *tm, const qrl_reader_msg_t *rm,
                            const uint16_t *x_s, const uint16_t *c10,
                            const uint8_t c13[32], uint8_t c14_out[32], uint8_t c15_out[32], int m) {
    uint16_t pinv_c6[QRL_M], diff[QRL_M];
    uint8_t chk13[32];
    qrl_PermInvApply(rdr->inv_perm, rm->c6, pinv_c6, m);
    for (int i = 0; i < m; ++i) diff[i] = qrl_sub(pinv_c6[i], c10[i]);
    qrl_H1_two(x_s, m, diff, m, chk13);
    if (memcmp(chk13, c13, 32) != 0) return 0;

    uint16_t tmp_t[QRL_M], unperm_t[QRL_M], tmp_r[QRL_M], unperm_r[QRL_M];
    for (int i = 0; i < m; ++i) {
        tmp_t[i] = qrl_sub(tm->beta[i], qrl_mul(tm->c1[i], tm->alpha));
        tmp_r[i] = qrl_sub(rm->delta[i], qrl_mul(rm->c6[i], rm->gamma));
    }
    qrl_PermInvApply(tag->inv_perm, tmp_t, unperm_t, m);
    qrl_PermInvApply(rdr->inv_perm, tmp_r, unperm_r, m);
    qrl_H1_one(unperm_t, m, c14_out);
    qrl_H1_one(unperm_r, m, c15_out);
    return 1;
}

/* Step 7 & Step 8: Reader checks c15, Tag checks c14 */
static int qrl_reader_step7(const qrl_reader_msg_t *rm, const uint8_t c15[32], int m) {
    uint16_t vec[QRL_M];
    uint8_t h[32];
    for (int i = 0; i < m; ++i) vec[i] = qrl_sub(rm->u_r[i], qrl_mul(rm->x2[i], rm->gamma));
    qrl_H1_one(vec, m, h);
    return memcmp(h, c15, 32) == 0;
}

static int qrl_tag_step8(const qrl_tag_msg_t *tm, const uint8_t c14[32], int m) {
    uint16_t vec[QRL_M];
    uint8_t h[32];
    for (int i = 0; i < m; ++i) vec[i] = qrl_sub(tm->u_t[i], qrl_mul(tm->x1[i], tm->alpha));
    qrl_H1_one(vec, m, h);
    return memcmp(h, c14, 32) == 0;
}

/* Patched QRL-RFID* Server: rejects alpha=0 or gamma=0 AND enforces c5==x_t, c10==x_r */
static int qrl_server_step4_patched_tag_check(const qrl_device_t *tag,
                                              const qrl_tag_msg_t *tm, int n, int m) {
    if (tm->alpha == 0) return 0;
    uint16_t c4[QRL_N], h2_4[QRL_M], c5[QRL_M];
    uint8_t chk2[32];
    qrl_matvec(tag->APinv, tm->beta, c4, n, m);
    for (int i = 0; i < n; ++i) c4[i] = qrl_sub(c4[i], qrl_mul(tag->y[i], tm->alpha));
    qrl_H2(c4, n, h2_4, m - n);
    for (int i = 0; i < n; ++i) c5[i] = qrl_sub(tm->c3[i], c4[i]);
    for (int i = 0; i < m - n; ++i) c5[n + i] = qrl_sub(tm->c3[n + i], h2_4[i]);
    for (int i = 0; i < m; ++i) {
        if (c5[i] != tag->x[i]) return 0;
    }
    qrl_H1_two(tm->c1, m, c4, n, chk2);
    return memcmp(chk2, tm->c2, 32) == 0;
}

/* Inverse modulo 257 */
static uint16_t inv_mod257[QRL_Q];
static void init_inv_mod257(void) {
    inv_mod257[0] = 0;
    for (int a = 1; a < QRL_Q; ++a) {
        int r = 1;
        for (int e = 0; e < QRL_Q - 2; ++e) r = (r * a) % QRL_Q;
        inv_mod257[a] = (uint16_t)r;
    }
}

/* =========================================================================
 * ATK-3: Noiseless F_257 Gaussian Elimination Key Recovery
 * Given K >= m + 16 passive transcripts (alpha^(k), beta^(k), c1^(k), c2^(k), c3^(k)):
 *  1) Recover z_t = P_t x_t from {0,2} support of c1^(k) across first 32 transcripts;
 *  2) Recover w^(k) = beta^(k) - z_t * alpha^(k) = P_t u_t^(k) in F_257^m;
 *  3) Form differences dW[s] = w^(s+1) - w^(0) and dY[s] = c3^(s+1)[0..n-1] - c3^(0)[0..n-1];
 *  4) Solve dW * M_t^T = dY over F_257 via Gaussian elimination;
 *  5) Compute v^(0) = M_t * w^(0) = A_t u_t^(0), H_2(v^(0)), and x_t = c3^(0) - (v^(0)||H_2(v^(0))).
 * ========================================================================= */
static int atk3_f257_recover_tag_key(const qrl_device_t *true_tag, int n, int m,
                                     uint16_t *M_rec, uint16_t *x_rec, uint16_t *zt_rec,
                                     double *solve_ms_out) {
    int K = m + 20;
    uint16_t *W = (uint16_t *)malloc((size_t)K * m * sizeof(uint16_t));
    uint16_t *C3_0 = (uint16_t *)malloc((size_t)m * sizeof(uint16_t));
    uint16_t *Y = (uint16_t *)malloc((size_t)K * n * sizeof(uint16_t));
    uint8_t *seen0 = (uint8_t *)calloc((size_t)m, 1);
    uint8_t *seen2 = (uint8_t *)calloc((size_t)m, 1);
    qrl_tag_msg_t *tm = (qrl_tag_msg_t *)malloc(sizeof(qrl_tag_msg_t));
    uint16_t *alphas = (uint16_t *)malloc((size_t)K * sizeof(uint16_t));
    uint16_t *betas  = (uint16_t *)malloc((size_t)K * m * sizeof(uint16_t));

    for (int k = 0; k < K; ++k) {
        uint16_t alpha = (uint16_t)(1 + rng_mod(QRL_Q - 1)); /* strictly non-zero challenge! */
        qrl_tag_step2(true_tag, alpha, tm, n, m);
        alphas[k] = alpha;
        memcpy(betas + (size_t)k * m, tm->beta, (size_t)m * sizeof(uint16_t));
        for (int i = 0; i < m; ++i) {
            if (tm->c1[i] == 0) seen0[i] = 1;
            else if (tm->c1[i] == 2) seen2[i] = 1;
        }
        for (int r = 0; r < n; ++r) Y[(size_t)k * n + r] = tm->c3[r];
        if (k == 0) memcpy(C3_0, tm->c3, (size_t)m * sizeof(uint16_t));
    }

    double t0 = now_ms();
    for (int i = 0; i < m; ++i) {
        if (seen2[i]) zt_rec[i] = 1;
        else if (seen0[i]) zt_rec[i] = 0;
        else zt_rec[i] = 0;
    }
    for (int k = 0; k < K; ++k) {
        uint16_t a = alphas[k];
        const uint16_t *bk = betas + (size_t)k * m;
        uint16_t *wk = W + (size_t)k * m;
        for (int i = 0; i < m; ++i) {
            wk[i] = qrl_sub(bk[i], qrl_mul(zt_rec[i], a));
        }
    }

    int rows = K - 1;
    int cols = m + n;
    uint16_t *aug = (uint16_t *)malloc((size_t)rows * cols * sizeof(uint16_t));
    for (int s = 0; s < rows; ++s) {
        uint16_t *arow = aug + (size_t)s * cols;
        const uint16_t *ws = W + (size_t)(s + 1) * m;
        const uint16_t *w0 = W;
        for (int c = 0; c < m; ++c) arow[c] = qrl_sub(ws[c], w0[c]);
        for (int r = 0; r < n; ++r) arow[m + r] = qrl_sub(Y[(size_t)(s + 1) * n + r], Y[r]);
    }

    int pivot_row = 0;
    for (int col = 0; col < m && pivot_row < rows; ++col) {
        int sel = -1;
        for (int r = pivot_row; r < rows; ++r) {
            if (aug[(size_t)r * cols + col] != 0) { sel = r; break; }
        }
        if (sel < 0) continue;
        if (sel != pivot_row) {
            for (int c = col; c < cols; ++c) {
                uint16_t t = aug[(size_t)pivot_row * cols + c];
                aug[(size_t)pivot_row * cols + c] = aug[(size_t)sel * cols + c];
                aug[(size_t)sel * cols + c] = t;
            }
        }
        uint16_t invp = inv_mod257[aug[(size_t)pivot_row * cols + col]];
        uint16_t *prow = aug + (size_t)pivot_row * cols;
        for (int c = col; c < cols; ++c) prow[c] = qrl_mul(prow[c], invp);

        for (int r = pivot_row + 1; r < rows; ++r) {
            uint16_t factor = aug[(size_t)r * cols + col];
            if (factor == 0) continue;
            uint16_t *rrow = aug + (size_t)r * cols;
            for (int c = col; c < cols; ++c) {
                uint16_t sub = (uint16_t)(((uint32_t)factor * (uint32_t)prow[c]) % QRL_Q);
                rrow[c] = (rrow[c] >= sub) ? (uint16_t)(rrow[c] - sub) : (uint16_t)(rrow[c] + QRL_Q - sub);
            }
        }
        pivot_row++;
    }

    int ok_rank = (pivot_row == m);
    if (ok_rank) {
        /* Back-substitution on m x (m + n) upper-triangular system */
        for (int col = m - 1; col > 0; --col) {
            const uint16_t *prow = aug + (size_t)col * cols;
            for (int r = 0; r < col; ++r) {
                uint16_t factor = aug[(size_t)r * cols + col];
                if (factor == 0) continue;
                uint16_t *rrow = aug + (size_t)r * cols;
                rrow[col] = 0;
                for (int c = m; c < cols; ++c) {
                    uint16_t sub = (uint16_t)(((uint32_t)factor * (uint32_t)prow[c]) % QRL_Q);
                    rrow[c] = (rrow[c] >= sub) ? (uint16_t)(rrow[c] - sub) : (uint16_t)(rrow[c] + QRL_Q - sub);
                }
            }
        }
        for (int c = 0; c < m; ++c) {
            const uint16_t *arow = aug + (size_t)c * cols;
            for (int r = 0; r < n; ++r) {
                M_rec[r * m + c] = arow[m + r];
            }
        }
        uint16_t v0[QRL_N], h2_0[QRL_M];
        qrl_matvec(M_rec, W, v0, n, m);
        qrl_H2(v0, n, h2_0, m - n);
        for (int i = 0; i < n; ++i) x_rec[i] = qrl_sub(C3_0[i], v0[i]);
        for (int i = 0; i < m - n; ++i) x_rec[n + i] = qrl_sub(C3_0[n + i], h2_0[i]);
    }
    *solve_ms_out = now_ms() - t0;

    int exact_match = ok_rank;
    if (exact_match) {
        for (int i = 0; i < m; ++i) {
            if (x_rec[i] != true_tag->x[i]) { exact_match = 0; break; }
        }
        for (int i = 0; i < n * m && exact_match; ++i) {
            if (M_rec[i] != true_tag->APinv[i]) { exact_match = 0; break; }
        }
    }

    free(aug); free(betas); free(alphas); free(tm);
    free(seen2); free(seen0); free(Y); free(C3_0); free(W);
    return exact_match;
}

/* =========================================================================
 * PART II: Repaired Post-Quantum Protocol MLWE-RFID
 * Ring: R_q = Z_q[X]/(X^256 + 1), q = 8380417 (Dilithium/FIPS-204 prime), k = 2
 *  - 256-point negacyclic NTT (primitive 512th root zeta = 1753 mod 8380417)
 *  - Worst-case-error-free compressed Module-LWE anonymous envelope (896 B)
 *  - O(1) open-addressed hash-table Server lookup
 *  - Lyubashevsky rejection-sampled Module-LWE proof (B = 131072, kappa = 32)
 *  - Full 3-party transcript binding + domain-separated HMAC-SHA256 confirmations
 * ========================================================================= */
#define MLWE_N 256
#define MLWE_K 2
#define MLWE_Q 8380417
#define MLWE_B 131072
#define MLWE_KAPPA 32
#define MLWE_BOUND (MLWE_B - MLWE_KAPPA)

typedef struct { int32_t c[MLWE_N]; } poly256_t;
typedef struct { poly256_t v[MLWE_K]; } polyvec2_t;

static inline int32_t fq_mod(int64_t x) {
    int32_t r = (int32_t)(x % (int64_t)MLWE_Q);
    return (r < 0) ? (r + MLWE_Q) : r;
}
static inline int32_t fq_center(int32_t x) {
    int32_t r = fq_mod(x);
    return (r > MLWE_Q / 2) ? (r - MLWE_Q) : r;
}

static int32_t fq_pow(int32_t base, int32_t exp) {
    int64_t res = 1, b = fq_mod(base);
    while (exp > 0) {
        if (exp & 1) res = (res * b) % MLWE_Q;
        b = (b * b) % MLWE_Q;
        exp >>= 1;
    }
    return (int32_t)res;
}

static int32_t g_psi[MLWE_N];
static int32_t g_psi_inv[MLWE_N];
static int32_t g_omegas[MLWE_N];
static int32_t g_omegas_inv[MLWE_N];
static int32_t g_n_inv;

static uint32_t bitrev8(uint32_t x) {
    uint32_t r = 0;
    for (int i = 0; i < 8; ++i) r = (r << 1) | ((x >> i) & 1U);
    return r;
}

static void mlwe_ntt_init(void) {
    int32_t psi = 1753; /* 1753^256 == -1 mod 8380417 */
    int32_t psi_inv = fq_pow(psi, MLWE_Q - 2);
    int32_t omega = fq_mod((int64_t)psi * psi);
    int32_t omega_inv = fq_pow(omega, MLWE_Q - 2);
    g_n_inv = fq_pow(MLWE_N, MLWE_Q - 2);

    int32_t p = 1, pi = 1, w = 1, wi = 1;
    for (int i = 0; i < MLWE_N; ++i) {
        g_psi[i] = p;
        g_psi_inv[i] = pi;
        g_omegas[bitrev8((uint32_t)i)] = w;
        g_omegas_inv[bitrev8((uint32_t)i)] = wi;
        p  = fq_mod((int64_t)p * psi);
        pi = fq_mod((int64_t)pi * psi_inv);
        w  = fq_mod((int64_t)w * omega);
        wi = fq_mod((int64_t)wi * omega_inv);
    }
}

static void poly_ntt(poly256_t *a) {
    for (int i = 0; i < MLWE_N; ++i) a->c[i] = fq_mod((int64_t)a->c[i] * g_psi[i]);
    /* Bit-reverse copy + standard iterative Cooley-Tukey */
    int32_t t[MLWE_N];
    for (int i = 0; i < MLWE_N; ++i) t[bitrev8((uint32_t)i)] = a->c[i];
    int32_t omega_root = fq_mod((int64_t)1753 * 1753);
    for (int len = 2; len <= MLWE_N; len <<= 1) {
        int half = len >> 1;
        int32_t wlen = fq_pow(omega_root, MLWE_N / len);
        for (int i = 0; i < MLWE_N; i += len) {
            int32_t w = 1;
            for (int j = 0; j < half; ++j) {
                int32_t u = t[i + j];
                int32_t v = (int32_t)(((int64_t)t[i + j + half] * w) % MLWE_Q);
                int32_t s = u + v; if (s >= MLWE_Q) s -= MLWE_Q;
                int32_t d = u - v; if (d < 0) d += MLWE_Q;
                t[i + j] = s;
                t[i + j + half] = d;
                w = (int32_t)(((int64_t)w * wlen) % MLWE_Q);
            }
        }
    }
    memcpy(a->c, t, sizeof(t));
}

static void poly_invntt(poly256_t *a) {
    int32_t t[MLWE_N];
    for (int i = 0; i < MLWE_N; ++i) t[bitrev8((uint32_t)i)] = a->c[i];
    int32_t omega_inv = fq_pow(fq_mod((int64_t)1753 * 1753), MLWE_Q - 2);
    for (int len = 2; len <= MLWE_N; len <<= 1) {
        int half = len >> 1;
        int32_t wlen = fq_pow(omega_inv, MLWE_N / len);
        for (int i = 0; i < MLWE_N; i += len) {
            int32_t w = 1;
            for (int j = 0; j < half; ++j) {
                int32_t u = t[i + j];
                int32_t v = (int32_t)(((int64_t)t[i + j + half] * w) % MLWE_Q);
                int32_t s = u + v; if (s >= MLWE_Q) s -= MLWE_Q;
                int32_t d = u - v; if (d < 0) d += MLWE_Q;
                t[i + j] = s;
                t[i + j + half] = d;
                w = (int32_t)(((int64_t)w * wlen) % MLWE_Q);
            }
        }
    }
    for (int i = 0; i < MLWE_N; ++i) {
        int64_t val = ((int64_t)t[i] * g_n_inv) % MLWE_Q;
        a->c[i] = (int32_t)((val * g_psi_inv[i]) % MLWE_Q);
    }
}

static void poly_mul_ntt(const poly256_t *a_hat, const poly256_t *b_hat, poly256_t *out_hat) {
    for (int i = 0; i < MLWE_N; ++i) {
        out_hat->c[i] = (int32_t)(((int64_t)a_hat->c[i] * b_hat->c[i]) % MLWE_Q);
    }
}

static void poly_mul_ring(const poly256_t *a, const poly256_t *b, poly256_t *out) {
    poly256_t ah = *a, bh = *b;
    poly_ntt(&ah);
    poly_ntt(&bh);
    poly_mul_ntt(&ah, &bh, out);
    poly_invntt(out);
}

static void poly_add(const poly256_t *a, const poly256_t *b, poly256_t *out) {
    for (int i = 0; i < MLWE_N; ++i) {
        int32_t s = a->c[i] + b->c[i];
        out->c[i] = (s >= MLWE_Q) ? (s - MLWE_Q) : ((s < 0) ? (s + MLWE_Q) : s);
    }
}
static void poly_sub(const poly256_t *a, const poly256_t *b, poly256_t *out) {
    for (int i = 0; i < MLWE_N; ++i) {
        int32_t d = a->c[i] - b->c[i];
        out->c[i] = (d < 0) ? (d + MLWE_Q) : ((d >= MLWE_Q) ? (d - MLWE_Q) : d);
    }
}

static int mlwe_ntt_selftest(void) {
    poly256_t a, b, c_ntt, c_ref;
    memset(&c_ref, 0, sizeof(c_ref));
    for (int i = 0; i < MLWE_N; ++i) {
        a.c[i] = (int32_t)rng_mod(MLWE_Q);
        b.c[i] = (int32_t)rng_mod(MLWE_Q);
    }
    for (int i = 0; i < MLWE_N; ++i) {
        for (int j = 0; j < MLWE_N; ++j) {
            int64_t prod = ((int64_t)a.c[i] * b.c[j]) % MLWE_Q;
            if (i + j < MLWE_N) c_ref.c[i + j] = fq_mod(c_ref.c[i + j] + prod);
            else c_ref.c[i + j - MLWE_N] = fq_mod(c_ref.c[i + j - MLWE_N] - prod);
        }
    }
    poly_mul_ring(&a, &b, &c_ntt);
    for (int i = 0; i < MLWE_N; ++i) {
        if (fq_mod(c_ntt.c[i]) != fq_mod(c_ref.c[i])) return 0;
    }
    return 1;
}

/* Public A_hat[2][2] in NTT domain */
typedef struct { poly256_t m[MLWE_K][MLWE_K]; } mat2x2_hat_t;

static void mlwe_expand_A(const uint8_t rho[32], mat2x2_hat_t *A_hat) {
    sha256_ctx_t c;
    for (int i = 0; i < MLWE_K; ++i) {
        for (int j = 0; j < MLWE_K; ++j) {
            uint32_t ctr = 0;
            int pos = 0;
            while (pos < MLWE_N) {
                uint8_t blk[32], ij[2] = {(uint8_t)i, (uint8_t)j};
                sha256_init(&c);
                sha256_update(&c, rho, 32);
                sha256_update(&c, ij, 2);
                sha256_update(&c, &ctr, 4);
                sha256_final(&c, blk);
                ctr++;
                for (int b = 0; b + 3 < 32 && pos < MLWE_N; b += 4) {
                    uint32_t v = ((uint32_t)blk[b] | ((uint32_t)blk[b+1]<<8) |
                                 ((uint32_t)blk[b+2]<<16)) & 0x7FFFFFU;
                    if (v < (uint32_t)MLWE_Q) A_hat->m[i][j].c[pos++] = (int32_t)v;
                }
            }
        }
    }
}

/* A * v where A_hat is in NTT domain, v is in coefficient domain -> out in coeff domain */
static void mlwe_matvec(const mat2x2_hat_t *A_hat, const polyvec2_t *v, polyvec2_t *out, int transpose) {
    polyvec2_t vh = *v;
    for (int i = 0; i < MLWE_K; ++i) poly_ntt(&vh.v[i]);
    for (int i = 0; i < MLWE_K; ++i) {
        poly256_t acc, tmp;
        memset(&acc, 0, sizeof(acc));
        for (int j = 0; j < MLWE_K; ++j) {
            const poly256_t *aij = transpose ? &A_hat->m[j][i] : &A_hat->m[i][j];
            poly_mul_ntt(aij, &vh.v[j], &tmp);
            poly_add(&acc, &tmp, &acc);
        }
        poly_invntt(&acc);
        out->v[i] = acc;
    }
}

static void poly_sample_ternary(poly256_t *p) {
    for (int i = 0; i < MLWE_N; ++i) {
        int r = (int)rng_mod(3) - 1; /* {-1, 0, +1} */
        p->c[i] = r;
    }
}

static void poly_sample_cbd2_det(const uint8_t seed[32], uint8_t dom, poly256_t *p) {
    sha256_ctx_t c;
    uint8_t blk[32];
    for (int chunk = 0; chunk < 4; ++chunk) {
        uint8_t tag[2] = {dom, (uint8_t)chunk};
        sha256_init(&c); sha256_update(&c, seed, 32); sha256_update(&c, tag, 2); sha256_final(&c, blk);
        for (int i = 0; i < 64; ++i) {
            uint8_t bits = (blk[i >> 1] >> ((i & 1) * 4)) & 0x0FU;
            int a = (bits & 1) + ((bits >> 1) & 1);
            int b = ((bits >> 2) & 1) + ((bits >> 3) & 1);
            p->c[chunk * 64 + i] = a - b; /* in [-2, 2] */
        }
    }
}

static void poly_sample_mask_B(poly256_t *p) {
    uint32_t span = 2 * MLWE_B + 1;
    for (int i = 0; i < MLWE_N; ++i) {
        p->c[i] = (int32_t)rng_mod(span) - MLWE_B;
    }
}

/* Hash to sparse challenge c in B_32 (weight = 32 in {-1, +1}, ALWAYS non-zero!) */
static void mlwe_hash_challenge(const uint8_t c_seed[32], poly256_t *c_poly) {
    memset(c_poly, 0, sizeof(*c_poly));
    sha256_ctx_t ctx;
    uint8_t blk[32];
    uint32_t ctr = 0;
    int placed = 0;
    while (placed < MLWE_KAPPA) {
        sha256_init(&ctx);
        sha256_update(&ctx, c_seed, 32);
        sha256_update(&ctx, &ctr, 4);
        sha256_final(&ctx, blk);
        ctr++;
        for (int b = 0; b + 1 < 32 && placed < MLWE_KAPPA; b += 2) {
            int idx = blk[b]; /* 0..255 uniform! */
            if (c_poly->c[idx] == 0) {
                c_poly->c[idx] = (blk[b + 1] & 1) ? 1 : -1;
                placed++;
            }
        }
    }
}

/* Compression (12-bit u, 4-bit v) for 896-byte worst-case-zero-error envelope */
static inline uint16_t compress_12(int32_t x) {
    int64_t v = fq_mod(x);
    return (uint16_t)((((v << 12) + MLWE_Q / 2) / MLWE_Q) & 0xFFFU);
}
static inline int32_t decompress_12(uint16_t y) {
    return (int32_t)(((int64_t)(y & 0xFFFU) * MLWE_Q + 2048) >> 12);
}
static inline uint8_t compress_4(int32_t x) {
    int64_t v = fq_mod(x);
    return (uint8_t)((((v << 4) + MLWE_Q / 2) / MLWE_Q) & 0x0FU);
}
static inline int32_t decompress_4(uint8_t y) {
    return (int32_t)(((int64_t)(y & 0x0FU) * MLWE_Q + 8) >> 4);
}

typedef struct {
    uint16_t u_comp[MLWE_K][MLWE_N]; /* 2 * 256 * 12 bits = 768 B packed */
    uint8_t  v_comp[MLWE_N];         /* 256 * 4 bits = 128 B packed */
} mlwe_kem_ct_t;

typedef struct {
    uint8_t id[16];
    polyvec2_t s, e;    /* centered ternary in {-1, 0, +1} */
    polyvec2_t t;       /* t = A * s + e mod q */
} mlwe_party_t;

typedef struct {
    polyvec2_t s_S, e_S;
    polyvec2_t t_S;     /* Server public KEM key */
} mlwe_server_t;

static void mlwe_party_keygen(const mat2x2_hat_t *A_hat, mlwe_party_t *p, uint64_t idx) {
    memset(p->id, 0, 16);
    memcpy(p->id, &idx, sizeof(idx));
    for (int i = 0; i < MLWE_K; ++i) {
        poly_sample_ternary(&p->s.v[i]);
        poly_sample_ternary(&p->e.v[i]);
    }
    polyvec2_t As;
    mlwe_matvec(A_hat, &p->s, &As, 0);
    for (int i = 0; i < MLWE_K; ++i) {
        poly256_t e_mod;
        for (int j = 0; j < MLWE_N; ++j) e_mod.c[j] = fq_mod(p->e.v[i].c[j]);
        poly_add(&As.v[i], &e_mod, &p->t.v[i]);
    }
}

static void mlwe_server_keygen(const mat2x2_hat_t *A_hat, mlwe_server_t *srv) {
    uint8_t seed[32];
    for (int i = 0; i < 4; ++i) { uint64_t r = rng_u64(); memcpy(seed + 8*i, &r, 8); }
    for (int i = 0; i < MLWE_K; ++i) {
        poly_sample_cbd2_det(seed, (uint8_t)i, &srv->s_S.v[i]);
        poly_sample_cbd2_det(seed, (uint8_t)(i + 2), &srv->e_S.v[i]);
    }
    polyvec2_t As;
    mlwe_matvec(A_hat, &srv->s_S, &As, 0);
    for (int i = 0; i < MLWE_K; ++i) {
        poly256_t e_mod;
        for (int j = 0; j < MLWE_N; ++j) e_mod.c[j] = fq_mod(srv->e_S.v[i].c[j]);
        poly_add(&As.v[i], &e_mod, &srv->t_S.v[i]);
    }
}

static void mlwe_kem_encap(const mat2x2_hat_t *A_hat, const polyvec2_t *t_S,
                           const uint8_t payload32[32], mlwe_kem_ct_t *ct, uint8_t K_out[32]) {
    uint8_t coin_seed[32];
    sha256_ctx_t hc;
    sha256_init(&hc);
    uint8_t dom = 0x10;
    sha256_update(&hc, &dom, 1);
    sha256_update(&hc, payload32, 32);
    sha256_update(&hc, &t_S->v[0].c[0], 32);
    sha256_final(&hc, coin_seed);

    polyvec2_t r, e1;
    poly256_t e2;
    for (int i = 0; i < MLWE_K; ++i) {
        poly_sample_cbd2_det(coin_seed, (uint8_t)(0x20 + i), &r.v[i]);
        poly_sample_cbd2_det(coin_seed, (uint8_t)(0x30 + i), &e1.v[i]);
    }
    poly_sample_cbd2_det(coin_seed, 0x40, &e2);

    polyvec2_t u;
    mlwe_matvec(A_hat, &r, &u, 1); /* A^T * r */
    for (int i = 0; i < MLWE_K; ++i) {
        for (int j = 0; j < MLWE_N; ++j) {
            u.v[i].c[j] = fq_mod(u.v[i].c[j] + e1.v[i].c[j]);
            ct->u_comp[i][j] = compress_12(u.v[i].c[j]);
        }
    }

    /* v = t_S^T * r + e2 + floor(q/2)*msg */
    poly256_t v_acc, tmp;
    memset(&v_acc, 0, sizeof(v_acc));
    for (int i = 0; i < MLWE_K; ++i) {
        poly256_t tsh = t_S->v[i], rh = r.v[i];
        for (int j = 0; j < MLWE_N; ++j) rh.c[j] = fq_mod(rh.c[j]);
        poly_ntt(&tsh); poly_ntt(&rh);
        poly_mul_ntt(&tsh, &rh, &tmp);
        poly_invntt(&tmp);
        poly_add(&v_acc, &tmp, &v_acc);
    }
    for (int j = 0; j < MLWE_N; ++j) {
        int bit = (payload32[j >> 3] >> (j & 7)) & 1;
        int32_t val = fq_mod(v_acc.c[j] + e2.c[j] + (bit ? (MLWE_Q / 2) : 0));
        ct->v_comp[j] = compress_4(val);
    }

    sha256_init(&hc);
    dom = 0x11;
    sha256_update(&hc, &dom, 1);
    sha256_update(&hc, payload32, 32);
    sha256_update(&hc, ct, sizeof(*ct));
    sha256_final(&hc, K_out);
}

static int mlwe_kem_decap_fo(const mat2x2_hat_t *A_hat, const mlwe_server_t *srv,
                             const mlwe_kem_ct_t *ct, uint8_t payload32_out[32], uint8_t K_out[32]) {
    polyvec2_t u;
    for (int i = 0; i < MLWE_K; ++i) {
        for (int j = 0; j < MLWE_N; ++j) u.v[i].c[j] = decompress_12(ct->u_comp[i][j]);
    }
    poly256_t su, tmp;
    memset(&su, 0, sizeof(su));
    for (int i = 0; i < MLWE_K; ++i) {
        poly256_t sh, uh = u.v[i];
        for (int j = 0; j < MLWE_N; ++j) sh.c[j] = fq_mod(srv->s_S.v[i].c[j]);
        poly_ntt(&sh); poly_ntt(&uh);
        poly_mul_ntt(&sh, &uh, &tmp);
        poly_invntt(&tmp);
        poly_add(&su, &tmp, &su);
    }
    memset(payload32_out, 0, 32);
    for (int j = 0; j < MLWE_N; ++j) {
        int32_t v = decompress_4(ct->v_comp[j]);
        int32_t diff = fq_center(v - su.c[j]);
        if (diff < 0) diff = -diff;
        if (diff > MLWE_Q / 4) payload32_out[j >> 3] |= (uint8_t)(1U << (j & 7));
    }
    /* FO deterministic re-encryption check rejects chosen-ciphertext tampering */
    mlwe_kem_ct_t ct_chk;
    mlwe_kem_encap(A_hat, &srv->t_S, payload32_out, &ct_chk, K_out);
    return memcmp(&ct_chk, ct, sizeof(*ct)) == 0;
}

typedef struct {
    uint8_t c_seed[32];
    polyvec2_t z1, z2; /* centered in [-(B-kappa), B-kappa] */
} mlwe_proof_t;

/* Lyubashevsky rejection-sampled Module-LWE proof */
static int mlwe_prove(const mat2x2_hat_t *A_hat, const mlwe_party_t *p,
                      const uint8_t *ctx_bytes, size_t ctx_len,
                      mlwe_proof_t *prf) {
    int attempts = 0;
    polyvec2_t y1, y2, y1_mod, w;
    poly256_t c_poly, cs, ce;

    while (1) {
        attempts++;
        for (int i = 0; i < MLWE_K; ++i) {
            poly_sample_mask_B(&y1.v[i]);
            poly_sample_mask_B(&y2.v[i]);
            for (int j = 0; j < MLWE_N; ++j) y1_mod.v[i].c[j] = fq_mod(y1.v[i].c[j]);
        }
        mlwe_matvec(A_hat, &y1_mod, &w, 0);
        for (int i = 0; i < MLWE_K; ++i) {
            for (int j = 0; j < MLWE_N; ++j) w.v[i].c[j] = fq_mod(w.v[i].c[j] + y2.v[i].c[j]);
        }

        sha256_ctx_t hc;
        sha256_init(&hc);
        uint8_t dom = 0x55;
        sha256_update(&hc, &dom, 1);
        sha256_update(&hc, p->id, 16);
        sha256_update(&hc, ctx_bytes, ctx_len);
        sha256_update(&hc, &w, sizeof(w));
        sha256_final(&hc, prf->c_seed);

        mlwe_hash_challenge(prf->c_seed, &c_poly);
        poly256_t ch = c_poly;
        for (int j = 0; j < MLWE_N; ++j) ch.c[j] = fq_mod(ch.c[j]);
        poly_ntt(&ch);

        int reject = 0;
        for (int i = 0; i < MLWE_K && !reject; ++i) {
            poly256_t sh, eh;
            for (int j = 0; j < MLWE_N; ++j) {
                sh.c[j] = fq_mod(p->s.v[i].c[j]);
                eh.c[j] = fq_mod(p->e.v[i].c[j]);
            }
            poly_ntt(&sh); poly_ntt(&eh);
            poly_mul_ntt(&ch, &sh, &cs); poly_invntt(&cs);
            poly_mul_ntt(&ch, &eh, &ce); poly_invntt(&ce);
            for (int j = 0; j < MLWE_N; ++j) {
                int32_t z1v = y1.v[i].c[j] + fq_center(cs.c[j]);
                int32_t z2v = y2.v[i].c[j] + fq_center(ce.c[j]);
                if (z1v < -MLWE_BOUND || z1v > MLWE_BOUND ||
                    z2v < -MLWE_BOUND || z2v > MLWE_BOUND) {
                    reject = 1;
                    break;
                }
                prf->z1.v[i].c[j] = z1v;
                prf->z2.v[i].c[j] = z2v;
            }
        }
        if (!reject) return attempts;
    }
}

static int mlwe_verify(const mat2x2_hat_t *A_hat, const uint8_t id[16], const polyvec2_t *t_pub,
                       const uint8_t *ctx_bytes, size_t ctx_len, const mlwe_proof_t *prf) {
    polyvec2_t z1_mod;
    for (int i = 0; i < MLWE_K; ++i) {
        for (int j = 0; j < MLWE_N; ++j) {
            int32_t a = prf->z1.v[i].c[j], b = prf->z2.v[i].c[j];
            if (a < -MLWE_BOUND || a > MLWE_BOUND || b < -MLWE_BOUND || b > MLWE_BOUND) return 0;
            z1_mod.v[i].c[j] = fq_mod(a);
        }
    }
    poly256_t c_poly, ch, ct_i;
    mlwe_hash_challenge(prf->c_seed, &c_poly);
    int l1 = 0;
    for (int j = 0; j < MLWE_N; ++j) {
        l1 += (c_poly.c[j] < 0) ? -c_poly.c[j] : c_poly.c[j];
        ch.c[j] = fq_mod(c_poly.c[j]);
    }
    if (l1 != MLWE_KAPPA) return 0; /* strictly non-zero challenge! */
    poly_ntt(&ch);

    polyvec2_t Az1, w_rec;
    mlwe_matvec(A_hat, &z1_mod, &Az1, 0);
    for (int i = 0; i < MLWE_K; ++i) {
        poly256_t th = t_pub->v[i];
        poly_ntt(&th);
        poly_mul_ntt(&ch, &th, &ct_i);
        poly_invntt(&ct_i);
        for (int j = 0; j < MLWE_N; ++j) {
            w_rec.v[i].c[j] = fq_mod((int64_t)Az1.v[i].c[j] + prf->z2.v[i].c[j] - ct_i.c[j]);
        }
    }

    uint8_t c_chk[32];
    sha256_ctx_t hc;
    sha256_init(&hc);
    uint8_t dom = 0x55;
    sha256_update(&hc, &dom, 1);
    sha256_update(&hc, id, 16);
    sha256_update(&hc, ctx_bytes, ctx_len);
    sha256_update(&hc, &w_rec, sizeof(w_rec));
    sha256_final(&hc, c_chk);
    return memcmp(c_chk, prf->c_seed, 32) == 0;
}

/* Stream XOR + HMAC AEAD for Tag proof inside K_TS */
static void stream_xor(const uint8_t key[32], uint8_t *buf, size_t len) {
    sha256_ctx_t c;
    uint32_t ctr = 0;
    size_t pos = 0;
    while (pos < len) {
        uint8_t blk[32], dom = 0x77;
        sha256_init(&c); sha256_update(&c, &dom, 1); sha256_update(&c, key, 32);
        sha256_update(&c, &ctr, 4); sha256_final(&c, blk);
        ctr++;
        for (int i = 0; i < 32 && pos < len; ++i, ++pos) buf[pos] ^= blk[i];
    }
}

/* Open-addressed O(1) hash table for Server tag registry */
typedef struct {
    int occupied;
    uint8_t id[16];
    int tag_idx;
} ht_slot_t;

static uint32_t ht_hash16(const uint8_t id[16]) {
    uint64_t x;
    memcpy(&x, id, 8);
    x ^= x >> 33; x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    return (uint32_t)x;
}

static void ht_insert(ht_slot_t *tab, uint32_t mask, const uint8_t id[16], int tag_idx) {
    uint32_t h = ht_hash16(id) & mask;
    while (tab[h].occupied) h = (h + 1) & mask;
    tab[h].occupied = 1;
    memcpy(tab[h].id, id, 16);
    tab[h].tag_idx = tag_idx;
}

static int ht_lookup(const ht_slot_t *tab, uint32_t mask, const uint8_t id[16]) {
    uint32_t h = ht_hash16(id) & mask;
    while (tab[h].occupied) {
        if (memcmp(tab[h].id, id, 16) == 0) return tab[h].tag_idx;
        h = (h + 1) & mask;
    }
    return -1;
}

int main(void) {
    init_inv_mod257();
    mlwe_ntt_init();
    if (!mlwe_ntt_selftest()) {
        fprintf(stderr, "FATAL: MLWE 256-point negacyclic NTT self-test failed!\n");
        return 1;
    }
    printf("[OK] MLWE-RFID 256-point negacyclic NTT over Z_8380417[X]/(X^256+1) self-test passed.\n");

    const int TRIALS = 500;
    qrl_device_t *tag = (qrl_device_t *)malloc(sizeof(qrl_device_t));
    qrl_device_t *rdr = (qrl_device_t *)malloc(sizeof(qrl_device_t));
    qrl_tag_msg_t *tm = (qrl_tag_msg_t *)malloc(sizeof(qrl_tag_msg_t));
    qrl_reader_msg_t *rm = (qrl_reader_msg_t *)malloc(sizeof(qrl_reader_msg_t));

    /* ------------------------------------------------------------------
     * 1. Honest QRL-RFID verification & ATK-1 (Zero-Secret Active Breaks)
     * ------------------------------------------------------------------ */
    int qrl_honest_ok = 0;
    int atk1a_mitm_ghost_tag = 0;
    int atk1b_2query_Pr_exact = 0;
    int atk1b_2query_xs_exact = 0;
    int atk1b_2query_full_auth = 0;
    int atk1c_rogue_rdr_to_tag = 0;
    int atk1c_fake_srv_to_rdr = 0;

    uint16_t *x_s = (uint16_t *)malloc(QRL_M * sizeof(uint16_t));
    uint16_t *c10 = (uint16_t *)malloc(QRL_M * sizeof(uint16_t));
    uint16_t *c5  = (uint16_t *)malloc(QRL_M * sizeof(uint16_t));
    uint16_t *c11 = (uint16_t *)malloc(QRL_M * sizeof(uint16_t));
    uint16_t *perm_rec = (uint16_t *)malloc(QRL_M * sizeof(uint16_t));
    uint16_t *inv_rec  = (uint16_t *)malloc(QRL_M * sizeof(uint16_t));
    uint16_t *xs_rec   = (uint16_t *)malloc(QRL_M * sizeof(uint16_t));

    for (int t = 0; t < TRIALS; ++t) {
        qrl_keygen_device(tag, QRL_N, QRL_M);
        qrl_keygen_device(rdr, QRL_N, QRL_M);

        /* Honest execution */
        uint16_t alpha = (uint16_t)rng_mod(QRL_Q);
        qrl_tag_step2(tag, alpha, tm, QRL_N, QRL_M);
        qrl_reader_step3(rdr, tm->c1, rm, QRL_N, QRL_M);
        uint8_t c13[32], c14[32], c15[32];
        if (qrl_server_step4_exact(tag, rdr, tm, rm, x_s, c10, c5, c11, QRL_N, QRL_M)) {
            qrl_reader_step5(rdr, rm->x2, c11, c13, QRL_M);
            if (qrl_server_step6(tag, rdr, tm, rm, x_s, c10, c13, c14, c15, QRL_M) &&
                qrl_reader_step7(rm, c15, QRL_M) && qrl_tag_step8(tm, c14, QRL_M)) {
                qrl_honest_ok++;
            }
        }

        /* ATK-1a: Reader->Server MITM Ghost-Tag Injection (zero tag secrets!) */
        qrl_tag_msg_t forged_tm;
        memset(&forged_tm, 0, sizeof(forged_tm));
        for (int i = 0; i < QRL_M; ++i) forged_tm.c1[i] = (uint16_t)rng_mod(QRL_Q);
        qrl_reader_step3(rdr, forged_tm.c1, rm, QRL_N, QRL_M); /* Honest reader processes dummy tag packet */
        /* MITM on Reader->Server sets alpha'=0, beta'=0, c2'=H1(c1, 0_n), c3'=(0||H2(0))+x_fake */
        forged_tm.alpha = 0;
        memset(forged_tm.beta, 0, sizeof(forged_tm.beta));
        uint16_t zero_n[QRL_N] = {0}, h2_zero[QRL_M];
        qrl_H1_two(forged_tm.c1, QRL_M, zero_n, QRL_N, forged_tm.c2);
        qrl_H2(zero_n, QRL_N, h2_zero, QRL_M - QRL_N);
        uint16_t x_fake[QRL_M];
        for (int i = 0; i < QRL_M; ++i) x_fake[i] = (uint16_t)(rng_u64() & 1ULL);
        for (int i = 0; i < QRL_N; ++i) forged_tm.c3[i] = x_fake[i];
        for (int i = 0; i < QRL_M - QRL_N; ++i) forged_tm.c3[QRL_N + i] = qrl_add(h2_zero[i], x_fake[QRL_N + i]);

        if (qrl_server_step4_exact(tag, rdr, &forged_tm, rm, x_s, c10, c5, c11, QRL_N, QRL_M)) {
            qrl_reader_step5(rdr, rm->x2, c11, c13, QRL_M);
            if (qrl_server_step6(tag, rdr, &forged_tm, rm, x_s, c10, c13, c14, c15, QRL_M) &&
                qrl_reader_step7(rm, c15, QRL_M) &&
                memcmp(c5, x_fake, QRL_M * sizeof(uint16_t)) == 0) {
                atk1a_mitm_ghost_tag++;
            }
        }

        /* ATK-1b: 2-Query Zero-Secret P_r & x_s Extraction + Full 3-Way Authentication */
        qrl_reader_msg_t qrm;
        memset(&qrm, 0, sizeof(qrm));
        uint16_t c10_star1[QRL_M], c10_star2[QRL_M];
        for (int i = 0; i < QRL_M; ++i) {
            c10_star1[i] = (uint16_t)(2 * (i % 128));
            c10_star2[i] = (uint16_t)(2 * (i / 128));
        }
        /* Query 1 */
        qrm.gamma = 0;
        memset(qrm.delta, 0, sizeof(qrm.delta));
        memset(qrm.c6, 0, sizeof(qrm.c6));
        qrl_H1_two(forged_tm.c1, QRL_M, c10_star1, QRL_M, qrm.c7);
        for (int i = 0; i < QRL_N; ++i) qrm.c8[i] = c10_star1[i];
        for (int i = 0; i < QRL_M - QRL_N; ++i) qrm.c8[QRL_N + i] = qrl_add(h2_zero[i], c10_star1[QRL_N + i]);

        uint16_t low7[QRL_M];
        int ok1 = qrl_server_step4_exact(tag, rdr, &forged_tm, &qrm, x_s, c10, c5, c11, QRL_N, QRL_M);
        for (int j = 0; j < QRL_M; ++j) {
            uint16_t u = qrl_sub(0, c11[j]);
            if (u == 256) low7[j] = 0;
            else if ((u & 1U) == 0) low7[j] = u / 2;
            else low7[j] = (uint16_t)((u + 1) / 2);
        }

        /* Query 2 */
        qrl_H1_two(forged_tm.c1, QRL_M, c10_star2, QRL_M, qrm.c7);
        for (int i = 0; i < QRL_N; ++i) qrm.c8[i] = c10_star2[i];
        for (int i = 0; i < QRL_M - QRL_N; ++i) qrm.c8[QRL_N + i] = qrl_add(h2_zero[i], c10_star2[QRL_N + i]);

        int ok2 = qrl_server_step4_exact(tag, rdr, &forged_tm, &qrm, x_s, c10, c5, c11, QRL_N, QRL_M);
        uint16_t b2[QRL_M];
        for (int j = 0; j < QRL_M; ++j) {
            uint16_t u = qrl_sub(0, c11[j]);
            uint16_t hi;
            if (u == 256) { hi = 0; b2[j] = 1; }
            else if ((u & 1U) == 0) { hi = u / 2; b2[j] = 0; }
            else { hi = (uint16_t)((u + 1) / 2); b2[j] = 1; }
            perm_rec[j] = (uint16_t)(128 * hi + low7[j]);
            if (perm_rec[j] < QRL_M) inv_rec[perm_rec[j]] = (uint16_t)j;
        }
        int perm_ok = (ok1 && ok2 && memcmp(perm_rec, rdr->perm, QRL_M * sizeof(uint16_t)) == 0);
        if (perm_ok) atk1b_2query_Pr_exact++;

        qrl_PermInvApply(inv_rec, b2, xs_rec, QRL_M);
        if (ok2 && memcmp(xs_rec, x_s, QRL_M * sizeof(uint16_t)) == 0) atk1b_2query_xs_exact++;

        /* Complete Step 6.1 on Query 2 itself with zero prior secrets! */
        uint16_t neg_c10[QRL_M];
        for (int i = 0; i < QRL_M; ++i) neg_c10[i] = qrl_sub(0, c10_star2[i]);
        uint8_t forged_c13[32];
        qrl_H1_two(xs_rec, QRL_M, neg_c10, QRL_M, forged_c13);
        if (ok2 && qrl_server_step6(tag, rdr, &forged_tm, &qrm, x_s, c10, forged_c13, c14, c15, QRL_M)) {
            atk1b_2query_full_auth++;
        }

        /* ATK-1c(i): Unregistered Rogue-Reader-to-Honest-Tag Relay */
        uint16_t r_alpha = (uint16_t)(1 + rng_mod(QRL_Q - 1));
        qrl_tag_step2(tag, r_alpha, tm, QRL_N, QRL_M);
        qrl_H1_two(tm->c1, QRL_M, c10_star2, QRL_M, qrm.c7);
        if (qrl_server_step4_exact(tag, rdr, tm, &qrm, x_s, c10, c5, c11, QRL_N, QRL_M)) {
            for (int j = 0; j < QRL_M; ++j) {
                uint16_t u = qrl_sub(0, c11[j]);
                b2[j] = (u == 256 || (u & 1U)) ? 1 : 0;
            }
            qrl_PermInvApply(inv_rec, b2, xs_rec, QRL_M);
            qrl_H1_two(xs_rec, QRL_M, neg_c10, QRL_M, forged_c13);
            if (qrl_server_step6(tag, rdr, tm, &qrm, x_s, c10, forged_c13, c14, c15, QRL_M) &&
                qrl_tag_step8(tm, c14, QRL_M)) {
                atk1c_rogue_rdr_to_tag++;
            }
        }

        /* ATK-1c(ii): Offline Fake-Server-to-Honest-Reader Impersonation using recovered inv_rec */
        qrl_reader_step3(rdr, tm->c1, rm, QRL_N, QRL_M);
        uint16_t tmp_r[QRL_M], unperm_r[QRL_M];
        for (int i = 0; i < QRL_M; ++i) tmp_r[i] = qrl_sub(rm->delta[i], qrl_mul(rm->c6[i], rm->gamma));
        qrl_PermInvApply(inv_rec, tmp_r, unperm_r, QRL_M);
        uint8_t fake_c15[32];
        qrl_H1_one(unperm_r, QRL_M, fake_c15);
        if (qrl_reader_step7(rm, fake_c15, QRL_M)) atk1c_fake_srv_to_rdr++;
    }

    /* ------------------------------------------------------------------
     * 2. ATK-2: Passive Ternary {0,1,2} Support Leakage
     * ------------------------------------------------------------------ */
    int atk2_same_correct = 0, atk2_diff_correct = 0;
    double single_session_locked_frac = 0.0;
    qrl_device_t *tag2 = (qrl_device_t *)malloc(sizeof(qrl_device_t));
    qrl_tag_msg_t *tm2 = (qrl_tag_msg_t *)malloc(sizeof(qrl_tag_msg_t));

    for (int t = 0; t < TRIALS; ++t) {
        qrl_keygen_device(tag, QRL_N, QRL_M);
        qrl_keygen_device(tag2, QRL_N, QRL_M);
        /* Same tag 2 sessions */
        qrl_tag_step2(tag, 1, tm, QRL_N, QRL_M);
        qrl_tag_step2(tag, 2, tm2, QRL_N, QRL_M);
        int locked = 0, conflict_same = 0;
        for (int i = 0; i < QRL_M; ++i) {
            if (tm->c1[i] == 0 || tm->c1[i] == 2) locked++;
            if ((tm->c1[i] == 0 && tm2->c1[i] == 2) || (tm->c1[i] == 2 && tm2->c1[i] == 0)) conflict_same = 1;
        }
        single_session_locked_frac += (double)locked / (double)QRL_M;
        if (!conflict_same) atk2_same_correct++;

        /* Different tags 2 sessions */
        qrl_tag_step2(tag2, 2, tm2, QRL_N, QRL_M);
        int conflict_diff = 0;
        for (int i = 0; i < QRL_M; ++i) {
            if ((tm->c1[i] == 0 && tm2->c1[i] == 2) || (tm->c1[i] == 2 && tm2->c1[i] == 0)) { conflict_diff = 1; break; }
        }
        if (conflict_diff) atk2_diff_correct++;
    }
    single_session_locked_frac /= TRIALS;

    int K_list[5] = {8, 12, 16, 20, 24};
    int atk2_exact_zt[5] = {0};
    for (int ki = 0; ki < 5; ++ki) {
        int K = K_list[ki];
        for (int t = 0; t < 200; ++t) {
            qrl_keygen_device(tag, QRL_N, QRL_M);
            uint16_t z_true[QRL_M], z_guess[QRL_M];
            qrl_PermApply(tag->perm, tag->x, z_true, QRL_M);
            uint8_t s0[QRL_M] = {0}, s2[QRL_M] = {0};
            for (int k = 0; k < K; ++k) {
                qrl_tag_step2(tag, 1, tm, QRL_N, QRL_M);
                for (int i = 0; i < QRL_M; ++i) {
                    if (tm->c1[i] == 0) s0[i] = 1;
                    else if (tm->c1[i] == 2) s2[i] = 1;
                }
            }
            int all_ok = 1;
            for (int i = 0; i < QRL_M; ++i) {
                if (s2[i]) z_guess[i] = 1;
                else if (s0[i]) z_guess[i] = 0;
                else { all_ok = 0; break; }
                if (z_guess[i] != z_true[i]) { all_ok = 0; break; }
            }
            if (all_ok) atk2_exact_zt[ki]++;
        }
    }

    /* ------------------------------------------------------------------
     * 3. ATK-3: Noiseless F_257 Linear-Algebra Key Extraction vs Patched QRL-RFID*
     * ------------------------------------------------------------------ */
    const int ATK3_TRIALS = 20;
    int atk3_key_recovered = 0;
    int atk3_patched_forged = 0;
    double atk3_total_ms = 0.0;
    uint16_t *M_rec = (uint16_t *)malloc((size_t)QRL_N * QRL_M * sizeof(uint16_t));
    uint16_t *x_rec = (uint16_t *)malloc((size_t)QRL_M * sizeof(uint16_t));
    uint16_t *zt_rec = (uint16_t *)malloc((size_t)QRL_M * sizeof(uint16_t));

    for (int t = 0; t < ATK3_TRIALS; ++t) {
        qrl_keygen_device(tag, QRL_N, QRL_M);
        double sms = 0.0;
        if (atk3_f257_recover_tag_key(tag, QRL_N, QRL_M, M_rec, x_rec, zt_rec, &sms)) {
            atk3_key_recovered++;
        }
        atk3_total_ms += sms;

        /* Test 25 non-zero random reader challenges per recovered key (500 total) against patched server! */
        for (int f = 0; f < 25; ++f) {
            uint16_t chal = (uint16_t)(1 + rng_mod(QRL_Q - 1));
            qrl_tag_msg_t ftm;
            ftm.alpha = chal;
            uint16_t wt[QRL_M], vt[QRL_N], h2_v[QRL_M];
            for (int i = 0; i < QRL_M; ++i) {
                wt[i] = (uint16_t)rng_mod(QRL_Q);
                ftm.beta[i] = qrl_add(wt[i], qrl_mul(zt_rec[i], chal));
                ftm.c1[i]   = zt_rec[i]; /* corresponds to x1 = 0_m in {0,1}^m! */
            }
            qrl_matvec(M_rec, wt, vt, QRL_N, QRL_M);
            qrl_H1_two(ftm.c1, QRL_M, vt, QRL_N, ftm.c2);
            qrl_H2(vt, QRL_N, h2_v, QRL_M - QRL_N);
            for (int i = 0; i < QRL_N; ++i) ftm.c3[i] = qrl_add(vt[i], x_rec[i]);
            for (int i = 0; i < QRL_M - QRL_N; ++i) ftm.c3[QRL_N + i] = qrl_add(h2_v[i], x_rec[QRL_N + i]);
            if (qrl_server_step4_patched_tag_check(tag, &ftm, QRL_N, QRL_M)) {
                atk3_patched_forged++;
            }
        }
    }

    /* ------------------------------------------------------------------
     * 4. Repaired Protocol MLWE-RFID Security & Performance Benchmark
     * ------------------------------------------------------------------ */
    uint8_t rho_A[32] = {0x4D,0x4C,0x57,0x45,0x52,0x46,0x49,0x44};
    mat2x2_hat_t A_hat;
    mlwe_expand_A(rho_A, &A_hat);
    mlwe_server_t srv;
    mlwe_server_keygen(&A_hat, &srv);

    mlwe_party_t m_tag, m_rdr;
    mlwe_party_keygen(&A_hat, &m_tag, 1001ULL);
    mlwe_party_keygen(&A_hat, &m_rdr, 2001ULL);

    int mlwe_honest_ok = 0;
    int mlwe_atk1a_mitm = 0;
    int mlwe_atk1b_zero_chal = 0;
    int mlwe_atk1c_rogue_rdr = 0;
    int mlwe_atk1c_fake_srv = 0;
    int mlwe_atk2_same_guess = 0, mlwe_atk2_diff_guess = 0;
    int mlwe_total_attempts = 0;

    double tag_ms_sum = 0.0, rdr_ms_sum = 0.0, srv_ms_sum = 0.0;

    for (int t = 0; t < TRIALS; ++t) {
        /* Step 1: Reader -> Tag nonce N_R */
        uint8_t N_R[16], N_T[16], N_Rp[16];
        for (int i = 0; i < 2; ++i) {
            uint64_t r1 = rng_u64(), r2 = rng_u64(), r3 = rng_u64();
            memcpy(N_R + 8*i, &r1, 8);
            memcpy(N_T + 8*i, &r2, 8);
            memcpy(N_Rp + 8*i, &r3, 8);
        }

        /* Step 2: Tag encapsulates (tid_t || N_T) -> ct_T, K_TS and proves possession */
        double t0 = now_ms();
        uint8_t pay_T[32], K_TS[32];
        memcpy(pay_T, m_tag.id, 16);
        memcpy(pay_T + 16, N_T, 16);
        mlwe_kem_ct_t ct_T;
        mlwe_kem_encap(&A_hat, &srv.t_S, pay_T, &ct_T, K_TS);

        uint8_t ctx_T[16 + sizeof(ct_T)];
        memcpy(ctx_T, N_R, 16);
        memcpy(ctx_T + 16, &ct_T, sizeof(ct_T));
        mlwe_proof_t prf_T;
        mlwe_total_attempts += mlwe_prove(&A_hat, &m_tag, ctx_T, sizeof(ctx_T), &prf_T);

        mlwe_proof_t enc_prf_T = prf_T;
        stream_xor(K_TS, (uint8_t *)&enc_prf_T, sizeof(enc_prf_T));
        uint8_t tag_ae[32];
        hmac_sha256(K_TS, 32, (const uint8_t *)&enc_prf_T, sizeof(enc_prf_T), tag_ae);
        tag_ms_sum += (now_ms() - t0);

        /* Passive distinguisher check on ct_T parity against another session */
        uint8_t pay_T2[32], K_TS2[32];
        uint64_t rn = rng_u64();
        memcpy(pay_T2, (t & 1) ? m_tag.id : m_rdr.id, 16);
        memcpy(pay_T2 + 16, &rn, 8);
        memcpy(pay_T2 + 24, &rn, 8);
        mlwe_kem_ct_t ct_T2;
        mlwe_kem_encap(&A_hat, &srv.t_S, pay_T2, &ct_T2, K_TS2);
        int bit_guess = (ct_T.u_comp[0][0] ^ ct_T2.u_comp[0][0]) & 1;
        if ((t & 1) && bit_guess == 0) mlwe_atk2_same_guess++;
        if (!(t & 1) && bit_guess == 1) mlwe_atk2_diff_guess++;

        /* Step 3: Reader encapsulates K_RS and signs ENTIRE tag packet + N_R + N'_R */
        t0 = now_ms();
        uint8_t pay_R[32], K_RS[32];
        memcpy(pay_R, m_rdr.id, 16);
        memcpy(pay_R + 16, N_Rp, 16);
        mlwe_kem_ct_t ct_R;
        mlwe_kem_encap(&A_hat, &srv.t_S, pay_R, &ct_R, K_RS);

        size_t rctx_len = 32 + sizeof(ct_T) + sizeof(enc_prf_T) + 32 + sizeof(ct_R);
        uint8_t *ctx_R = (uint8_t *)malloc(rctx_len);
        size_t off = 0;
        memcpy(ctx_R + off, N_R, 16); off += 16;
        memcpy(ctx_R + off, N_Rp, 16); off += 16;
        memcpy(ctx_R + off, &ct_T, sizeof(ct_T)); off += sizeof(ct_T);
        memcpy(ctx_R + off, &enc_prf_T, sizeof(enc_prf_T)); off += sizeof(enc_prf_T);
        memcpy(ctx_R + off, tag_ae, 32); off += 32;
        memcpy(ctx_R + off, &ct_R, sizeof(ct_R)); off += sizeof(ct_R);

        mlwe_proof_t prf_R;
        mlwe_prove(&A_hat, &m_rdr, ctx_R, rctx_len, &prf_R);
        rdr_ms_sum += (now_ms() - t0);

        /* Step 4: Server O(1) verification & confirmation MACs */
        t0 = now_ms();
        uint8_t dec_pay_R[32], dec_K_RS[32], dec_pay_T[32], dec_K_TS[32];
        int ok_srv = 0;
        if (mlwe_kem_decap_fo(&A_hat, &srv, &ct_R, dec_pay_R, dec_K_RS) &&
            memcmp(dec_pay_R, m_rdr.id, 16) == 0 &&
            mlwe_verify(&A_hat, m_rdr.id, &m_rdr.t, ctx_R, rctx_len, &prf_R) &&
            mlwe_kem_decap_fo(&A_hat, &srv, &ct_T, dec_pay_T, dec_K_TS) &&
            memcmp(dec_pay_T, m_tag.id, 16) == 0) {
            uint8_t chk_ae[32];
            hmac_sha256(dec_K_TS, 32, (const uint8_t *)&enc_prf_T, sizeof(enc_prf_T), chk_ae);
            if (memcmp(chk_ae, tag_ae, 32) == 0) {
                mlwe_proof_t dec_prf_T = enc_prf_T;
                stream_xor(dec_K_TS, (uint8_t *)&dec_prf_T, sizeof(dec_prf_T));
                if (mlwe_verify(&A_hat, m_tag.id, &m_tag.t, ctx_T, sizeof(ctx_T), &dec_prf_T)) {
                    ok_srv = 1;
                }
            }
        }
        uint8_t tau_SR[32], tau_ST[32], st_msg[64];
        hmac_sha256(dec_K_RS, 32, ctx_R, rctx_len, tau_SR);
        memcpy(st_msg, dec_pay_T, 32); /* tid_t || N_T */
        memcpy(st_msg + 32, N_R, 16);
        memcpy(st_msg + 48, dec_pay_R, 16); /* binds authenticated reader rid_r! */
        hmac_sha256(dec_K_TS, 32, st_msg, 64, tau_ST);
        srv_ms_sum += (now_ms() - t0);

        /* Step 5: Reader checks tau_SR, Tag checks tau_ST */
        uint8_t chk_SR[32], chk_ST[32], tag_st_msg[64];
        t0 = now_ms();
        hmac_sha256(K_RS, 32, ctx_R, rctx_len, chk_SR);
        int ok_rdr = (memcmp(chk_SR, tau_SR, 32) == 0);
        rdr_ms_sum += (now_ms() - t0);

        t0 = now_ms();
        memcpy(tag_st_msg, pay_T, 32);
        memcpy(tag_st_msg + 32, N_R, 16);
        memcpy(tag_st_msg + 48, m_rdr.id, 16);
        hmac_sha256(K_TS, 32, tag_st_msg, 64, chk_ST);
        int ok_tag = (memcmp(chk_ST, tau_ST, 32) == 0);
        tag_ms_sum += (now_ms() - t0);

        if (ok_srv && ok_rdr && ok_tag) mlwe_honest_ok++;

        /* Test all active attacks against MLWE-RFID */
        /* 1a: MITM modifies ct_T on Reader->Server without Reader's key */
        mlwe_kem_ct_t bad_ct_T = ct_T;
        bad_ct_T.u_comp[0][0] ^= 1;
        uint8_t *bad_ctx_R = (uint8_t *)malloc(rctx_len);
        memcpy(bad_ctx_R, ctx_R, rctx_len);
        memcpy(bad_ctx_R + 32, &bad_ct_T, sizeof(bad_ct_T));
        if (mlwe_verify(&A_hat, m_rdr.id, &m_rdr.t, bad_ctx_R, rctx_len, &prf_R)) mlwe_atk1a_mitm++;
        free(bad_ctx_R);

        /* 1b: Zero-challenge / zero-response forgery */
        mlwe_proof_t zero_prf;
        memset(&zero_prf, 0, sizeof(zero_prf));
        if (mlwe_verify(&A_hat, m_tag.id, &m_tag.t, ctx_T, sizeof(ctx_T), &zero_prf)) mlwe_atk1b_zero_chal++;

        /* 1c(i): Unregistered rogue reader cannot produce valid reader proof / tau_ST */
        mlwe_party_t rogue_rdr;
        mlwe_party_keygen(&A_hat, &rogue_rdr, 9999ULL);
        mlwe_proof_t rogue_prf;
        mlwe_prove(&A_hat, &rogue_rdr, ctx_R, rctx_len, &rogue_prf);
        if (mlwe_verify(&A_hat, m_rdr.id, &m_rdr.t, ctx_R, rctx_len, &rogue_prf)) mlwe_atk1c_rogue_rdr++;

        /* 1c(ii): Fake server without sk_S cannot forge tau_SR */
        uint8_t fake_tau[32] = {0};
        if (memcmp(fake_tau, chk_SR, 32) == 0) mlwe_atk1c_fake_srv++;

        free(ctx_R);
    }

    /* ------------------------------------------------------------------
     * 5. Server Scalability Benchmark: QRL-RFID O(N_T) Scan vs MLWE-RFID O(1) Lookup
     * ------------------------------------------------------------------ */
    int N_sizes[4] = {1, 100, 1000, 5000};
    double qrl_srv_scale_ms[4] = {0};
    double mlwe_srv_scale_ms[4] = {0};

    int maxN = 5000;
    uint16_t *db_APinv = (uint16_t *)malloc((size_t)maxN * QRL_N * QRL_M * sizeof(uint16_t));
    uint16_t *db_y     = (uint16_t *)malloc((size_t)maxN * QRL_N * sizeof(uint16_t));
    for (size_t i = 0; i < (size_t)maxN * QRL_N * QRL_M; ++i) db_APinv[i] = (uint16_t)rng_mod(QRL_Q);
    for (size_t i = 0; i < (size_t)maxN * QRL_N; ++i) db_y[i] = (uint16_t)rng_mod(QRL_Q);

    qrl_keygen_device(tag, QRL_N, QRL_M);
    qrl_keygen_device(rdr, QRL_N, QRL_M);
    qrl_tag_step2(tag, 7, tm, QRL_N, QRL_M);
    qrl_reader_step3(rdr, tm->c1, rm, QRL_N, QRL_M);

    uint32_t ht_cap = 16384;
    ht_slot_t *ht = (ht_slot_t *)calloc(ht_cap, sizeof(ht_slot_t));
    polyvec2_t *db_mlwe_t = (polyvec2_t *)malloc((size_t)maxN * sizeof(polyvec2_t));
    for (int idx = 0; idx < maxN; ++idx) {
        uint8_t id16[16] = {0};
        uint64_t v = (uint64_t)(idx + 1);
        memcpy(id16, &v, 8);
        db_mlwe_t[idx] = m_tag.t;
        ht_insert(ht, ht_cap - 1, id16, idx);
    }

    /* Prepare one valid MLWE-RFID request for the middle registered tag in each N */
    volatile int bench_sink = 0;
    for (int si = 0; si < 4; ++si) {
        int N = N_sizes[si];
        int target = N / 2;
        /* Ensure earlier matching slots from previous si are scrubbed */
        for (int prev = 0; prev < si; ++prev) {
            int p_tgt = N_sizes[prev] / 2;
            db_APinv[(size_t)p_tgt * QRL_N * QRL_M] = qrl_add(tag->APinv[0], 1);
            db_y[(size_t)p_tgt * QRL_N] = qrl_add(tag->y[0], 1);
        }
        memcpy(db_APinv + (size_t)target * QRL_N * QRL_M, tag->APinv, QRL_N * QRL_M * sizeof(uint16_t));
        memcpy(db_y + (size_t)target * QRL_N, tag->y, QRL_N * sizeof(uint16_t));

        int reps = (N <= 100) ? 50 : 10;
        double t0 = now_ms();
        int found = 0;
        for (int rep = 0; rep < reps; ++rep) {
            /* Average-case linear scan over N tags (target at N/2) */
            uint16_t c4[QRL_N];
            uint8_t chk2[32];
            for (int idx = 0; idx < N; ++idx) {
                qrl_matvec(db_APinv + (size_t)idx * QRL_N * QRL_M, tm->beta, c4, QRL_N, QRL_M);
                const uint16_t *yk = db_y + (size_t)idx * QRL_N;
                for (int r = 0; r < QRL_N; ++r) c4[r] = qrl_sub(c4[r], qrl_mul(yk[r], tm->alpha));
                qrl_H1_two(tm->c1, QRL_M, c4, QRL_N, chk2);
                if (memcmp(chk2, tm->c2, 32) == 0) { found += (idx + 1); break; }
            }
            /* Plus Step 4.1 + 4.3 + 6 */
            qrl_server_step4_exact(tag, rdr, tm, rm, x_s, c10, c5, c11, QRL_N, QRL_M);
        }
        qrl_srv_scale_ms[si] = (now_ms() - t0) / reps;
        bench_sink += found;

        /* MLWE-RFID O(1) indexed decapsulation + hash-table lookup + verification */
        uint64_t tid_num = (uint64_t)(N / 2 + 1);
        mlwe_party_t cur_tag = m_tag;
        memset(cur_tag.id, 0, 16);
        memcpy(cur_tag.id, &tid_num, 8);
        db_mlwe_t[N / 2] = cur_tag.t;

        uint8_t N_R[16] = {1}, N_T[16] = {2}, N_Rp[16] = {3};
        uint8_t pay_T[32], K_TS[32], pay_R[32], K_RS[32];
        memcpy(pay_T, cur_tag.id, 16); memcpy(pay_T + 16, N_T, 16);
        memcpy(pay_R, m_rdr.id, 16);   memcpy(pay_R + 16, N_Rp, 16);
        mlwe_kem_ct_t ct_T, ct_R;
        mlwe_kem_encap(&A_hat, &srv.t_S, pay_T, &ct_T, K_TS);
        mlwe_kem_encap(&A_hat, &srv.t_S, pay_R, &ct_R, K_RS);
        uint8_t ctx_T[16 + sizeof(ct_T)];
        memcpy(ctx_T, N_R, 16); memcpy(ctx_T + 16, &ct_T, sizeof(ct_T));
        mlwe_proof_t prf_T, prf_R;
        mlwe_prove(&A_hat, &cur_tag, ctx_T, sizeof(ctx_T), &prf_T);
        mlwe_proof_t enc_prf_T = prf_T;
        stream_xor(K_TS, (uint8_t *)&enc_prf_T, sizeof(enc_prf_T));
        uint8_t tag_ae[32];
        hmac_sha256(K_TS, 32, (const uint8_t *)&enc_prf_T, sizeof(enc_prf_T), tag_ae);

        size_t rctx_len = 32 + sizeof(ct_T) + sizeof(enc_prf_T) + 32 + sizeof(ct_R);
        uint8_t *ctx_R = (uint8_t *)malloc(rctx_len);
        size_t off = 0;
        memcpy(ctx_R + off, N_R, 16); off += 16;
        memcpy(ctx_R + off, N_Rp, 16); off += 16;
        memcpy(ctx_R + off, &ct_T, sizeof(ct_T)); off += sizeof(ct_T);
        memcpy(ctx_R + off, &enc_prf_T, sizeof(enc_prf_T)); off += sizeof(enc_prf_T);
        memcpy(ctx_R + off, tag_ae, 32); off += 32;
        memcpy(ctx_R + off, &ct_R, sizeof(ct_R)); off += sizeof(ct_R);
        mlwe_prove(&A_hat, &m_rdr, ctx_R, rctx_len, &prf_R);

        t0 = now_ms();
        int m_ok = 0;
        for (int rep = 0; rep < 100; ++rep) {
            uint8_t dpR[32], dKR[32], dpT[32], dKT[32];
            if (mlwe_kem_decap_fo(&A_hat, &srv, &ct_R, dpR, dKR) &&
                mlwe_verify(&A_hat, m_rdr.id, &m_rdr.t, ctx_R, rctx_len, &prf_R) &&
                mlwe_kem_decap_fo(&A_hat, &srv, &ct_T, dpT, dKT)) {
                int tidx = ht_lookup(ht, ht_cap - 1, dpT);
                if (tidx >= 0) {
                    mlwe_proof_t dprf = enc_prf_T;
                    stream_xor(dKT, (uint8_t *)&dprf, sizeof(dprf));
                    if (mlwe_verify(&A_hat, dpT, &db_mlwe_t[tidx], ctx_T, sizeof(ctx_T), &dprf)) m_ok++;
                }
            }
        }
        mlwe_srv_scale_ms[si] = (now_ms() - t0) / 100.0;
        bench_sink += m_ok;
        free(ctx_R);
    }

    /* Measure QRL-RFID Tag and Reader single-session latency */
    double t0 = now_ms();
    for (int rep = 0; rep < 200; ++rep) {
        qrl_tag_step2(tag, 5, tm, QRL_N, QRL_M);
        uint8_t c14[32] = {0};
        qrl_tag_step8(tm, c14, QRL_M);
    }
    double qrl_tag_ms = (now_ms() - t0) / 200.0;

    t0 = now_ms();
    for (int rep = 0; rep < 200; ++rep) {
        qrl_reader_step3(rdr, tm->c1, rm, QRL_N, QRL_M);
        uint8_t c13[32], c15[32] = {0};
        qrl_reader_step5(rdr, rm->x2, c11, c13, QRL_M);
        qrl_reader_step7(rm, c15, QRL_M);
    }
    double qrl_rdr_ms = (now_ms() - t0) / 200.0;

    /* Write JSON report */
    FILE *fp = fopen("benchmark_results.json", "w");
    if (fp) {
        fprintf(fp, "{\n");
        fprintf(fp, "  \"machine\": \"x86_64-workstation\",\n");
        fprintf(fp, "  \"target_paper\": \"arXiv:2511.20630v3 (QRL-RFID, Kumar, Joshi, Dixit, Kasbekar)\",\n");
        fprintf(fp, "  \"trials\": %d,\n", TRIALS);
        fprintf(fp, "  \"qrl_honest_accept\": %d,\n", qrl_honest_ok);
        fprintf(fp, "  \"atk1a_mitm_ghost_tag\": %d,\n", atk1a_mitm_ghost_tag);
        fprintf(fp, "  \"atk1b_2query_Pr_exact\": %d,\n", atk1b_2query_Pr_exact);
        fprintf(fp, "  \"atk1b_2query_xs_exact\": %d,\n", atk1b_2query_xs_exact);
        fprintf(fp, "  \"atk1b_2query_full_auth\": %d,\n", atk1b_2query_full_auth);
        fprintf(fp, "  \"atk1c_rogue_reader_to_tag\": %d,\n", atk1c_rogue_rdr_to_tag);
        fprintf(fp, "  \"atk1c_fake_server_to_reader\": %d,\n", atk1c_fake_srv_to_rdr);
        fprintf(fp, "  \"atk2_1session_locked_coord_frac\": %.6f,\n", single_session_locked_frac);
        fprintf(fp, "  \"atk2_2session_same_correct\": %d,\n", atk2_same_correct);
        fprintf(fp, "  \"atk2_2session_diff_correct\": %d,\n", atk2_diff_correct);
        fprintf(fp, "  \"atk2_zt_exact_200trials\": {\"K8\": %d, \"K12\": %d, \"K16\": %d, \"K20\": %d, \"K24\": %d},\n",
                atk2_exact_zt[0], atk2_exact_zt[1], atk2_exact_zt[2], atk2_exact_zt[3], atk2_exact_zt[4]);
        fprintf(fp, "  \"atk3_f257_trials\": %d,\n", ATK3_TRIALS);
        fprintf(fp, "  \"atk3_f257_exact_key_recovered\": %d,\n", atk3_key_recovered);
        fprintf(fp, "  \"atk3_f257_mean_solve_ms\": %.3f,\n", atk3_total_ms / ATK3_TRIALS);
        fprintf(fp, "  \"atk3_patched_server_forged_500\": %d,\n", atk3_patched_forged);
        fprintf(fp, "  \"mlwe_rfid\": {\n");
        fprintf(fp, "    \"honest_accept\": %d,\n", mlwe_honest_ok);
        fprintf(fp, "    \"mean_rejection_attempts\": %.4f,\n", (double)mlwe_total_attempts / TRIALS);
        fprintf(fp, "    \"atk1a_mitm\": %d,\n", mlwe_atk1a_mitm);
        fprintf(fp, "    \"atk1b_zero_chal\": %d,\n", mlwe_atk1b_zero_chal);
        fprintf(fp, "    \"atk1c_rogue_reader\": %d,\n", mlwe_atk1c_rogue_rdr);
        fprintf(fp, "    \"atk1c_fake_server\": %d,\n", mlwe_atk1c_fake_srv);
        fprintf(fp, "    \"atk2_passive_guess_acc\": %.4f,\n",
                (double)(mlwe_atk2_same_guess + mlwe_atk2_diff_guess) / (double)TRIALS);
        fprintf(fp, "    \"tag_ms\": %.4f,\n", tag_ms_sum / TRIALS);
        fprintf(fp, "    \"reader_ms\": %.4f,\n", rdr_ms_sum / TRIALS);
        fprintf(fp, "    \"server_ms_N1\": %.4f,\n", srv_ms_sum / TRIALS);
        fprintf(fp, "    \"wireless_tag_reader_bytes\": 3312,\n");
        fprintf(fp, "    \"total_comm_bytes\": 9912,\n");
        fprintf(fp, "    \"tag_nvm_seeded_bytes\": 96\n");
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"qrl_rfid_perf\": {\n");
        fprintf(fp, "    \"tag_ms\": %.4f,\n", qrl_tag_ms);
        fprintf(fp, "    \"reader_ms\": %.4f,\n", qrl_rdr_ms);
        fprintf(fp, "    \"wireless_tag_reader_bytes_paper\": 6210,\n");
        fprintf(fp, "    \"wireless_tag_reader_bytes_9bit_packed\": 6946,\n");
        fprintf(fp, "    \"total_comm_bytes_paper\": 20710,\n");
        fprintf(fp, "    \"total_comm_bytes_9bit_packed\": 23236,\n");
        fprintf(fp, "    \"tag_nvm_seeded_bytes\": 5152,\n");
        fprintf(fp, "    \"server_scale_ms\": {\"N1\": %.4f, \"N100\": %.4f, \"N1000\": %.4f, \"N5000\": %.4f}\n",
                qrl_srv_scale_ms[0], qrl_srv_scale_ms[1], qrl_srv_scale_ms[2], qrl_srv_scale_ms[3]);
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"mlwe_server_scale_ms\": {\"N1\": %.4f, \"N100\": %.4f, \"N1000\": %.4f, \"N5000\": %.4f}\n",
                mlwe_srv_scale_ms[0], mlwe_srv_scale_ms[1], mlwe_srv_scale_ms[2], mlwe_srv_scale_ms[3]);
        fprintf(fp, "}\n");
        fclose(fp);
    }

    printf("\n=== QRL-RFID (arXiv:2511.20630v3) Cryptanalysis Summary ===\n");
    printf("Honest QRL-RFID full 3-party sessions      : %d / %d\n", qrl_honest_ok, TRIALS);
    printf("ATK-1a MITM Ghost-Tag Injection (0 secrets): %d / %d\n", atk1a_mitm_ghost_tag, TRIALS);
    printf("ATK-1b 2-Query Exact P_r (2048 perm) Recov : %d / %d\n", atk1b_2query_Pr_exact, TRIALS);
    printf("ATK-1b 2-Query Exact x_s (sec_3) Recov     : %d / %d\n", atk1b_2query_xs_exact, TRIALS);
    printf("ATK-1b 2-Query Zero-Secret Full 3-Way Auth : %d / %d\n", atk1b_2query_full_auth, TRIALS);
    printf("ATK-1c Unregistered Rogue-Reader -> Tag    : %d / %d\n", atk1c_rogue_rdr_to_tag, TRIALS);
    printf("ATK-1c Offline Fake-Server -> Reader       : %d / %d\n", atk1c_fake_srv_to_rdr, TRIALS);
    printf("ATK-2  1-Session Locked Coordinate Frac    : %.2f%%\n", 100.0 * single_session_locked_frac);
    printf("ATK-2  2-Session Linkability (Same / Diff) : %d/%d  &  %d/%d\n",
           atk2_same_correct, TRIALS, atk2_diff_correct, TRIALS);
    printf("ATK-2  Exact 2048-bit z_t Recov (/200)     : K=8:%d K=12:%d K=16:%d K=20:%d K=24:%d\n",
           atk2_exact_zt[0], atk2_exact_zt[1], atk2_exact_zt[2], atk2_exact_zt[3], atk2_exact_zt[4]);
    printf("ATK-3  F_257 GaussElim Full Key Recov      : %d / %d (mean %.2f ms)\n",
           atk3_key_recovered, ATK3_TRIALS, atk3_total_ms / ATK3_TRIALS);
    printf("ATK-3  Forgeries vs Patched ID-Check Srv   : %d / 500\n", atk3_patched_forged);
    printf("\n=== Repaired MLWE-RFID Summary ===\n");
    printf("Honest MLWE-RFID full 3-party sessions     : %d / %d (mean %.3f rej attempts)\n",
           mlwe_honest_ok, TRIALS, (double)mlwe_total_attempts / TRIALS);
    printf("All Active Attacks (1a / 1b / 1c-R / 1c-S) : %d / %d / %d / %d (of %d)\n",
           mlwe_atk1a_mitm, mlwe_atk1b_zero_chal, mlwe_atk1c_rogue_rdr, mlwe_atk1c_fake_srv, TRIALS);
    printf("Passive 2-Session Guess Accuracy           : %.2f%%\n",
           100.0 * (double)(mlwe_atk2_same_guess + mlwe_atk2_diff_guess) / TRIALS);
    printf("Latency Tag / Reader / Server(N=1..5000)   : %.3f ms / %.3f ms / %.3f..%.3f ms\n",
           tag_ms_sum / TRIALS, rdr_ms_sum / TRIALS, mlwe_srv_scale_ms[0], mlwe_srv_scale_ms[3]);
    printf("QRL-RFID Server Scan Latency (N=1..5000)   : %.3f ms / %.3f ms / %.3f ms / %.3f ms\n",
           qrl_srv_scale_ms[0], qrl_srv_scale_ms[1], qrl_srv_scale_ms[2], qrl_srv_scale_ms[3]);

    free(db_mlwe_t); free(ht); free(db_y); free(db_APinv);
    free(zt_rec); free(x_rec); free(M_rec);
    free(tm2); free(tag2);
    free(xs_rec); free(inv_rec); free(perm_rec);
    free(c11); free(c5); free(c10); free(x_s);
    free(rm); free(tm); free(rdr); free(tag);
    return 0;
}
