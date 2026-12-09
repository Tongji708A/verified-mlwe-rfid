# Verified MLWE-RFID: Cryptanalysis of Lattice-Based Three-Party RFID Authentication (arXiv:2511.20630v3), Rejection-Sampled Module-LWE Repair & Lean 4 Formalization [Preliminary Work]

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.


[![Lean CI](https://github.com/Tongji708A/verified-mlwe-rfid/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-mlwe-rfid/actions/workflows/lean_action_ci.yml)

> [!WARNING]
> **Preliminary Work Status Notice**: This repository hosts **preliminary academic research work** (December 2026), including an **unrefereed preliminary working manuscript** ([`paper/MLWE-RFID-Preliminary-Draft.pdf`](paper/MLWE-RFID-Preliminary-Draft.pdf)), reproducible native C11 cryptanalysis and 256-point negacyclic NTT Module-LWE benchmark code ([`experiments/mlwe_rfid_eval.c`](experiments/mlwe_rfid_eval.c)), and mechanized Lean 4.31.0 formal proofs ([`VerifiedMLWERFID/`](VerifiedMLWERFID)). All theoretical analyses, protocol specifications, and empirical measurements represent ongoing preliminary research that has **not yet undergone peer review** and may be revised in subsequent versions.

> [!NOTE]
> **Mandatory Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, protocol designs, any applicable patent rights, and academic credit for external baseline constructions analyzed in this repository—specifically *Quantum-Resistant Authentication Scheme for RFID Systems Using Lattice-Based Cryptography* ([arXiv:2511.20630v3](https://arxiv.org/abs/2511.20630)) by Vaibhav Kumar, Kaiwalya Joshi, Bhavya Dixit, and Gaurav S. Kasbekar—belong **exclusively to their respective original authors and rightsholders**. This repository is an independent, non-commercial academic effort provided strictly **"AS IS"**, without warranty of any kind, express or implied, for academic research and educational verification only; it claims no ownership, endorsement, affiliation, or license over any external work, and is not intended for production deployment without independent security review.

---

## Preliminary Working Paper & Reproducible Artifacts

- **Preliminary Manuscript PDF**: [**`paper/MLWE-RFID-Preliminary-Draft.pdf`**](paper/MLWE-RFID-Preliminary-Draft.pdf) — *Rejection-Sampled Module-LWE Three-Party RFID Authentication via Zero-Challenge and Noiseless-Lattice Cryptanalysis* by Hao Xu (College of Electronic and Information Engineering, Tongji University, December 2026, Preliminary Working Draft).
- **LaTeX Source & Vector Figures**: [`paper/main.tex`](paper/main.tex), [`paper/refs.bib`](paper/refs.bib), [`paper/figures/fig_mlwe_rfid_eval.pdf`](paper/figures/fig_mlwe_rfid_eval.pdf).
- **Self-Contained Native C11 `QRL-RFID` Cryptanalysis & `MLWE-RFID` 256-Point NTT Suite**: [`experiments/mlwe_rfid_eval.c`](experiments/mlwe_rfid_eval.c) and [`experiments/benchmark_results.json`](experiments/benchmark_results.json) (compiled via `clang 22.1.4 -O3 -std=c11`).
- **Zero-`sorry` Lean 4.31.0 Formalization**: [`VerifiedMLWERFID/`](VerifiedMLWERFID) (`28` machine-checked declarations pinned to `Lean 4.31.0` + `mathlib v4.31.0`, audited in [`VerifiedMLWERFID/Audit/Axioms.lean`](VerifiedMLWERFID/Audit/Axioms.lean)).

---

## What Problems Were Identified in `arXiv:2511.20630v3` (`QRL-RFID`) & How We Improved Them in `MLWE-RFID`

While mechanizing Steps 1–8 (`m = 2048, n = 64, q = 257`) and the AVISPA Dolev–Yao claims of `QRL-RFID` ([arXiv:2511.20630v3](https://arxiv.org/abs/2511.20630)), we uncovered **four structural algebraic and protocol collapses**, and constructed **`MLWE-RFID`** (*Rejection-Sampled Module-LWE Three-Party RFID Authentication with Worst-Case-Zero-Error Anonymous Envelopes*) over `R_q = Z_q[X]/(X^256 + 1)` (`q = 8,380,417, k = 2`) to resolve all four:

1. **`ATK-1` — Zero-Challenge Annihilation, `Reader → Server` Ghost-Tag MITM & 2-Query Zero-Secret `P_r` / `x_s` Oracle Extraction (Refutes Sections 5.1, 5.2, 5.4 & AVISPA `auth_1/auth_2/sec_3`)**:
   - **Problem in `QRL-RFID`**: Steps 4.1–4.2 neither reject `α = 0` / `γ = 0` nor verify the extracted IDs `c_10 == x_r` and `c_5 == x_t` (checking only `c_7 == H_1(c_1, c_10)` and `c_2 == H_1(c_1, c_4)`), while `c_7 = H_1(c_1, x_r)` omits `(α, β, c_2, c_3)`.
     - **`ATK-1a` (`Reader → Server` Ghost-Tag MITM)**: Replacing `(α, β, c_2, c_3)` with `(0, 0_m, H_1(c_1, 0_n), (0_n || H_2(0_n)) + x_fake)` forces `c_4 = 0_n` and makes both the Server and honest Reader accept any forged tag ID `c_5 = x_fake` with **zero tag secrets** (`500/500 = 100.0%`).
     - **`ATK-1b` (2-Query Zero-Secret `P_r` & `x_s` Oracle + Full 3-Way Authentication)**: Sending two zero-challenge queries with `c_10*^(1) = 2(i mod 128)` and `c_10*^(2) = 2(i / 128)` causes Step 4.3 to return `c_11^(k) = P_r(x_s^(k) - 2 v^(k)) mod 257`. Disjoint parity separation in `Z_257` (`{0,2,...,254}` vs `{256,1,3,...,253}`) recovers all `2048` entries of `P_r` (`500/500 = 100.0%`) and the Server's secret `x_s` (`sec_3`, `500/500 = 100.0%`), passing Step 6.1 on Query 2 itself with **zero prior secrets and zero eavesdropping** (`500/500 = 100.0%`).
     - **`ATK-1c` (Rogue-Reader Relay & Offline Fake-Server Impersonation)**: Unregistered rogue readers relay honest tag commitments through the zero-secret reader bypass to deceive tags in Step 8 (`500/500 = 100.0%`), while extracted `P_r^-1` lets offline fake servers forge `c_15 = H_1(P_r^-1(δ - c_6 γ))` to deceive honest readers in Step 7 (`500/500 = 100.0%`).
   - **Improvement in `MLWE-RFID`**: Enforces strictly non-zero sparse challenges `c ∈ B_32` (`||c||_1 = 32 > 0`), explicit `O(1)` registered-key lookup `(tid_t ↦ t_t, rid_r ↦ t_r)`, full-context Reader proof over `(N_R, N'_R, ct_T, ae_T, ct_R)`, and `rid_r`-bound Server-to-Tag confirmation `τ_ST`, reducing all active attacks to **`0/500` (`0.0%`)**.

2. **`ATK-2` — Non-Wrapping `(0, 1, 2)` Binary Addition Leakage & 2-Session Passive Unlinkability Collapse (Refutes Sections 5.7 & 5.8)**:
   - **Problem in `QRL-RFID`**: Because `P_t, P_r` are permutation matrices and `x_t, x_1, x_r, x_2 ∈ {0, 1}^2048` while `q = 257 >= 3`, `c_1 = P_t(x_t + x_1) mod 257` never wraps modulo `257`: observing `(c_1)_j = 0` locks `(P_t x_t)_j = 0` and `(c_1)_j = 2` locks `(P_t x_t)_j = 1`. One passive session locks `49.98%` of bits; two passive sessions distinguish same-tag vs. distinct-tag transcripts in **`1,000/1,000` (`100.0%`)** pairs (`1 - (7/8)^2048 ≈ 1 - 2^-395.3`); and `K = 24` passive sessions recover all `2048` bits of `z_t = P_t x_t` in **`200/200` (`100.0%`)** trials (additionally exposing `P_r x_s = c_11 - c_6 + z_r` in cleartext).
   - **Improvement in `MLWE-RFID`**: Encrypts `(tid_t || N_T)` inside an IND-CCA2 FO-transformed Module-LWE anonymous envelope `ct_T` (`896 B`) and applies Lyubashevsky rejection sampling (`||z||_∞ <= B - κ`) whose accepted responses are **statistically uniform (`Δ_TV = 0`)** independent of `(s, e)`, yielding `52.80%` coin-toss passive guessing accuracy.

3. **`ATK-3` — Noiseless `𝔽_257` Gaussian-Elimination Full Key Recovery Bypassing ISIS Even Against a Patched ID-Checking Server `QRL-RFID*` (Refutes Section 5.5 & Claimed `100`-Bit Quantum Security)**:
   - **Problem in `QRL-RFID`**: Even if `QRL-RFID` is patched (`QRL-RFID*`) to enforce `α != 0`, `γ != 0`, `c_5 == x_t`, `c_10 == x_r`, and full-transcript `c_7`, `β = P_t u_t + α z_t` and `c_3 = (A_t u_t || H_2(A_t u_t)) + x_t` contain **zero LWE/ISIS noise**. Once `z_t` is passively learned, `w_t = β - α z_t = P_t u_t` turns the first `n = 64` coordinates of `c_3` into an exact noiseless affine system `c_3[1..64] = (A_t P_t^-1) w_t + x_t[1..64]` over `𝔽_257`. Upper-triangular Gaussian elimination across `K = 2,068` passive transcripts recovers the exact `64 × 2048` matrix `M_t = A_t P_t^-1` and exact `2048`-bit secret `x_t` in **`20/20` (`100.0%`)** full-scale trials in **`989.80` ms** (`0.99 s`), forging **`500/500` (`100.0%`)** tag sessions for arbitrary `α ∈ Z_257^×` against `QRL-RFID*` without ever recovering `P_t` or solving ISIS.
   - **Improvement in `MLWE-RFID`**: Long-term keys `t = A s + e` incorporate Module-LWE noise over `R_8380417^2`, while rejection-sampled short masks `(y_1, y_2)` leak zero linear equations across arbitrarily many sessions (`mlwe_special_soundness_short_msis_extraction`).

4. **`ATK-4` — AVISPA Symbolic Abstraction Collapse, `O(N_T)` Unindexed Server-Scan Bottleneck & `20.71 KB` Bandwidth Inflation (Refutes Sections 5.9, 6 & 7)**:
   - **Problem in `QRL-RFID`**: Merging `Tag` and `Reader` into `TR` and replacing modular lattice equations with `{M'.X2'}_K` hid all algebraic attacks from AVISPA, while per-tag secret matrices `(A_t, P_t)` without an index force an `O(N_T)` linear server scan (`57.910 ms` at `N_T = 5,000`) and `20,710 B` (`23,236 B` 9-bit packed) wire traffic.
   - **Improvement in `MLWE-RFID`**: Decapsulates `ct_T` once under `sk_S` (`0` decryption failures: worst-case noise `1,314,563 < ⌊q/4⌋ = 2,095,104`) and indexes `tid_t` in an `O(1)` hash table (**`0.279 ms` at `N_T = 5,000`, `207.3×` faster**), cutting seeded Tag NVM **`53.7×`** (`5,152 B → 96 B`), wireless traffic **`1.88×`** (`6,210 B → 3,312 B`), and total traffic **`2.09×`** (`20,710 B → 9,912 B`).

---

## What We Accomplished & Native C11 Benchmark Summary

| Metric / Configuration | Baseline `QRL-RFID` (`arXiv:2511.20630v3`) | Proposed `MLWE-RFID` |
|---|---:|---:|
| `ATK-1a` `Reader → Server` MITM Ghost-Tag Forgery | `500/500` (`100.0%` broken) | `0/500` (`0.0%`) |
| `ATK-1b` 2-Query Zero-Secret `P_r` & `x_s` + Full 3-Way Auth | `500/500` (`100.0%` in 2 queries) | `0/500` (`0.0%`, `||c||_1 = 32`) |
| `ATK-1c` Rogue-Reader Relay / Fake-Server Impersonation | `500/500` & `500/500` (`100.0%`) | `0/500` (`0.0%`) |
| `ATK-2` 2-Session Linkability / 24-Session Exact `z_t` Recov. | `1000/1000` (`100%`) / `200/200` (`100%`) | `52.8%` (coin toss) / `0/200` |
| `ATK-3` `𝔽_257` GaussElim Key Recov. & Forgery vs. `QRL-RFID*` | `20/20` (`989.8 ms`) / `500/500` (`100%`) | Infeasible (M-LWE + `Δ_TV = 0`) |
| Seeded Tag NVM / Wireless Bytes / Total Handshake Bytes | `5,152 B` / `6,210 B` (`6,946 B*`) / `20,710 B` | **`96 B` (`53.7×↓`) / `3,312 B` / `9,912 B`** |
| Single-Core C11 Server Latency at `N_T = 5,000` Tags | `57.910 ms` (`O(N_T)` scan) | **`0.279 ms` (`207.3×` faster, `O(1)`)** |

### Lean 4.31.0 Mechanized Declaration Map (`28` Zero-`sorry` Theorems)

| Module Focus | Key Declarations | File |
|---|---|---|
| Zero-challenge ISIS syndrome annihilation (`α = 0`, `γ = 0`), `Reader → Server` MITM ghost-tag injection (`c_5 = x_fake`), 2-query disjoint-parity `P_r ∈ S_2048` & `x_s` (`sec_3`) oracle extraction in `ZMod 257`, and offline fake-server impersonation | `qrl_step42_zero_challenge_annihilates_tag_secret`, `qrl_step41_zero_challenge_annihilates_reader_secret`, `qrl_mitm_ghost_tag_injection_passes_step41_and_step42`, `qrl_step43_oracle_leakage_equation`, `disjoint_parity_decoding_in_zmod257`, `two_query_exact_permutation_and_xs_recovery`, `offline_fake_server_impersonates_to_honest_reader` | [`ZeroChallengeAndPermutationOracleAttack.lean`](VerifiedMLWERFID/ZeroChallengeAndPermutationOracleAttack.lean) |
| Non-wrapping `{0, 1, 2}` binary sum in `ZMod 257`, 1-session coordinate locking & Hamming-weight permutation invariance, 2-session passive `{0, 2}` unlinkability falsification, and plaintext `P_r x_s` exposure | `binary_sum_no_wrap_in_zmod257`, `c1_zero_locks_permuted_id_zero`, `c1_two_locks_permuted_id_one`, `same_tag_never_exhibits_zero_two_conflict`, `distinct_tags_admit_zero_two_witness`, `single_session_c1_sum_leaks_hamming_weight`, `server_c11_leaks_permuted_xs_passively` | [`TernarySupportUnlinkabilityCollapse.lean`](VerifiedMLWERFID/TernarySupportUnlinkabilityCollapse.lean) |
| Noiseless `𝔽_257` affine linear-algebra recovery of `M_t = A_t P_t⁻¹` and full `2048`-bit secret tag ID `x_t` without solving ISIS, full forgery for any `α ≠ 0` against patched ID-checking server `QRL-RFID*`, and `O(N_T)` unindexed scan gap | `known_permuted_id_unmasks_permuted_nonce`, `c3_prefix_forms_noiseless_affine_system`, `transcript_difference_eliminates_unknown_id_offset`, `full_rank_transcripts_uniquely_determine_server_matrix`, `recovered_matrix_extracts_exact_full_tag_id`, `key_extraction_forges_against_patched_nonzero_id_checking_server`, `per_tag_secret_matrix_without_index_requires_linear_scan` | [`NoiselessF257AffineKeyExtraction.lean`](VerifiedMLWERFID/NoiselessF257AffineKeyExtraction.lean) |
| `MLWE-RFID` deterministic zero-error `896`-byte compressed Module-LWE anonymous envelope (`1,314,563 < ⌊q/4⌋`), exact bijective fiber uniformity of Lyubashevsky rejection sampling (`Δ_TV = 0`), special-soundness short Module-SIS witness extraction, and full 3-party MAC binding | `mlwe_compressed_envelope_worst_case_error_bound`, `mlwe_envelope_bit_decoding_exact`, `rejection_sampling_fiber_bijection_zero_leakage`, `mlwe_rfid_parameters_no_modular_wrap`, `mlwe_honest_proof_verification_completeness`, `mlwe_special_soundness_short_msis_extraction`, `mlwe_full_transcript_binding_blocks_mitm_and_rogue_reader` | [`ModuleLWEAndRejectionSamplingRepair.lean`](VerifiedMLWERFID/ModuleLWEAndRejectionSamplingRepair.lean) |

---

## Open Problems Encountered During Verification & Our Solutions

1. **Achieving Both Anonymous Unlinkability and Constant-Time `O(1)` Server Scaling Without Desynchronization ([`ModuleLWEAndRejectionSamplingRepair.lean`](VerifiedMLWERFID/ModuleLWEAndRejectionSamplingRepair.lean))**:
   - **Open Problem During Verification**: Provisioning per-tag secret matrices `(A_t, P_t)` without a plaintext identifier forced an `O(N_T)` linear server scan (`per_tag_secret_matrix_without_index_requires_linear_scan`), whereas stateful rotating pseudonyms suffer permanent desynchronization DoS when wireless packets are dropped.
   - **Our Solution**: Encapsulate `(tid_t || N_T)` inside a stateless `896`-byte `(12, 4)`-bit compressed Module-LWE ciphertext under `pk_S` over `q = 8,380,417`. We proved in `mlwe_compressed_envelope_worst_case_error_bound` that worst-case LWE plus compression noise is `1,314,563 < ⌊q/4⌋ = 2,095,104` (**deterministic zero decryption failures**), enabling `O(1)` hash-table lookup (`0.279 ms` at `N_T = 5,000`) with zero mutable tag state.
2. **Eliminating Support & Affine Leakage in Lattice Identification Without Gaussian Floating-Point Sampling ([`TernarySupportUnlinkabilityCollapse.lean`](VerifiedMLWERFID/TernarySupportUnlinkabilityCollapse.lean) & [`ModuleLWEAndRejectionSamplingRepair.lean`](VerifiedMLWERFID/ModuleLWEAndRejectionSamplingRepair.lean))**:
   - **Open Problem During Verification**: Unrejected binary masking `P_t(x_t + x_1) mod 257` leaked `(0, 1, 2)` support in 2 sessions, while unrejected uniform masking `P_t(u_t + α x_t)` exposed noiseless `𝔽_257` linear equations (`c3_prefix_forms_noiseless_affine_system`).
   - **Our Solution**: Apply integer uniform masking `y ∈ [-B, B]` (`B = 131,072`) with rejection threshold `B - κ` (`κ = 32`), requiring zero floating-point arithmetic on RFID microcontrollers while guaranteeing an exact bijective fiber of size `1` for every accepted response (`rejection_sampling_fiber_bijection_zero_leakage`, `1.314` mean draws).

---

## Verification Guarantees & Build Instructions

- **Zero `sorry` / `admit` / custom `axiom` / `unsafe` / `native_decide`**: Audited by [`VerifiedMLWERFID/Audit/Axioms.lean`](VerifiedMLWERFID/Audit/Axioms.lean).
- **Build & Audit**:
  ```bash
  lake build
  lake env lean VerifiedMLWERFID/Audit/Axioms.lean
  ```
