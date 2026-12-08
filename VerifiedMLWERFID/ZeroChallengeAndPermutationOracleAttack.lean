import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Zero-Challenge Annihilation, Ghost-Tag MITM & 2-Query `P_r` Oracle (`ATK-1`)

Mechanized cryptanalysis of `QRL-RFID` (*Quantum-Resistant Authentication Scheme for
RFID Systems Using Lattice-Based Cryptography*, Kumar, Joshi, Dixit, and Kasbekar,
`arXiv:2511.20630v3`, Steps 1–8 and Figure 2 `scheme3.pdf`).

We formalize:
1. `qrl_step42_zero_challenge_annihilates_tag_secret`: Setting `α = 0, β = 0` forces
   Server Step 4.2 `c_4 = A_t P_t⁻¹ β - α • y_t = 0` for every tag key `(A_t, P_t, y_t)`.
2. `qrl_step41_zero_challenge_annihilates_reader_secret`: Setting `γ = 0, δ = 0` forces
   Server Step 4.1 `c_9 = A_r P_r⁻¹ δ - γ • y_r = 0` for every reader key `(A_r, P_r, y_r)`.
3. `qrl_mitm_ghost_tag_injection_passes_step41_and_step42`: Because `c_7 = H_1(c_1, x_r)`
   binds only `c_1` and Step 4.2 omits checking `c_5 = x_t`, an active `Reader → Server`
   MITM injects any forged tag ID `x_fake` with zero tag secrets.
4. `qrl_step43_oracle_leakage_equation`: Under `γ = 0, δ = 0, c_6 = 0` and chosen `c_10*`,
   Step 4.3 returns `c_11(j) = x_s(π_r(j)) - c_10*(π_r(j))` over `ZMod 257`.
5. `disjoint_parity_decoding_in_zmod257`: Disjoint parity separation in `ZMod 257`
   uniquely decodes both `v ∈ Fin 128` and the server bit `b ∈ Fin 2` from `2v - b`.
6. `two_query_exact_permutation_and_xs_recovery`: Two zero-secret queries recover the
   entire `2048`-element permutation `π_r` and server secret `x_s` (`sec_3`), passing Step 6.1.
7. `offline_fake_server_impersonates_to_honest_reader`: Using `π_r⁻¹`, an offline fake
   server computes `c_15 = H_1(P_r⁻¹(δ - γ c_6)) = H_1(u_r - γ x_2)` and passes Step 7.
-/

namespace VerifiedMLWERFID.ZeroChallengeAndPermutationOracleAttack

open scoped BigOperators

/-- Matrix-vector product `(M v)_r = ∑ c, M r c * v c` over `ZMod q`. -/
def matVec {n m q : Nat} (M : Fin n → Fin m → ZMod q) (v : Fin m → ZMod q) :
    Fin n → ZMod q :=
  fun r => ∑ c : Fin m, M r c * v c

/-- Permutation action `(P_π v)_j = v (π j)`. -/
def permApply {m q : Nat} (π : Equiv.Perm (Fin m)) (v : Fin m → ZMod q) :
    Fin m → ZMod q :=
  fun j => v (π j)

/-- Inverse permutation action `(P_π⁻¹ v)_i = v (π.symm i)`. -/
def permInvApply {m q : Nat} (π : Equiv.Perm (Fin m)) (v : Fin m → ZMod q) :
    Fin m → ZMod q :=
  fun i => v (π.symm i)

/-- Server Step 4.2 intermediate `c_4 = A_t P_t⁻¹ β - α • y_t` (`arXiv:2511.20630v3`, Eq. line 530). -/
def serverC4 {n m q : Nat} (APinv_t : Fin n → Fin m → ZMod q)
    (y_t : Fin n → ZMod q) (β : Fin m → ZMod q) (α : ZMod q) : Fin n → ZMod q :=
  fun r => matVec APinv_t β r - α * y_t r

/-- Server Step 4.1 intermediate `c_9 = A_r P_r⁻¹ δ - γ • y_r` (`arXiv:2511.20630v3`, Eq. line 520). -/
def serverC9 {n m q : Nat} (APinv_r : Fin n → Fin m → ZMod q)
    (y_r : Fin n → ZMod q) (δ : Fin m → ZMod q) (γ : ZMod q) : Fin n → ZMod q :=
  fun r => matVec APinv_r δ r - γ * y_r r

/-- Concatenation `(v ‖ H_2(v))` indexed over `Fin (n + mn)`. -/
def concatH2 {n mn q : Nat} (H2 : (Fin n → ZMod q) → (Fin mn → ZMod q))
    (v : Fin n → ZMod q) : Fin (n + mn) → ZMod q :=
  Fin.append v (H2 v)

/-- Server Step 4.2 extracted tag ID `c_5 = c_3 - (c_4 ‖ H_2(c_4))` (line 530). -/
def serverC5 {n mn q : Nat} (H2 : (Fin n → ZMod q) → (Fin mn → ZMod q))
    (c3 : Fin (n + mn) → ZMod q) (c4 : Fin n → ZMod q) : Fin (n + mn) → ZMod q :=
  c3 - concatH2 H2 c4

/-- Server Step 4.1 extracted reader ID `c_10 = c_8 - (c_9 ‖ H_2(c_9))` (line 520). -/
def serverC10 {n mn q : Nat} (H2 : (Fin n → ZMod q) → (Fin mn → ZMod q))
    (c8 : Fin (n + mn) → ZMod q) (c9 : Fin n → ZMod q) : Fin (n + mn) → ZMod q :=
  c8 - concatH2 H2 c9

/-- Server Step 4.3 challenge `c_11 = P_r (x_s + P_r⁻¹ c_6 - c_10)` (line 540). -/
def serverC11 {m q : Nat} (π_r : Equiv.Perm (Fin m))
    (x_s c6 c10 : Fin m → ZMod q) : Fin m → ZMod q :=
  permApply π_r (fun i => x_s i + permInvApply π_r c6 i - c10 i)

/-- Theorem 1 (`ATK-1`): Setting `α = 0` and `β = 0` annihilates `y_t` and `A_t P_t⁻¹` in Step 4.2,
    forcing `c_4 = 0` for every tag record in the server database. -/
theorem qrl_step42_zero_challenge_annihilates_tag_secret
    {n m q : Nat} (APinv_t : Fin n → Fin m → ZMod q) (y_t : Fin n → ZMod q) :
    serverC4 APinv_t y_t (0 : Fin m → ZMod q) (0 : ZMod q) = 0 := by
  ext r
  simp [serverC4, matVec]

/-- Theorem 2 (`ATK-1`): Setting `γ = 0` and `δ = 0` annihilates `y_r` and `A_r P_r⁻¹` in Step 4.1,
    forcing `c_9 = 0` for every reader record in the server database. -/
theorem qrl_step41_zero_challenge_annihilates_reader_secret
    {n m q : Nat} (APinv_r : Fin n → Fin m → ZMod q) (y_r : Fin n → ZMod q) :
    serverC9 APinv_r y_r (0 : Fin m → ZMod q) (0 : ZMod q) = 0 := by
  ext r
  simp [serverC9, matVec]

/-- Theorem 3 (`ATK-1a`): Active `Reader → Server` MITM ghost-tag injection.
    Keeping the honest reader's `(c_1, γ, δ, c_7, c_8)` intact while replacing
    `(α, β, c_2, c_3) ← (0, 0, H_1(c_1, 0), (0 ‖ H_2(0)) + x_fake)` passes both
    Step 4.1 (`c_7 = H_1(c_1, c_10)`) and Step 4.2 (`c_2 = H_1(c_1, c_4)`) and forces
    the server to extract any forged ghost tag ID `c_5 = x_fake` with zero tag secrets. -/
theorem qrl_mitm_ghost_tag_injection_passes_step41_and_step42
    {n mn q Hash : Nat}
    (APinv_t APinv_r : Fin n → Fin (n + mn) → ZMod q)
    (y_t y_r : Fin n → ZMod q)
    (H1_tag : (Fin (n + mn) → ZMod q) → (Fin n → ZMod q) → Fin Hash)
    (H1_rdr : (Fin (n + mn) → ZMod q) → (Fin (n + mn) → ZMod q) → Fin Hash)
    (H2 : (Fin n → ZMod q) → (Fin mn → ZMod q))
    (c1 x_r x_fake δ : Fin (n + mn) → ZMod q) (γ : ZMod q)
    (c8 : Fin (n + mn) → ZMod q)
    (hReaderC10 : serverC10 H2 c8 (serverC9 APinv_r y_r δ γ) = x_r) :
    let c7 := H1_rdr c1 x_r
    let α' : ZMod q := 0
    let β' : Fin (n + mn) → ZMod q := 0
    let c2' := H1_tag c1 0
    let c3' := concatH2 H2 0 + x_fake
    let c9 := serverC9 APinv_r y_r δ γ
    let c10 := serverC10 H2 c8 c9
    let c4 := serverC4 APinv_t y_t β' α'
    let c5 := serverC5 H2 c3' c4
    c7 = H1_rdr c1 c10 ∧ c2' = H1_tag c1 c4 ∧ c5 = x_fake := by
  dsimp only
  have hc4 : serverC4 APinv_t y_t (0 : Fin (n + mn) → ZMod q) 0 = 0 :=
    qrl_step42_zero_challenge_annihilates_tag_secret APinv_t y_t
  refine ⟨?_, ?_, ?_⟩
  · rw [hReaderC10]
  · rw [hc4]
  · rw [hc4]
    simp [serverC5]

/-- Theorem 4 (`ATK-1b` oracle equation): Querying the server with `γ = 0, δ = 0, c_6 = 0`,
    `c_8 = (0 ‖ H_2(0)) + c_10*`, and `c_7 = H_1(c_1, c_10*)` passes Step 4.1 with `c_10 = c_10*`
    and causes Step 4.3 to leak `c_11 j = x_s (π_r j) - c_10* (π_r j)`. -/
theorem qrl_step43_oracle_leakage_equation
    {n mn q Hash : Nat}
    (APinv_r : Fin n → Fin (n + mn) → ZMod q) (y_r : Fin n → ZMod q)
    (π_r : Equiv.Perm (Fin (n + mn)))
    (H1_rdr : (Fin (n + mn) → ZMod q) → (Fin (n + mn) → ZMod q) → Fin Hash)
    (H2 : (Fin n → ZMod q) → (Fin mn → ZMod q))
    (c1 x_s c10_star : Fin (n + mn) → ZMod q) :
    let c9 := serverC9 APinv_r y_r 0 0
    let c8 := concatH2 H2 0 + c10_star
    let c10 := serverC10 H2 c8 c9
    let c7 := H1_rdr c1 c10_star
    c7 = H1_rdr c1 c10 ∧
      ∀ j : Fin (n + mn), serverC11 π_r x_s 0 c10 j = x_s (π_r j) - c10_star (π_r j) := by
  dsimp only
  have hc9 : serverC9 APinv_r y_r (0 : Fin (n + mn) → ZMod q) 0 = 0 :=
    qrl_step41_zero_challenge_annihilates_reader_secret APinv_r y_r
  have hc10 : serverC10 H2 (concatH2 H2 0 + c10_star) (serverC9 APinv_r y_r 0 0) = c10_star := by
    rw [hc9]
    simp [serverC10]
  refine ⟨by rw [hc10], ?_⟩
  intro j
  rw [hc10]
  simp [serverC11, permApply, permInvApply]

/-- Negated Step 4.3 coordinate `u = -c_11(j) = 2 * v - b` in `ZMod 257`. -/
def encodeParity257 (v : Fin 128) (b : Fin 2) : ZMod 257 :=
  (2 * v.1 : ZMod 257) - (b.1 : ZMod 257)

/-- Parity-based decoder for `b ∈ Fin 2` from `u ∈ ZMod 257`. -/
def decodeBit257 (u : ZMod 257) : Fin 2 :=
  if u.val = 256 || u.val % 2 = 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Parity-based decoder for `v ∈ Fin 128` from `u ∈ ZMod 257`. -/
def decodeVal257 (u : ZMod 257) : Fin 128 :=
  let n := u.val
  if n = 256 then ⟨0, by decide⟩
  else if h : n % 2 = 0 then ⟨(n / 2) % 128, Nat.mod_lt _ (by decide)⟩
  else ⟨((n + 1) / 2) % 128, Nat.mod_lt _ (by decide)⟩

/-- Theorem 5 (`ATK-1b` disjoint parity separation in `ZMod 257`):
    Every `(v, b) ∈ Fin 128 × Fin 2` is uniquely recovered from `encodeParity257 v b`. -/
theorem disjoint_parity_decoding_in_zmod257 :
    ∀ (v : Fin 128) (b : Fin 2),
      decodeVal257 (encodeParity257 v b) = v ∧ decodeBit257 (encodeParity257 v b) = b := by
  decide

/-- Theorem 6 (`ATK-1b` 2-query full `π_r` and `x_s` extraction):
    Because `2048 = 128 * 16`, two zero-secret queries using `v1(i) = i % 128` and
    `v2(i) = i / 128` recover `(π_r j).val` for every `j ∈ Fin 2048` and recover the
    exact server challenge `x_s` (`sec_3`) via `x_s i = b2 (π_r.symm i)`. -/
theorem two_query_exact_permutation_and_xs_recovery
    (π_r : Equiv.Perm (Fin 2048)) (xs1 xs2 : Fin 2048 → Fin 2) :
    let u1 : Fin 2048 → ZMod 257 := fun j =>
      encodeParity257 ⟨(π_r j).1 % 128, Nat.mod_lt _ (by decide)⟩ (xs1 (π_r j))
    let u2 : Fin 2048 → ZMod 257 := fun j =>
      encodeParity257 ⟨(π_r j).1 / 128, by have := (π_r j).2; omega⟩ (xs2 (π_r j))
    (∀ j : Fin 2048,
      128 * (decodeVal257 (u2 j)).1 + (decodeVal257 (u1 j)).1 = (π_r j).1) ∧
    (∀ i : Fin 2048, decodeBit257 (u2 (π_r.symm i)) = xs2 i) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro j
    have h1 := (disjoint_parity_decoding_in_zmod257
      ⟨(π_r j).1 % 128, Nat.mod_lt _ (by decide)⟩ (xs1 (π_r j))).1
    have h2 := (disjoint_parity_decoding_in_zmod257
      ⟨(π_r j).1 / 128, by have := (π_r j).2; omega⟩ (xs2 (π_r j))).1
    rw [h1, h2]
    dsimp
    omega
  · intro i
    have h2 := (disjoint_parity_decoding_in_zmod257
      ⟨(π_r (π_r.symm i)).1 / 128, by have := (π_r (π_r.symm i)).2; omega⟩
      (xs2 (π_r (π_r.symm i)))).2
    simpa using h2

/-- Theorem 7 (`ATK-1c` offline fake-server impersonation to honest reader):
    Once `π_r.symm` is known, computing `permInvApply π_r (δ - γ • c_6)` on any honest
    reader transcript `(γ, δ, c_6)` yields `u_r - γ • x_2` without knowing `(u_r, x_2, x_r)`,
    passing Step 7 (`H_1(u_r - γ x_2) = c_15`) with probability `1`. -/
theorem offline_fake_server_impersonates_to_honest_reader
    {m q : Nat} (π_r : Equiv.Perm (Fin m))
    (u_r x_r x_2 : Fin m → ZMod q) (γ : ZMod q) :
    let δ := permApply π_r (fun i => u_r i + γ * x_r i)
    let c6 := permApply π_r (fun i => x_r i + x_2 i)
    permInvApply π_r (fun j => δ j - γ * c6 j) = (fun i => u_r i - γ * x_2 i) := by
  ext i
  dsimp [permApply, permInvApply]
  simp only [Equiv.apply_symm_apply]
  ring

end VerifiedMLWERFID.ZeroChallengeAndPermutationOracleAttack
