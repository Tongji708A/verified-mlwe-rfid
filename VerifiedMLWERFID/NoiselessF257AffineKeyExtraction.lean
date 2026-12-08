import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Noiseless `𝔽_257` Affine Key Extraction & ISIS Bypass (`ATK-3` & `ATK-4`)

Mechanized proof that even if `QRL-RFID` (`arXiv:2511.20630v3`) is patched to reject
zero challenges (`α ≠ 0`, `γ ≠ 0`) and explicitly verify extracted IDs (`c_5 = x_t`,
`c_10 = x_r`), its lack of LWE/ISIS error noise collapses long-term secret recovery
to polynomial-time linear algebra over `𝔽_257`:

1. `known_permuted_id_unmasks_permuted_nonce`: Knowing `z_t = P_t x_t` unmasks
   `w_t = P_t u_t = β - α • z_t` in every session with zero noise.
2. `c3_prefix_forms_noiseless_affine_system`: The first `n` coordinates of `c_3`
   satisfy `c_3[1..n] = (A_t P_t⁻¹) w_t + x_t[1..n]`.
3. `transcript_difference_eliminates_unknown_id_offset`: Subtracting a reference
   session cancels `x_t[1..n]`, yielding `Δc_3[1..n] = M_t Δw_t`.
4. `full_rank_transcripts_uniquely_determine_server_matrix`: Right-spanning session
   differences uniquely determine `M_t = A_t P_t⁻¹` without lattice reduction.
5. `recovered_matrix_extracts_exact_full_tag_id`: One session `(w_t, c_3)` plus `M_t`
   recovers the exact `m`-bit secret `x_t` and syndrome `y_t = M_t z_t`.
6. `key_extraction_forges_against_patched_nonzero_id_checking_server`: Using `(z_t, M_t, x_t)`
   alone (without `P_t`), an adversary forges valid transcripts for any `α ≠ 0` that pass
   both `c_5 = x_t` and `c_2 = H_1(c_1, c_4)`.
7. `per_tag_secret_matrix_without_index_requires_linear_scan`: Unindexed per-tag matrices
   require `N` record checks in the worst case versus `1` indexed decapsulation lookup.
-/

namespace VerifiedMLWERFID.NoiselessF257AffineKeyExtraction

open scoped BigOperators

/-- Matrix-vector product `(M v)_r = ∑ c, M r c * v c` over `ZMod q`. -/
def matVec {n m q : Nat} (M : Fin n → Fin m → ZMod q) (v : Fin m → ZMod q) :
    Fin n → ZMod q :=
  fun r => ∑ c : Fin m, M r c * v c

/-- Server verification matrix `M_t = A_t P_t⁻¹` satisfying `(M_t)_{r, j} = (A_t)_{r, π_t j}`. -/
def serverMatrix {n m q : Nat} (A_t : Fin n → Fin m → ZMod q)
    (π_t : Equiv.Perm (Fin m)) : Fin n → Fin m → ZMod q :=
  fun r j => A_t r (π_t j)

/-- Theorem 1 (`ATK-3` Step 1): Once `z_t = P_t x_t` is known from passive `c_1` support
    leakage, every session packet `(α, β)` with `β = P_t(u_t + α • x_t)` reveals the
    exact permuted nonce `w_t = P_t u_t = β - α • z_t` with zero error noise. -/
theorem known_permuted_id_unmasks_permuted_nonce
    {m q : Nat} (π_t : Equiv.Perm (Fin m))
    (u_t x_t : Fin m → ZMod q) (α : ZMod q) :
    let z_t : Fin m → ZMod q := fun j => x_t (π_t j)
    let β : Fin m → ZMod q := fun j => u_t (π_t j) + α * x_t (π_t j)
    (fun j => β j - α * z_t j) = (fun j => u_t (π_t j)) := by
  ext j
  dsimp only
  ring

/-- Theorem 2 (`ATK-3` Step 2): Because `(A_t P_t⁻¹)(P_t u_t) = A_t u_t`, the first `n`
    coordinates of `c_3 = (A_t u_t ‖ H_2(A_t u_t)) + x_t` form an exact noiseless affine
    linear system `c_3_prefix = M_t w_t + x_t_prefix` over `ZMod q`. -/
theorem c3_prefix_forms_noiseless_affine_system
    {n mn q : Nat} (A_t : Fin n → Fin (n + mn) → ZMod q)
    (π_t : Equiv.Perm (Fin (n + mn)))
    (u_t x_t : Fin (n + mn) → ZMod q) :
    let w_t : Fin (n + mn) → ZMod q := fun j => u_t (π_t j)
    let M_t := serverMatrix A_t π_t
    let Au := matVec A_t u_t
    let c3_prefix : Fin n → ZMod q := fun r => Au r + x_t (Fin.castAdd mn r)
    c3_prefix = (fun r => matVec M_t w_t r + x_t (Fin.castAdd mn r)) := by
  ext r
  dsimp only [matVec, serverMatrix]
  congr 1
  exact (Equiv.sum_comp π_t (fun i => A_t r i * u_t i)).symm

/-- Theorem 3 (`ATK-3` Step 3): Subtracting a reference transcript `(w_0, c3_0)` from
    `(w_k, c3_k)` eliminates the unknown secret ID prefix `x_t[1..n]`, yielding the
    homogeneous linear system `c3_k - c3_0 = M_t (w_k - w_0)`. -/
theorem transcript_difference_eliminates_unknown_id_offset
    {n m q : Nat} (M_t : Fin n → Fin m → ZMod q)
    (x_pref : Fin n → ZMod q) (w_0 w_k : Fin m → ZMod q) :
    let y_0 : Fin n → ZMod q := fun r => matVec M_t w_0 r + x_pref r
    let y_k : Fin n → ZMod q := fun r => matVec M_t w_k r + x_pref r
    (fun r => y_k r - y_0 r) = matVec M_t (fun j => w_k j - w_0 j) := by
  ext r
  dsimp only [matVec]
  have hsub : (∑ c : Fin m, M_t r c * w_k c) - (∑ c : Fin m, M_t r c * w_0 c) =
      ∑ c : Fin m, M_t r c * (w_k c - w_0 c) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro c _
    ring
  rw [← hsub]
  ring

/-- Theorem 4 (`ATK-3` Step 4): Whenever `m` transcript difference vectors possess a right
    inverse matrix `W_inv` (full column rank over `𝔽_257`), `M_t = A_t P_t⁻¹` is uniquely
    determined by passive observations without solving any ISIS lattice instance. -/
theorem full_rank_transcripts_uniquely_determine_server_matrix
    {n m q : Nat} (M_1 M_2 : Fin n → Fin m → ZMod q)
    (dW : Fin m → Fin m → ZMod q) (W_inv : Fin m → Fin m → ZMod q)
    (hRightInv : ∀ (c j : Fin m),
      (∑ k : Fin m, dW k c * W_inv k j) = if c = j then 1 else 0)
    (hObsEq : ∀ (k : Fin m), matVec M_1 (dW k) = matVec M_2 (dW k)) :
    M_1 = M_2 := by
  ext r j
  have hsum : ∑ k : Fin m, matVec M_1 (dW k) r * W_inv k j =
              ∑ k : Fin m, matVec M_2 (dW k) r * W_inv k j := by
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [hObsEq k]
  have eval_side : ∀ (M : Fin n → Fin m → ZMod q),
      (∑ k : Fin m, matVec M (dW k) r * W_inv k j) = M r j := by
    intro M
    dsimp [matVec]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ c : Fin m,
        (∑ x : Fin m, M r c * dW x c * W_inv x j) =
          M r c * (∑ x : Fin m, dW x c * W_inv x j) := by
      intro c
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x _
      ring
    simp_rw [hinner, hRightInv]
    simp
  rw [← eval_side M_1, ← eval_side M_2, hsum]

/-- Theorem 5 (`ATK-3` Step 5): Given `M_t = A_t P_t⁻¹` and a single transcript `(w_t, c_3)`,
    evaluating `v_t = M_t w_t` and subtracting `(v_t ‖ H_2(v_t))` recovers the exact full
    `m`-coordinate secret Tag ID `x_t` and public syndrome `y_t = M_t z_t`. -/
theorem recovered_matrix_extracts_exact_full_tag_id
    {n mn q : Nat} (A_t : Fin n → Fin (n + mn) → ZMod q)
    (π_t : Equiv.Perm (Fin (n + mn)))
    (H2 : (Fin n → ZMod q) → (Fin mn → ZMod q))
    (u_t x_t : Fin (n + mn) → ZMod q) :
    let M_t := serverMatrix A_t π_t
    let w_t : Fin (n + mn) → ZMod q := fun j => u_t (π_t j)
    let z_t : Fin (n + mn) → ZMod q := fun j => x_t (π_t j)
    let Au := matVec A_t u_t
    let c3 := Fin.append Au (H2 Au) + x_t
    let v_t := matVec M_t w_t
    c3 - Fin.append v_t (H2 v_t) = x_t ∧ matVec M_t z_t = matVec A_t x_t := by
  dsimp only
  have hv : matVec (serverMatrix A_t π_t) (fun j => u_t (π_t j)) = matVec A_t u_t := by
    ext r
    dsimp [matVec, serverMatrix]
    exact Equiv.sum_comp π_t (fun i => A_t r i * u_t i)
  have hy : matVec (serverMatrix A_t π_t) (fun j => x_t (π_t j)) = matVec A_t x_t := by
    ext r
    dsimp [matVec, serverMatrix]
    exact Equiv.sum_comp π_t (fun i => A_t r i * x_t i)
  refine ⟨?_, hy⟩
  rw [hv]
  simp

/-- Theorem 6 (`ATK-3` full forgery against patched `QRL-RFID*` server):
    Using only `(z_t, M_t, x_t)`—without recovering `π_t`—for ANY non-zero challenge `α ≠ 0`
    and ANY random `w_t`, the forged tuple `(β = w_t + α z_t, c_1 = z_t, c_2 = H_1(c_1, M_t w_t),
    c_3 = (M_t w_t ‖ H_2(M_t w_t)) + x_t)` passes `α ≠ 0`, `c_5 = x_t`, and `c_2 = H_1(c_1, c_4)`. -/
theorem key_extraction_forges_against_patched_nonzero_id_checking_server
    {n mn q Hash : Nat}
    (A_t : Fin n → Fin (n + mn) → ZMod q) (π_t : Equiv.Perm (Fin (n + mn)))
    (H1 : (Fin (n + mn) → ZMod q) → (Fin n → ZMod q) → Fin Hash)
    (H2 : (Fin n → ZMod q) → (Fin mn → ZMod q))
    (x_t w_t : Fin (n + mn) → ZMod q) (α : ZMod q) (hα : α ≠ 0) :
    let M_t := serverMatrix A_t π_t
    let z_t : Fin (n + mn) → ZMod q := fun j => x_t (π_t j)
    let y_t := matVec A_t x_t
    let β : Fin (n + mn) → ZMod q := fun j => w_t j + α * z_t j
    let c1 := z_t
    let v_t := matVec M_t w_t
    let c2 := H1 c1 v_t
    let c3 := Fin.append v_t (H2 v_t) + x_t
    let c4 : Fin n → ZMod q := fun r => matVec M_t β r - α * y_t r
    let c5 := c3 - Fin.append c4 (H2 c4)
    α ≠ 0 ∧ c5 = x_t ∧ c2 = H1 c1 c4 := by
  dsimp only
  have hy : matVec (serverMatrix A_t π_t) (fun j => x_t (π_t j)) = matVec A_t x_t := by
    ext r
    dsimp [matVec, serverMatrix]
    exact Equiv.sum_comp π_t (fun i => A_t r i * x_t i)
  have hc4 : (fun r => matVec (serverMatrix A_t π_t)
      (fun j => w_t j + α * x_t (π_t j)) r - α * matVec A_t x_t r) =
      matVec (serverMatrix A_t π_t) w_t := by
    ext r
    rw [← hy]
    dsimp [matVec]
    have hlin : (∑ c : Fin (n + mn), serverMatrix A_t π_t r c * (w_t c + α * x_t (π_t c))) =
        (∑ c : Fin (n + mn), serverMatrix A_t π_t r c * w_t c) +
        α * (∑ c : Fin (n + mn), serverMatrix A_t π_t r c * x_t (π_t c)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro c _
      ring
    rw [hlin]
    ring
  refine ⟨hα, ?_, ?_⟩
  · rw [hc4]; simp
  · rw [hc4]

/-- Unindexed linear scan cost vs. O(1) indexed KEM decapsulation lookup (`ATK-4`). -/
def unindexedWorstCaseChecks (numTags : Nat) : Nat := numTags
def indexedKemLookupChecks : Nat := 1

/-- Theorem 7 (`ATK-4` scalability gap): For any multi-tag deployment `N ≥ 2`, unindexed
    per-tag matrix trial scanning incurs strictly more checks (`N > 1`) and scales linearly. -/
theorem per_tag_secret_matrix_without_index_requires_linear_scan
    (numTags : Nat) (hMulti : 2 ≤ numTags) :
    indexedKemLookupChecks < unindexedWorstCaseChecks numTags ∧
    unindexedWorstCaseChecks (2 * numTags) = 2 * unindexedWorstCaseChecks numTags := by
  dsimp [unindexedWorstCaseChecks, indexedKemLookupChecks]
  omega

end VerifiedMLWERFID.NoiselessF257AffineKeyExtraction
