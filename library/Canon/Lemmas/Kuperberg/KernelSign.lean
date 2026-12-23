/-
The sign of two bases that agree on the matched kernels of a matrix.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.LinearCombination

/-!
# The sign of a matrix with matched kernels

A nonsingular real matrix has a sign, that of its determinant. A singular matrix `A` has one as soon
as its left kernel and its right kernel are identified with each other: take a basis of row vectors
and a basis of column vectors which agree on the kernels; the sign is that of the determinant of the
rest of `A` in these bases, times the signs of the two bases. It does not depend on the bases.

## Main definitions

* `Kuperberg.MatchesKernels A N`: the pairs in `N` identify the two kernels of `A`.
* `Kuperberg.HasKernelSign A N η`: the sign of `A` is that of `η`.

## Main results

* `Kuperberg.MatchesKernels.hasKernelSign_mul_iff`: there is exactly one sign.
* `Kuperberg.hasKernelSign_changeBases_iff`: the sign after a change of bases.
-/

namespace Kuperberg

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The pairs in `N` match the left kernel of the matrix `A` with its right kernel: they are the
graph of an isomorphism of the one with the other. -/
structure MatchesKernels (A : Matrix ι ι ℝ) (N : Submodule ℝ ((ι → ℝ) × (ι → ℝ))) : Prop where
  /-- The first vector of a pair is in the left kernel. -/
  vecMul_fst : ∀ p ∈ N, p.1 ᵥ* A = 0
  /-- The second vector of a pair is in the right kernel. -/
  mulVec_snd : ∀ p ∈ N, A *ᵥ p.2 = 0
  /-- The two vectors of a pair vanish together. -/
  fst_eq_zero_iff : ∀ p ∈ N, p.1 = 0 ↔ p.2 = 0
  /-- Every vector of the left kernel is in a pair. -/
  exists_mem : ∀ u, u ᵥ* A = 0 → ∃ v, (u, v) ∈ N

/-- The sign of the matrix `A`, whose kernels are matched by `N`, is that of the number `η`: for the
rows of two matrices `U` and `V`, which are bases and have together the orientation of `η`, and for
a set `K` of indices, the `i`-th rows are a pair in `N` for `i` in `K`, and the rest of `A` in these
bases has a positive determinant. -/
def HasKernelSign (A : Matrix ι ι ℝ) (N : Set ((ι → ℝ) × (ι → ℝ))) (η : ℝ) : Prop :=
  ∃ (K : Finset ι) (U V : Matrix ι ι ℝ), 0 < η * (U.det * V.det) ∧ (∀ i ∈ K, (U i, V i) ∈ N) ∧
    0 < ((U * A * V.transpose).toSquareBlockProp (· ∉ K)).det

variable {A : Matrix ι ι ℝ} {N : Submodule ℝ ((ι → ℝ) × (ι → ℝ))} {K K' : Finset ι}
  {U V U' V' : Matrix ι ι ℝ} {η η' : ℝ}

/-- A sum of terms that vanish on `K` is the sum over the other indices. -/
theorem sum_subtype_notMem {f : ι → ℝ} (hf : ∀ i ∈ K, f i = 0) :
    ∑ i : {i // i ∉ K}, f i = ∑ i, f i := by
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∉ K)) (by simp) f]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hf i (by simpa using hi)

/-- A vector that annihilates a matrix with a nonsingular block and without entries in the rows
off the block vanishes on the block. -/
theorem eq_zero_of_vecMul_block {M : Matrix ι ι ℝ} (hM : ∀ i ∈ K, ∀ j, M i j = 0)
    (hd : (M.toSquareBlockProp (· ∉ K)).det ≠ 0) {w : ι → ℝ} (hw : w ᵥ* M = 0) {j : ι}
    (hj : j ∉ K) : w j = 0 := by
  refine congrFun (Matrix.eq_zero_of_vecMul_eq_zero hd (v := fun i : {i // i ∉ K} => w i)
    (funext fun k => ?_)) ⟨j, hj⟩
  exact (sum_subtype_notMem (f := fun i => w i * M i k) fun i hi => by simp [hM i hi]).trans
    (congrFun hw k)

/-- Changes of bases act on a block, if the rest of the matrix is zero. -/
theorem toSquareBlockProp_mul_mul {M P Q : Matrix ι ι ℝ} (hM : ∀ i ∈ K, ∀ j, M i j = 0)
    (hM' : ∀ j ∈ K, ∀ i, M i j = 0) : (P * M * Q.transpose).toSquareBlockProp (· ∉ K) =
      P.toSquareBlockProp (· ∉ K) * M.toSquareBlockProp (· ∉ K) *
        (Q.toSquareBlockProp (· ∉ K)).transpose := by
  ext i j
  show ∑ l, (∑ k, P i k * M k l) * Q j l = ∑ l : {l // l ∉ K},
    (∑ k : {k // k ∉ K}, P i k * M k l) * Q j l
  rw [sum_subtype_notMem (f := fun l => (∑ k : {k // k ∉ K}, P i k * M k l) * Q j l)
    fun l hl => by simp [hM' l hl]]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sum_subtype_notMem (f := fun k => P i k * M k l) fun k hk => by simp [hM k hk]]

namespace MatchesKernels

variable (h : MatchesKernels A N)
include h

omit [DecidableEq ι] in
/-- In matched bases the matrix has no entries in the rows and columns of the kernels. -/
theorem apply_eq_zero (hK : ∀ i ∈ K, (U i, V i) ∈ N) {i j : ι} (hij : i ∈ K ∨ j ∈ K) :
    (U * A * V.transpose) i j = 0 := by
  rcases hij with hi | hj
  · have h1 : (U * A) i = 0 := h.vecMul_fst _ (hK i hi)
    rw [Matrix.mul_apply, h1]
    simp
  · have h1 : A *ᵥ V j = 0 := h.mulVec_snd _ (hK j hj)
    rw [Matrix.mul_assoc]
    exact (congrArg (U i ⬝ᵥ ·) h1).trans (dotProduct_zero _)

/-- Two pairs of bases that are matched on the same indices give the same sign. -/
theorem exists_eq_sq_mul (hU : U.det ≠ 0) (hV : V.det ≠ 0) (hK : ∀ i ∈ K, (U i, V i) ∈ N)
    (hK' : ∀ i ∈ K, (U' i, V' i) ∈ N)
    (hd : ((U * A * V.transpose).toSquareBlockProp (· ∉ K)).det ≠ 0) :
    ∃ c : ℝ, U'.det * V'.det * ((U' * A * V'.transpose).toSquareBlockProp (· ∉ K)).det =
      c ^ 2 * (U.det * V.det * ((U * A * V.transpose).toSquareBlockProp (· ∉ K)).det) := by
  set M := U * A * V.transpose with hMdef
  have hM : ∀ i ∈ K, ∀ j, M i j = 0 := fun i hi j => h.apply_eq_zero hK (.inl hi)
  have hM' : ∀ j ∈ K, ∀ i, M i j = 0 := fun j hj i => h.apply_eq_zero hK (.inr hj)
  obtain ⟨P, rfl⟩ : ∃ P, P * U = U' := ⟨U' * U⁻¹, by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hU), Matrix.mul_one]⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, Q * V = V' := ⟨V' * V⁻¹, by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hV), Matrix.mul_one]⟩
  have hP : ∀ i ∈ K, ∀ j ∉ K, P i j = 0 := fun i hi j hj => by
    refine eq_zero_of_vecMul_block hM hd (w := P i) ?_ hj
    have h1 : P i ᵥ* U ᵥ* A = 0 := h.vecMul_fst _ (hK' i hi)
    rw [hMdef, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, h1, Matrix.zero_vecMul]
  have hPQ : ∀ i ∈ K, P i = Q i := fun i hi => by
    have h1 : ∑ j ∈ K, P i j • (U j, V j) = (P i ᵥ* U, P i ᵥ* V) := by
      rw [Finset.sum_subset (Finset.subset_univ K) fun j _ hj => by rw [hP i hi j hj, zero_smul]]
      refine Prod.ext ?_ ?_ <;> ext k <;>
        simp [Matrix.vecMul, dotProduct, Prod.fst_sum, Prod.snd_sum]
    have h2 := N.sub_mem (hK' i hi) (N.sum_mem fun j hj => N.smul_mem (P i j) (hK j hj))
    rw [h1] at h2
    have h3 : Q i ᵥ* V - P i ᵥ* V = 0 := (h.fst_eq_zero_iff _ h2).1 (sub_self (P i ᵥ* U))
    rw [← Matrix.sub_vecMul] at h3
    exact (sub_eq_zero.1 (Matrix.eq_zero_of_vecMul_eq_zero hV h3)).symm
  obtain ⟨x, hdP, hdQ⟩ : ∃ x, P.det = x * (P.toSquareBlockProp (· ∉ K)).det ∧
      Q.det = x * (Q.toSquareBlockProp (· ∉ K)).det := by
    refine ⟨_, Matrix.twoBlockTriangular_det' P (· ∈ K) hP, ?_⟩
    rw [Matrix.twoBlockTriangular_det' Q (· ∈ K) fun i hi j hj => by rw [← hPQ i hi, hP i hi j hj]]
    congr 2
    ext i j
    exact (congrFun (hPQ i i.2) j).symm
  have hb : P * U * A * (Q * V).transpose = P * M * Q.transpose := by
    simp only [hMdef, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hb, toSquareBlockProp_mul_mul hM hM', Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, hdP, hdQ]
  exact ⟨x * (P.toSquareBlockProp (· ∉ K)).det * (Q.toSquareBlockProp (· ∉ K)).det, by ring⟩

/-- A matched family has at most as many members as another one that leaves a nonsingular block. -/
theorem card_le (hU : U.det ≠ 0) (hK : ∀ i ∈ K, (U i, V i) ∈ N)
    (hd : ((U * A * V.transpose).toSquareBlockProp (· ∉ K)).det ≠ 0) (hU' : U'.det ≠ 0)
    (hK' : ∀ i ∈ K', (U' i, V' i) ∈ N) : K'.card ≤ K.card := by
  obtain ⟨P, rfl⟩ : ∃ P, P * U = U' := ⟨U' * U⁻¹, by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hU), Matrix.mul_one]⟩
  have hP : ∀ i ∈ K', ∀ j ∉ K, P i j = 0 := fun i hi j hj => by
    refine eq_zero_of_vecMul_block (fun i hi j => h.apply_eq_zero hK (.inl hi)) hd (w := P i) ?_ hj
    have h1 : P i ᵥ* U ᵥ* A = 0 := h.vecMul_fst _ (hK' i hi)
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, h1, Matrix.zero_vecMul]
  have hP0 : P.det ≠ 0 := fun h0 => hU' (by rw [Matrix.det_mul, h0, zero_mul])
  have hli : LinearIndependent ℝ fun (i : K') (j : K) => P i j := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    have h1 : (fun i => if hi : i ∈ K' then c ⟨i, hi⟩ else 0) ᵥ* P = 0 := funext fun j => by
      show ∑ i, (if hi : i ∈ K' then c ⟨i, hi⟩ else 0) * P i j = 0
      by_cases hj : j ∈ K
      · rw [← Finset.sum_subset (Finset.subset_univ K') fun i _ hi => by simp [hi],
          ← Finset.sum_coe_sort]
        simpa using congrFun hc ⟨j, hj⟩
      · exact Finset.sum_eq_zero fun i _ => by
          by_cases hi : i ∈ K'
          · rw [hP i hi j hj, mul_zero]
          · simp [hi]
    simpa using congrFun (Matrix.eq_zero_of_vecMul_eq_zero hP0 h1) i
  simpa using hli.fintype_card_le_finrank

/-- There are matched bases. -/
theorem exists_bases : ∃ (K : Finset ι) (U V : Matrix ι ι ℝ), U.det ≠ 0 ∧ V.det ≠ 0 ∧
    (∀ i ∈ K, (U i, V i) ∈ N) ∧
      ((U * A * V.transpose).toSquareBlockProp (· ∉ K)).det ≠ 0 := by
  obtain ⟨L, L', D, hA⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  set S := (L.map TransvectionStruct.toMatrix).prod
  set S' := (L'.map TransvectionStruct.toMatrix).prod
  have hS : S.det = 1 := TransvectionStruct.det_toMatrix_prod L
  have hS' : S'.det = 1 := TransvectionStruct.det_toMatrix_prod L'
  have hSA : S⁻¹ * A = diagonal D * S' := by
    rw [hA, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (by simp [hS])]
  let K : Finset ι := Finset.univ.filter fun i => D i = 0
  have hK : ∀ i, i ∈ K ↔ D i = 0 := by simp [K]
  have hex : ∀ i, ∃ v, i ∈ K → (S⁻¹ i, v) ∈ N := fun i => by
    by_cases hi : i ∈ K
    · obtain ⟨v, hv⟩ := h.exists_mem (S⁻¹ i) (by
        have h1 : S⁻¹ i ᵥ* A = (diagonal D * S') i := congrFun hSA i
        rw [h1]
        ext j
        rw [Matrix.diagonal_mul, (hK i).1 hi, zero_mul, Pi.zero_apply])
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose v hv using hex
  let V : Matrix ι ι ℝ := Matrix.of fun i => if i ∈ K then v i else S'⁻¹.transpose i
  have hVK : ∀ i ∈ K, V i = v i := fun i hi => if_pos hi
  have hM : S⁻¹ * A * V.transpose = diagonal D := by
    ext i j
    by_cases hj : j ∈ K
    · have h1 : A *ᵥ V j = 0 := by
        rw [hVK j hj]
        exact h.mulVec_snd _ (hv j hj)
      rw [Matrix.mul_assoc]
      refine ((congrArg (S⁻¹ i ⬝ᵥ ·) h1).trans (dotProduct_zero _)).trans ?_
      rw [Matrix.diagonal_apply]
      split_ifs with hij
      · rw [hij, (hK j).1 hj]
      · rfl
    · have h1 : V j = S'⁻¹.transpose j := if_neg hj
      have h2 : (S⁻¹ * A * S'⁻¹) i j = diagonal D i j := by
        rw [hSA, Matrix.mul_nonsing_inv_cancel_right _ _ (by simp [hS'])]
      rw [← h2]
      exact congrArg ((S⁻¹ * A) i ⬝ᵥ ·) h1
  have hS0 : S⁻¹.det ≠ 0 := by simp [Matrix.det_nonsing_inv, hS]
  refine ⟨K, S⁻¹, V, hS0, fun hV => ?_, fun i hi => by rw [hVK i hi]; exact hv i hi, ?_⟩
  · obtain ⟨w, hw, hwV⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hV
    have h1 : diagonal D *ᵥ w = 0 := by
      rw [← hM, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, hwV, Matrix.mulVec_zero]
    have hwK : ∀ i ∉ K, w i = 0 := fun i hi => by
      have h2 := congrFun h1 i
      rw [Matrix.mulVec_diagonal] at h2
      exact (mul_eq_zero.1 h2).resolve_left fun h => hi ((hK i).2 h)
    have h2 : ∑ i ∈ K, w i • (S⁻¹ i, v i) = (w ᵥ* S⁻¹, w ᵥ* V) := by
      rw [Finset.sum_congr rfl fun i hi => by rw [← hVK i hi],
        Finset.sum_subset (Finset.subset_univ K) fun i _ hi => by rw [hwK i hi, zero_smul]]
      refine Prod.ext ?_ ?_ <;> ext k <;>
        simp [Matrix.vecMul, dotProduct, Prod.fst_sum, Prod.snd_sum]
    have h3 := N.sum_mem fun i hi => N.smul_mem (w i) (hv i hi)
    rw [h2] at h3
    exact hw (Matrix.eq_zero_of_vecMul_eq_zero hS0 ((h.fst_eq_zero_iff _ h3).2 hwV))
  · have h1 : (diagonal D).toSquareBlockProp (· ∉ K) = diagonal fun i : {i // i ∉ K} => D i := by
      ext i j
      show diagonal D i j = _
      simp only [Matrix.diagonal_apply, Subtype.ext_iff]
    rw [hM, h1, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ h0 => i.2 ((hK i).2 h0)

/-- All matched bases give the same sign. -/
theorem mul_pos_of_hasKernelSign (hη : HasKernelSign A N η) (hη' : HasKernelSign A N η') :
    0 < η * η' := by
  obtain ⟨K, U, V, hUV, hK, hd⟩ := hη
  obtain ⟨K', U', V', hUV', hK', hd'⟩ := hη'
  have hne : U.det ≠ 0 ∧ V.det ≠ 0 := by constructor <;> rintro h0 <;> simp [h0] at hUV
  have hne' : U'.det ≠ 0 ∧ V'.det ≠ 0 := by constructor <;> rintro h0 <;> simp [h0] at hUV'
  have hcard : K.card = K'.card := le_antisymm
    (h.card_le hne'.1 hK' hd'.ne' hne.1 hK) (h.card_le hne.1 hK hd.ne' hne'.1 hK')
  let π : Equiv.Perm ι := (Finset.equivOfCardEq hcard).extendSubtype
  have hπ : ∀ i, i ∉ K ↔ π i ∉ K' := fun i =>
    ⟨Equiv.extendSubtype_not_mem _ i, fun hi h => hi (Equiv.extendSubtype_mem _ i h)⟩
  obtain ⟨c, hc⟩ := h.exists_eq_sq_mul (U' := U'.submatrix π id) (V' := V'.submatrix π id) hne.1
    hne.2 hK (fun i hi => hK' _ (Equiv.extendSubtype_mem _ i hi)) hd.ne'
  have hb : (U'.submatrix π id * A * (V'.submatrix π id).transpose).toSquareBlockProp (· ∉ K) =
      ((U' * A * V'.transpose).toSquareBlockProp (· ∉ K')).submatrix (π.subtypeEquiv hπ)
        (π.subtypeEquiv hπ) := rfl
  have hs : ((π.sign : ℤ) : ℝ) * ((π.sign : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
  rw [hb, Matrix.det_submatrix_equiv_self, Matrix.det_permute, Matrix.det_permute] at hc
  set x := U.det * V.det
  set y := U'.det * V'.det
  have hxy : y * ((U' * A * V'.transpose).toSquareBlockProp (· ∉ K')).det =
      c ^ 2 * (x * ((U * A * V.transpose).toSquareBlockProp (· ∉ K)).det) := by
    rw [← hc]
    linear_combination (-y * ((U' * A * V'.transpose).toSquareBlockProp (· ∉ K')).det) * hs
  have h1 : 0 ≤ x * y := by
    refine nonneg_of_mul_nonneg_left ?_ hd'
    rw [mul_assoc, hxy, show ∀ b : ℝ, x * (c ^ 2 * (x * b)) = (c * x) ^ 2 * b from fun b => by ring]
    exact mul_nonneg (sq_nonneg _) hd.le
  refine pos_of_mul_pos_left ?_ h1
  rw [show η * η' * (x * y) = η * x * (η' * y) by ring]
  exact mul_pos hUV hUV'

omit h in
/-- The sign is positive when that of the two bases together with the rest of the matrix is. -/
theorem hasKernelSign_of_pos (hK : ∀ i ∈ K, (U i, V i) ∈ N)
    (hd : 0 < η * (U.det * V.det * ((U * A * V.transpose).toSquareBlockProp (· ∉ K)).det)) :
    HasKernelSign A N η := by
  set b := ((U * A * V.transpose).toSquareBlockProp (· ∉ K)).det with hb
  rcases lt_trichotomy b 0 with hb0 | hb0 | hb0
  · -- one of the other vectors is replaced by its opposite
    obtain ⟨k, hk⟩ : ∃ k, k ∉ K := by
      by_contra! hall
      have : IsEmpty {i // i ∉ K} := ⟨fun i => i.2 (hall i)⟩
      rw [hb, Matrix.det_isEmpty] at hb0
      exact absurd hb0 (by norm_num)
    let s : ι → ℝ := Function.update 1 k (-1)
    have hs : ∀ i ∈ K, (diagonal s * U) i = U i := fun i hi => by
      ext j
      rw [Matrix.diagonal_mul, show s i = 1 from
        Function.update_of_ne (ne_of_mem_of_not_mem hi hk) _ _, one_mul]
    refine ⟨K, diagonal s * U, V, ?_, fun i hi => by rw [hs i hi]; exact hK i hi, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ k)]
      simp only [Pi.one_apply, Finset.prod_const_one, mul_one]
      refine pos_of_mul_neg_left ?_ hb0.le
      linarith
    · have h1 : (diagonal s * U * A * V.transpose).toSquareBlockProp (· ∉ K) =
          diagonal (fun i : {i // i ∉ K} => s i) *
            (U * A * V.transpose).toSquareBlockProp (· ∉ K) := by
        ext i j
        rw [Matrix.diagonal_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
        exact (Matrix.diagonal_mul _ _ _ _).trans (by rw [← Matrix.mul_assoc]; rfl)
      have h2 : ∏ i : {i // i ∉ K}, s i = -1 := by
        rw [Finset.prod_eq_single ⟨k, hk⟩ (fun i _ hi => ?_) (by simp)]
        · exact Function.update_self _ _ _
        · exact Function.update_of_ne (fun h => hi (Subtype.ext h)) _ _
      rw [h1, Matrix.det_mul, Matrix.det_diagonal, h2, ← hb]
      linarith
  · rw [hb0] at hd
    simp at hd
  · exact ⟨K, U, V, pos_of_mul_pos_left (by rwa [mul_assoc]) hb0.le, hK, hb0⟩

/-- **There is exactly one sign.** -/
theorem hasKernelSign_mul_iff {d : ℝ} (hη : η ≠ 0) (hd : d ≠ 0) :
    HasKernelSign A N (η * d) ↔ (HasKernelSign A N η ↔ 0 < d) := by
  obtain ⟨K, U, V, hU, hV, hK, hb⟩ := h.exists_bases
  set x := U.det * V.det * ((U * A * V.transpose).toSquareBlockProp (· ∉ K)).det
  have hx : x ≠ 0 := mul_ne_zero (mul_ne_zero hU hV) hb
  have key : ∀ η, HasKernelSign A N η ↔ 0 < x * η := fun η =>
    ⟨h.mul_pos_of_hasKernelSign (hasKernelSign_of_pos hK (mul_self_pos.2 hx)),
      fun hη => hasKernelSign_of_pos hK (by rwa [mul_comm])⟩
  rw [key, key, ← mul_assoc]
  rcases (mul_ne_zero hx hη).lt_or_gt with h1 | h1 <;> rcases hd.lt_or_gt with h2 | h2
  · exact iff_of_true (mul_pos_of_neg_of_neg h1 h2) (iff_of_false h1.not_gt h2.not_gt)
  · exact iff_of_false (mul_neg_of_neg_of_pos h1 h2).not_gt fun h => h1.not_gt (h.2 h2)
  · exact iff_of_false (mul_neg_of_pos_of_neg h1 h2).not_gt fun h => h2.not_gt (h.1 h1)
  · exact iff_of_true (mul_pos h1 h2) (iff_of_true h1 h2)

end MatchesKernels

/-- A change of bases by matrices `P` and `Q` changes the sign by that of their determinants. -/
theorem hasKernelSign_changeBases_iff {P Q : Matrix ι ι ℝ} (hP : P.det ≠ 0) (hQ : Q.det ≠ 0)
    {N N' : Set ((ι → ℝ) × (ι → ℝ))} (hN : ∀ p, p ∈ N' ↔ (p.1 ᵥ* P, p.2 ᵥ* Q) ∈ N) :
    HasKernelSign (P * A * Q.transpose) N' η ↔ HasKernelSign A N (η * (P.det * Q.det)) := by
  have hdet : ∀ U V : Matrix ι ι ℝ, η * (P.det * Q.det) * ((U * P).det * (V * Q).det) =
      η * (U.det * V.det) * (P.det * Q.det) ^ 2 := fun U V => by
    rw [Matrix.det_mul, Matrix.det_mul]
    ring
  constructor
  · rintro ⟨K, U, V, hUV, hK, hd⟩
    refine ⟨K, U * P, V * Q, ?_, fun i hi => (hN _).1 (hK i hi), ?_⟩
    · rw [hdet]
      positivity
    · simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using hd
  · rintro ⟨K, U, V, hUV, hK, hd⟩
    obtain ⟨U, rfl⟩ : ∃ U', U' * P = U := ⟨U * P⁻¹, by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hP), Matrix.mul_one]⟩
    obtain ⟨V, rfl⟩ : ∃ V', V' * Q = V := ⟨V * Q⁻¹, by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hQ), Matrix.mul_one]⟩
    rw [hdet] at hUV
    refine ⟨K, U, V, pos_of_mul_pos_left hUV (sq_nonneg _), fun i hi => (hN _).2 (hK i hi), ?_⟩
    simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using hd

end Kuperberg
