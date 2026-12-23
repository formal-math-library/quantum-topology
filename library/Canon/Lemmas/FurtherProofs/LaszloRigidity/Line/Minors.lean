/-
Maximal minors of the rows of a matrix under unitary changes of the columns.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Maximal minors

The maximal minors of a matrix are the coordinates of the exterior product of its rows.  A unitary
change of the columns preserves the sum of their squares.

## Main definitions

* `LaszloRigidity.minors`: the determinants of as many columns as there are rows.

## Main results

* `LaszloRigidity.sum_norm_minors_mul`: unitary changes of the columns.
* `LaszloRigidity.exists_minors_ne_zero`: independent rows have a minor.
* `LaszloRigidity.exists_minors_eq_mul`: the minors of combinations of the rows.
-/

noncomputable section

open Matrix

namespace LaszloRigidity

variable {α κ : Type*} [Fintype α] [DecidableEq α] {N : ℕ}

/-- The determinants of the columns `φ` of a matrix. -/
def minors (V : Matrix α κ ℂ) (φ : α → κ) : ℂ :=
  (V.submatrix id φ).det

/-- The minors as an alternating function of the columns. -/
theorem minors_eq (V : Matrix α κ ℂ) (φ : α → κ) :
    minors V φ = detRowAlternating fun b a => V a (φ b) := by
  rw [minors, ← det_transpose]
  rfl

/-- The minors of a product of matrices. -/
theorem minors_mul (V : Matrix α (Fin N) ℂ) (U : Matrix (Fin N) κ ℂ) (φ : α → κ) :
    minors (V * U) φ = ∑ ψ : α → Fin N, (∏ b, U (ψ b) (φ b)) * minors V ψ := by
  have h2 : (fun b a => (V * U) a (φ b)) = fun b => ∑ j, U j (φ b) • fun a => V a j := by
    ext b a
    simp [Matrix.mul_apply, mul_comm]
  rw [minors_eq, h2]
  refine ((detRowAlternating (R := ℂ) (n := α)).toMultilinearMap.map_sum
    fun b j => U j (φ b) • fun a => V a j).trans (Finset.sum_congr rfl fun ψ _ => ?_)
  rw [minors_eq]
  exact (detRowAlternating (R := ℂ) (n := α)).toMultilinearMap.map_smul_univ
    (fun b => U (ψ b) (φ b)) fun b a => V a (ψ b)

/-- The products of the entries of a unitary matrix are a unitary matrix. -/
theorem prod_mem_unitaryGroup {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    (Matrix.of fun ψ φ : α → Fin N => ∏ b, U (ψ b) (φ b)) ∈ unitaryGroup (α → Fin N) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext ψ ψ'
  have h1 : ∀ j k, ∑ l, U j l * star (U k l) = if j = k then 1 else 0 := fun j k => by
    have := congrFun (congrFun (mem_unitaryGroup_iff.1 hU) j) k
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [star_apply, of_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun b l => U (ψ b) l * star (U (ψ' b) l)]
  simp only [h1, Finset.prod_ite_zero, Finset.prod_const_one, funext_iff, Finset.mem_univ,
    true_implies]

/-- **Unitary changes of the columns** preserve the sum of the squares of the minors. -/
theorem sum_norm_minors_mul (V : Matrix α (Fin N) ℂ) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    ∑ φ, ‖minors (V * U) φ‖ ^ 2 = ∑ φ, ‖minors V φ‖ ^ 2 := by
  set T := Matrix.of fun ψ φ : α → Fin N => ∏ b, U (ψ b) (φ b)
  have h1 : minors (V * U) = minors V ᵥ* T := funext fun φ => by
    rw [minors_mul, vecMul, dotProduct]
    exact Finset.sum_congr rfl fun ψ _ => mul_comm _ _
  have h2 : ∀ x : (α → Fin N) → ℂ, ((∑ φ, ‖x φ‖ ^ 2 : ℝ) : ℂ) = x ⬝ᵥ star x := fun x => by
    rw [dotProduct]
    push_cast
    exact Finset.sum_congr rfl fun φ _ => (Complex.mul_conj' _).symm
  have h3 := mem_unitaryGroup_iff.1 (prod_mem_unitaryGroup (α := α) hU)
  refine Complex.ofReal_injective ?_
  rw [h2, h2, h1, star_vecMul, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose, h3,
    one_mulVec]

/-- Multiples of the rows. -/
theorem minors_diagonal_mul (V : Matrix α κ ℂ) (u : α → ℂ) (φ : α → κ) :
    minors (diagonal u * V) φ = (∏ a, u a) * minors V φ := by
  rw [minors, minors, ← det_diagonal, ← det_mul]
  rfl

/-- A multiple of one row can be added to another one. -/
theorem minors_updateRow_add_smul (V : Matrix α κ ℂ) {a a' : α} (h : a ≠ a') (c : ℂ) (φ : α → κ) :
    minors (V.updateRow a (V a + c • V a')) φ = minors V φ := by
  rw [minors, minors, ← det_updateRow_add_smul_self (V.submatrix id φ) h c]
  congr 1
  ext i l
  simp only [submatrix_apply, updateRow_apply, id]
  rfl

/-- A multiple of a row. -/
theorem minors_updateRow_smul (V : Matrix α κ ℂ) (a : α) (c : ℂ) (φ : α → κ) :
    minors (V.updateRow a (c • V a)) φ = c * minors V φ := by
  have h1 := det_updateRow_smul (V.submatrix id φ) a c ((V.submatrix id φ) a)
  rw [updateRow_eq_self] at h1
  rw [minors, minors, ← h1]
  congr 1
  ext i l
  simp only [submatrix_apply, updateRow_apply, id]
  rfl

/-- Dependent rows have no minors. -/
theorem linearIndependent_of_minors_ne_zero {V : Matrix α κ ℂ} {φ : α → κ}
    (h : minors V φ ≠ 0) : LinearIndependent ℂ V.row :=
  LinearIndependent.of_comp (LinearMap.funLeft ℂ ℂ φ) (linearIndependent_rows_of_det_ne_zero h)

/-- **Independent rows have a minor.** -/
theorem exists_minors_ne_zero {V : Matrix α (Fin N) ℂ} (h : LinearIndependent ℂ V.row) :
    ∃ φ, minors V φ ≠ 0 := by
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin N) α ℂ, V * W = 1 := by
    refine mulVec_surjective_iff_exists_right_inverse.1 (LinearMap.range_eq_top.1 ?_ :
      Function.Surjective V.mulVecLin)
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank, h.rank_matrix, Module.finrank_fintype_fun_eq_card]
  by_contra! h0
  have h1 := minors_mul V W id
  rw [hW, Finset.sum_eq_zero fun ψ _ => by rw [h0, mul_zero]] at h1
  simp [minors] at h1

/-- **The minors of combinations of the rows** are multiples of those of the rows. -/
theorem exists_minors_eq_mul {V V' : Matrix α κ ℂ}
    (h : ∀ a, V'.row a ∈ Submodule.span ℂ (Set.range V.row)) :
    ∃ c, ∀ φ, minors V' φ = c * minors V φ := by
  choose C hC using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h a)
  refine ⟨(Matrix.of C).det, fun φ => ?_⟩
  rw [minors, minors, ← det_mul]
  congr 1
  ext a b
  have h2 := congrFun (hC a) (φ b)
  rw [Finset.sum_apply] at h2
  exact h2.symm

end LaszloRigidity

end
