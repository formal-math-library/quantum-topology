/-
Elements with an invertible matrix of values are a basis.
-/
import Mathlib.LinearAlgebra.Determinant

/-!
# Bases from invertible matrices of values

Let `α₁, …, αₙ` be elements of a free module of rank `n` and `D₁, …, Dₙ` functionals.  If the matrix
`D_t(α_s)` is invertible, the elements form a basis.

## Main results

* `Module.Basis.exists_coe_eq_of_isUnit`: the basis.
* `Matrix.isUnit_of_toBlocks₁₁_eq_zero`: a matrix of four blocks, one zero and two diagonal, that is
  invertible.
-/

open Matrix

/-- Elements on which as many functionals have an invertible matrix form a basis. -/
theorem Module.Basis.exists_coe_eq_of_isUnit {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype ι] [DecidableEq ι] (e : Module.Basis ι R M) (D : ι → M →ₗ[R] R)
    (α : ι → M) (hD : IsUnit (of fun t s => D t (α s))) :
    ∃ b : Module.Basis ι R M, ⇑b = α := by
  have h : of (fun t s => D t (α s)) = of (fun t r => D t (e r)) * e.toMatrix α := by
    ext t s
    conv_lhs => rw [of_apply, ← e.sum_repr (α s), map_sum]
    simp [mul_apply, Module.Basis.toMatrix_apply, mul_comm]
  rw [isUnit_iff_isUnit_det, h, det_mul] at hD
  obtain ⟨h1, h2⟩ := (is_basis_iff_det e).2 (isUnit_of_mul_isUnit_right hD)
  exact ⟨Module.Basis.mk h1 h2.ge, Module.Basis.coe_mk _ _⟩

/-- A matrix of four blocks is invertible if the first is zero and the two beside it are diagonal
with units on the diagonal. -/
theorem Matrix.isUnit_of_toBlocks₁₁_eq_zero {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    {A : Matrix (m ⊕ m) (m ⊕ m) R} (h₁ : ∀ i j, A (.inl i) (.inl j) = 0)
    (h₂ : ∀ i j, i ≠ j → A (.inl i) (.inr j) = 0 ∧ A (.inr i) (.inl j) = 0)
    (h₃ : ∀ i, IsUnit (A (.inl i) (.inr i)) ∧ IsUnit (A (.inr i) (.inl i))) : IsUnit A := by
  have h : A.submatrix id (Equiv.sumComm m m) = fromBlocks (diagonal fun i => A (.inl i) (.inr i)) 0
      A.toBlocks₂₂ (diagonal fun i => A (.inr i) (.inl i)) := by
    ext (i | i) (j | j)
    · rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij, (h₂ i j hij).1]
    · simp [h₁]
    · rfl
    · rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij, (h₂ i j hij).2]
  rw [isUnit_iff_isUnit_det]
  refine isUnit_of_mul_isUnit_right (x := ((Equiv.Perm.sign (Equiv.sumComm m m) : ℤ) : R)) ?_
  rw [← det_permute', h, det_fromBlocks_zero₁₂, det_diagonal, det_diagonal]
  exact (IsUnit.prod_univ_iff.2 fun i => (h₃ i).1).mul (IsUnit.prod_univ_iff.2 fun i => (h₃ i).2)
