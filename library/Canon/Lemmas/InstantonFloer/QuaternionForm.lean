/-
The form of a positive semidefinite matrix on tuples of quaternions is nonnegative.
-/
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Forms of matrices on tuples of quaternions
-/

open scoped Quaternion RealInnerProductSpace

namespace SingularInstanton

/-- The form of a positive semidefinite matrix on tuples of quaternions is nonnegative. -/
theorem sum_inner_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (w : ι → ℍ[ℝ]) : 0 ≤ ∑ i, ∑ j, M i j * ⟪w i, w j⟫ := by
  classical
  have key : ∀ f : ι → ℝ, 0 ≤ ∑ i, ∑ j, M i j * (f i * f j) := fun f => by
    have h := hM.dotProduct_mulVec_nonneg f
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm, mul_comm] using h
  have he : ∀ i j, ⟪w i, w j⟫ = (w i).re * (w j).re + (w i).imI * (w j).imI +
      (w i).imJ * (w j).imJ + (w i).imK * (w j).imK := fun i j => by
    simp [Quaternion.inner_def]
  simp only [he, mul_add, Finset.sum_add_distrib]
  have h1 := key fun i => (w i).re
  have h2 := key fun i => (w i).imI
  have h3 := key fun i => (w i).imJ
  have h4 := key fun i => (w i).imK
  linarith

end SingularInstanton
