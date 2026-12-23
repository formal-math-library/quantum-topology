/-
The inertia of a symmetric matrix and of its quadratic form.
-/
import Canon.Lemmas.Inertia.QuadraticForm

/-!
# The inertia of the quadratic form of a symmetric matrix

## Main results

* `Matrix.posInertia_eq_sigPos_toQuadraticForm`: the inertia of a symmetric real matrix is that of
  its quadratic form.
-/

noncomputable section

namespace Matrix

/-- The inertia of a symmetric real matrix is that of its quadratic form. -/
theorem posInertia_eq_sigPos_toQuadraticForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) :
    A.posInertia = sigPos A.toQuadraticForm' ∧ A.negInertia = sigNeg A.toQuadraticForm' := by
  have h : A.toQuadraticForm'.toMatrix (Pi.basisFun ℝ ι) = A := by
    have hs : ∀ x y : ι → ℝ,
        Matrix.toLinearMap₂' ℝ A x y = Matrix.toLinearMap₂' ℝ A y x := by
      intro x y
      simp only [Matrix.toLinearMap₂'_apply']
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]
    rw [QuadraticForm.toMatrix, Matrix.toQuadraticForm', QuadraticMap.associated_left_inverse ℝ hs]
    exact LinearMap.toMatrix'_toLinearMap₂' A
  exact ⟨by rw [← QuadraticForm.posInertia_toMatrix _ (Pi.basisFun ℝ ι), h],
    by rw [← QuadraticForm.negInertia_toMatrix _ (Pi.basisFun ℝ ι), h]⟩

end Matrix
