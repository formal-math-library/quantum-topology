/-
Operators with further unknowns and equations for given vectors and forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Bordered
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Unknowns and equations for vectors and forms

A holomorphic curve and the linearised monopole equations near it have related operators.  Further
unknowns and equations for the operator of the curve are lifted to such for the monopole equations.
They are given by vectors and forms.

## Main definition

* `FurtherProofs.InstantonKnot.borderedBy T ψ w M`: the operator `T` with further unknowns and
  equations.
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {p q : ℕ}

/-- The operator `T` with unknowns for the vectors `ψ`, equations for the forms `w`, and the matrix
`M` between them. -/
def borderedBy (T : E →L[ℝ] F) (ψ : Fin p → F) (w : Fin q → E →L[ℝ] ℝ)
    (M : Matrix (Fin q) (Fin p) ℝ) : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ) :=
  (T.coprod (Fintype.linearCombination ℝ ψ).toContinuousLinearMap).prod
    ((ContinuousLinearMap.pi w).coprod M.mulVecLin.toContinuousLinearMap)

theorem borderedBy_apply (T : E →L[ℝ] F) (ψ : Fin p → F) (w : Fin q → E →L[ℝ] ℝ)
    (M : Matrix (Fin q) (Fin p) ℝ) (x : E × (Fin p → ℝ)) :
    borderedBy T ψ w M x = (T x.1 + ∑ i, x.2 i • ψ i, (fun j => w j x.1) + M.mulVec x.2) := rfl

@[simp]
theorem corner_borderedBy (T : E →L[ℝ] F) (ψ : Fin p → F) (w : Fin q → E →L[ℝ] ℝ)
    (M : Matrix (Fin q) (Fin p) ℝ) : corner (borderedBy T ψ w M) = T := by
  ext x
  simp [borderedBy_apply]

end FurtherProofs.InstantonKnot
