/-
A point of SL₃ that carries forms of the Kostant slice to negatives of forms of the slice.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CubicMoment

/-!
# Negatives of the forms of the slice for `SL₃`

The negatives of the forms of a Kostant slice are conjugate to forms of the slice.  For the
companion matrices of the polynomials `X³ - c` one diagonal matrix does this for all `c`.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.exists_negating_point`: the point.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup
open SlThree (Lie mat)

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The matrix of a form of the Kostant slice. -/
abbrev jordanSliceMatrix (c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (6 : ℂ) • !![0, 1, 0; 0, 0, 1; c, 0, 0]

/-- The determinant of a matrix of the slice. -/
theorem det_jordanSliceMatrix (c : ℂ) : (jordanSliceMatrix c).det = 216 * c := by
  simp [jordanSliceMatrix, Matrix.det_fin_three]
  ring

/-- The matrices of the slice are traceless. -/
theorem trace_jordanSliceMatrix (c : ℂ) : (jordanSliceMatrix c).trace = 0 := by
  simp [jordanSliceMatrix, Matrix.trace_fin_three]

/-- A point of the group carries each of these forms to the negative of another. -/
theorem exists_negating_point : ∃ g : (specialLinear 3).Point, ∀ c,
    traceDual (jordanSliceMatrix c) ∘ₗ PointDerivation.adjoint (pointInv g) =
      -traceDual (jordanSliceMatrix (-c)) := by
  let D : Matrix (Fin 3) (Fin 3) ℂ := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
  have hD : D.det = 1 := by simp [D, Matrix.det_fin_three]
  let g : (specialLinear 3).Point := SpecialLinearFunctions.lift D hD
  have hg : (pointMatrix g).1 = D := pointMatrix_lift D hD
  refine ⟨pointInv g, fun c ↦ ?_⟩
  rw [show pointInv (pointInv g) = g from congrArg WithConv.ofConv (inv_inv (WithConv.toConv g)),
    traceDual_comp_adjoint, hg]
  refine LinearMap.ext fun ξ ↦ ?_
  change (D.adjugate * jordanSliceMatrix c * D * mat ξ).trace =
    -(jordanSliceMatrix (-c) * mat ξ).trace
  rw [← Matrix.trace_neg, ← Matrix.neg_mul]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, jordanSliceMatrix, Matrix.adjugate_fin_three, Matrix.mul_apply, Fin.sum_univ_three]

end GarsideBaxter.MooreTachikawa.SlThree

end
