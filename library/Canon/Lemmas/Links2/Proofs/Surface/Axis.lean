/-
The axis of an integral matrix: the notions of the proofs and the published ones.
-/
import Canon.Lemmas.Surface.CurveGraph.AxisCurve
import Canon.Published2.HyperbolicAxis
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

/-!
# The axis of a matrix

## Main results

* `Published2.Links.Axis.axisValue_eq`: `Surface.axisValue` is the value of Mathlib's fixed-point
  polynomial of the matrix.
* `Published2.Links.Axis.axisSet_eq`: `Surface.axisSet` is the axis of the matrix.
* `Published2.Links.Axis.axisHi_eq`: `Surface.axisHi` is the greater fixed point of the matrix.
-/

open scoped MatrixGroups
open Matrix.SpecialLinearGroup Published2.HyperbolicAxis

namespace Published2.Links.Axis

/-- **The dehomogenised form of the axis is the fixed-point polynomial.**  For every matrix in
`SL(2, ℤ)` and every real number `r`, the number `Surface.axisValue δ r` is the value at `r` of the
polynomial of Mathlib whose roots are the fixed points of the Möbius transformation. -/
theorem axisValue_eq (δ : SL(2, ℤ)) (r : ℝ) :
    Surface.axisValue δ r =
      Polynomial.aeval r (Matrix.GeneralLinearGroup.fixpointPolynomial (δ : GL (Fin 2) ℤ)) := by
  simp [Surface.axisValue, Matrix.GeneralLinearGroup.fixpointPolynomial]

/-- **The two axes are equal**, for every matrix in `SL(2, ℤ)`: the set `Surface.axisSet γ` is the
axis of `γ` as a real matrix. -/
theorem axisSet_eq (γ : SL(2, ℤ)) : Surface.axisSet γ = axis (mapGL ℝ γ) := by
  ext z
  simp [Surface.axisSet, axis]

/-- **The two greater fixed points are equal**, for every matrix in `SL(2, ℤ)`: the number
`Surface.axisHi γ` is the greater fixed point of `γ` as a real matrix. -/
theorem axisHi_eq (γ : SL(2, ℤ)) : Surface.axisHi γ = greaterFixedPoint (mapGL ℝ γ) := by
  have hd : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    exact_mod_cast Matrix.det_fin_two γ.1 ▸ γ.det_coe
  have h : (mapGL ℝ γ).val.discr = ((γ 0 0 : ℝ) + γ 1 1) ^ 2 - 4 := by
    rw [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simpa using hd
  rw [Surface.axisHi, greaterFixedPoint, h]
  simp

end Published2.Links.Axis
