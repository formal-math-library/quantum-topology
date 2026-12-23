import Canon.Lemmas.Hyperbolic.Rigidity.Lines
import Canon.Lemmas.Links.Hyperbolic.AxisDistance
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# The distance to the vertical axis and its hyperbolic cosine

`Published.Hyperbolic.axisDist` is the distance from a point of the upper half-space to the geodesic
from `0` to `∞`. `Hyperbolic.HalfSpaceModel.axisCosh` is the quotient of the norm of the point by
its height, which is the hyperbolic cosine of this distance.

## Main results

* `Published.Links.AxisDistance.axisCosh_eq_cosh`: the second function is the hyperbolic cosine of
  the first.
* `Published.Links.AxisDistance.axisDist_eq_arcosh`: the first function in terms of the second.
-/

namespace Published.Links.AxisDistance

open Published.Hyperbolic

variable {n : ℕ} (x : _root_.Hyperbolic.HalfSpaceModel n)

/-- The function `Hyperbolic.HalfSpaceModel.axisCosh` is the hyperbolic cosine of the distance
`Published.Hyperbolic.axisDist` to the geodesic from `0` to `∞`. -/
theorem axisCosh_eq_cosh : x.axisCosh = Real.cosh (axisDist x) :=
  (cosh_axisDist x).symm

/-- The distance `Published.Hyperbolic.axisDist` to the geodesic from `0` to `∞` is the inverse
hyperbolic cosine of `Hyperbolic.HalfSpaceModel.axisCosh`. -/
theorem axisDist_eq_arcosh : axisDist x = Real.arcosh x.axisCosh := by
  rw [axisCosh_eq_cosh, Real.arcosh_cosh (axisDist_nonneg x)]

end Published.Links.AxisDistance
