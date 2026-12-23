/-
The direction of the alternating diagram of the knot `5_2`.
-/
import Canon.Diagram.Rational
import Canon.Lemmas.Knot.TwistKnotCurves

/-!
# The direction of the alternating diagram of the knot `5_2`

## Main definitions and results

* `Knot.fiveTwoOrientation`
-/

open scoped ContDiff

noncomputable section

namespace Knot

open FiveTwoCurve

/-! ### The knot `5_2` -/

/-- The closed curve with the coordinates `x`, `y`, `z` of `Knot.FiveTwoCurve`. -/
def fiveTwoCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[x t, y t, z t]

/-- The direction of the code `Diagram.twoBridge [2, 3]` given by the curve: the curve leaves the
second crossing at the darts `0` and `3`, and the other four crossings at the darts `1` and
`2`. -/
def fiveTwoOrientation : (Diagram.twoBridge [2, 3]).Orientation where
  out d := (d.2 = 1 ∨ d.2 = 2) != (d.1.val = 1)
  out_edge := by decide
  out_opp := by decide
  loopDir _ := false

end Knot
