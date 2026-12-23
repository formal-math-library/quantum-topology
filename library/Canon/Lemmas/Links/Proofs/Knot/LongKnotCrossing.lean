import Canon.Lemmas.GaussDiagram.Formula.DiagramCode
import Canon.Published.Diagram.CurveCrossing

/-!
# The crossings of a long knot

A long knot is a curve in space, and its diagram is the vertical projection of this curve. The
crossings and the positive crossings of the long knot are those of the curve.

## Main results

* `Published.Links.LongKnotCrossing.crossing_iff`: `Knot.LongKnot.Crossing` is
  `Published.Diagram.IsCrossing` for the curve of the long knot.
* `Published.Links.LongKnotCrossing.crossing_and_positive_iff`: the crossings that satisfy
  `Knot.LongKnot.Positive` are those of `Published.Diagram.IsPositiveCrossing`.
-/

namespace Published.Links.LongKnotCrossing

open Knot

variable (K : LongKnot) (s t : ℝ)

/-- Two parameters are a crossing `Knot.LongKnot.Crossing` of a long knot, the first one on the
upper branch, exactly if they are a crossing `Published.Diagram.IsCrossing` of its curve. -/
theorem crossing_iff : K.Crossing s t ↔ Diagram.IsCrossing K s t := Iff.rfl

/-- A crossing of a long knot is positive in the sense of `Knot.LongKnot.Positive` exactly if it is
a positive crossing `Published.Diagram.IsPositiveCrossing` of the curve. -/
theorem crossing_and_positive_iff :
    K.Crossing s t ∧ K.Positive s t ↔ Diagram.IsPositiveCrossing K s t := Iff.rfl

end Published.Links.LongKnotCrossing
