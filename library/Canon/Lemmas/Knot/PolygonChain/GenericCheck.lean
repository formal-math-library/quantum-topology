/-
Integer checks of regular projections, and the signed overcrossings of two integer polygons.
-/
import Canon.Lemmas.Diagram.IntegerPolygon
import Canon.Lemmas.Knot.PolygonChain.Check

/-!
# Checking regular projections with integers

* `Knot.PolygonChain.IsGeneric`: no edge of the state is vertical, two edges have disjoint shadows,
  follow one another without turning back or cross, and no edge has two crossings in one point.
* `Knot.PolygonChain.crossingSum`: the sum of the signs of the crossings at which one closed
  integer polygon passes over another.
-/

namespace Knot.PolygonChain

open Diagram.IntPolygon (cross Corner SegmentsApart)

/-- The shadows of two edges cross in inner points of both. -/
def Crosses (e f : Point × Point) : Prop :=
  cross e.1 e.2 e.1 f.1 * cross e.1 e.2 e.1 f.2 < 0 ∧
    cross f.1 f.2 f.1 e.1 * cross f.1 f.2 f.1 e.2 < 0

instance (e f : Point × Point) : Decidable (Crosses e f) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The determinant of the shadows of two edges. -/
def crossingDen (e f : Point × Point) : ℤ := cross e.1 e.2 f.1 f.2

/-- The parameter on `e` of its crossing with `f`, times `crossingDen e f`. -/
def crossingNum (e f : Point × Point) : ℤ := cross e.1 f.1 f.1 f.2

/-- The edge `e` is higher than `f` where their shadows cross. -/
def IsHigher (e f : Point × Point) : Prop :=
  0 < crossingDen e f * ((e.1.2.2 - f.1.2.2) * crossingDen e f +
    crossingNum e f * (e.2.2.2 - e.1.2.2) + crossingNum f e * (f.2.2.2 - f.1.2.2))

instance (e f : Point × Point) : Decidable (IsHigher e f) :=
  inferInstanceAs (Decidable (0 < _))

/-- The edge `f` starts where `e` ends and does not turn back on it. -/
def Follows (e f : Point × Point) : Prop :=
  e.2 = f.1 ∧ Corner (m := 2) ![e.1, e.2, f.2] 0

instance (e f : Point × Point) : Decidable (Follows e f) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The shadows of two edges are apart, cross, or meet in a common end only. -/
def Meets (e f : Point × Point) : Prop :=
  SegmentsApart e.1 e.2 f.1 f.2 ∨ Follows e f ∨ Follows f e ∨ Crosses e f

instance (e f : Point × Point) : Decidable (Meets e f) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- The crossings on the edge `e` are at different places. -/
def HasDistinctCrossings (S : List (List Point)) (e : Point × Point) : Prop :=
  ((allEdges S).filter fun f => decide (Crosses e f)).Pairwise fun f g =>
    crossingNum e f * crossingDen e g ≠ crossingNum e g * crossingDen e f

instance (S : List (List Point)) (e : Point × Point) : Decidable (HasDistinctCrossings S e) :=
  inferInstanceAs (Decidable (List.Pairwise _ _))

/-- The two edges are the same or meet as in a regular projection. -/
def SameOrMeets (e f : Point × Point) : Prop := f = e ∨ Meets e f

instance (e f : Point × Point) : Decidable (SameOrMeets e f) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The projection of the state is regular. -/
abbrev IsGeneric (S : List (List Point)) : Prop :=
  (∀ e ∈ allEdges S, e.1.1 ≠ e.2.1 ∨ e.1.2.1 ≠ e.2.2.1) ∧
    (∀ e ∈ allEdges S, ∀ f ∈ allEdges S, SameOrMeets e f) ∧
    ∀ e ∈ allEdges S, HasDistinctCrossings S e

/-- The sign of a crossing at which `e` passes over `f`, zero for other pairs of edges. -/
def overSign (e f : Point × Point) : ℤ :=
  if Crosses e f ∧ IsHigher e f then (if 0 < crossingDen e f then 1 else -1) else 0

/-- The sum of the signs of the crossings at which the first polygon passes over the second. -/
def crossingSum (l l' : List Point) : ℤ :=
  ((edgesOf l).map fun e => ((edgesOf l').map fun f => overSign e f).sum).sum

end Knot.PolygonChain
