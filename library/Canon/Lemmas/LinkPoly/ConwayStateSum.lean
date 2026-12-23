/-
The state sum of the Conway polynomial relative to an arbitrary starting arc.
-/
import Canon.LinkPoly.Conway

/-!
# The state sum of the Conway polynomial from an arbitrary arc

The polynomial `LinkPoly.conway` counts the ascending states of the walk that starts on one fixed
arc of the diagram.  The lemmas on its skein relation need the same sum for the walk from every
arc, with the variable specialised to an element of a commutative ring.
-/

namespace LinkPoly

namespace conway

open Diagram

variable {R : Type*} [CommRing R]

/-- The state sum of an oriented diagram relative to the arc that leaves a crossing at the dart
`b`, evaluated at `z`: the sum over the sets `S` of crossings that are ascending from `b` of the
product of the local writhes of the crossings of `S` times `z ^ |S|`. -/
def stateSum (z : R) (X : Σ D : PD, D.Orientation) (b : X.1.Dart) : R :=
  ∑ S : Finset X.1.Crossing, if IsAscending X.1 X.2 S b then
    ((∏ c ∈ S, X.1.sign X.2 c : ℤ) : R) * z ^ S.card else 0

end conway

end LinkPoly
