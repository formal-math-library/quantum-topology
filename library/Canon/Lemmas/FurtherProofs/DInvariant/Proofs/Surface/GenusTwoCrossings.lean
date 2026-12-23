import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.Surface.Intersection

/-!
# Curves of genus two that cannot be pulled apart

A circle-valued map that omits a value off a curve `β` and is essential along a loop `γ` shows
that `γ` cannot be isotoped off `β`.  The angles about the centres of the holes of
`Surface.standard 2` give in this way the intersection number one for the neighbours in the
chain of sections `y = 0` and boundary circles of holes.
-/

noncomputable section

open Topology Set

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

namespace GenusTwo

/-- Crossing once and not being separable give the intersection number one. -/
theorem geometricIntersection_eq_one {X : Type*} [TopologicalSpace X] {α β : Set X}
    (h : CrossOnce α β) (h1 : 1 ≤ geometricIntersection α β) :
    geometricIntersection α β = 1 :=
  le_antisymm ((geometricIntersection_le_encard_inter_self α β).trans_eq h.encard_inter) h1

end GenusTwo

end FurtherProofs.DInvariant.Surface
