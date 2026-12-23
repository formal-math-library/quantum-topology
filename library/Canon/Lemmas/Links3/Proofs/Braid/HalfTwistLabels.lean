import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.RationalLabelling
import Canon.Published3.Braid.HurwitzAction

/-!
# The half twist on pairs of meridians

The proofs on rational tangles let a half twist act on the pairs of elements of a group.  Read from
right to left this is the official Hurwitz move on two strands.

## Main results

* `Published3.Links.permCongr_halfTwist_eq_hurwitzMove`
-/

namespace Published3.Links

open Canon.UnorientedVirtualTangleDiagram

/-- **The half twist** of two strands, `(x, y) ↦ (y, y x y⁻¹)`, is the official Hurwitz move on the
pairs of elements of the group, when the entries of a pair are written in the opposite order. -/
theorem permCongr_halfTwist_eq_hurwitzMove (G : Type*) [Group G] :
    ((Equiv.prodComm G G).trans (finTwoArrowEquiv (Quandle.Conj G)).symm).permCongr halfTwist =
      hurwitzMove (Quandle.Conj G) (0 : Fin (2 - 1)) := by
  ext x k
  fin_cases k <;> rfl

end Published3.Links
