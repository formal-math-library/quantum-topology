import Canon.Lemmas.Diagram.Vogel.Basic
import Canon.Skein.Teichmuller.Fock.RibbonGraph

/-!
# The faces of a link diagram are those of its combinatorial map

The code of a link diagram has a quarter turn counterclockwise at its crossings and an involution
along its arcs, and so is a combinatorial map. `CombinatorialMap.facePerm` goes along a dart and
turns clockwise, which keeps a face on the left; `Diagram.PD.facePerm` goes along a dart and turns
counterclockwise, which keeps a face on the right. So the second is the first for the clockwise
turn, and for one turn the two run through the same faces, in opposite directions and on opposite
darts.

## Main definitions

* `Published3.Links.diagramMap`: the combinatorial map of a link diagram.

## Main results

* `Published3.Links.facePerm_clockwise`
* `Published3.Links.sameCycle_facePerm_diagramMap_iff`
-/

namespace Published3.Links

open Diagram

/-- The combinatorial map of a link diagram: its darts, with the quarter turn counterclockwise at
the crossings and the arcs. -/
def diagramMap (D : PD) : CombinatorialMap where
  H := D.Dart
  rot := D.rotPerm
  opp := D.edgePerm
  opp_opp := D.edge_edge
  opp_ne := D.edge_ne

/-- The face step of a diagram is that of its combinatorial map with the turn clockwise. -/
theorem facePerm_clockwise (D : PD) :
    ({ diagramMap D with rot := D.rotPerm.symm } : CombinatorialMap).facePerm = D.facePerm :=
  rfl

/-- The face steps of a diagram and of its combinatorial map are inverse to each other, up to
passing from a dart to the other end of its arc. -/
theorem facePerm_diagramMap (D : PD) :
    (diagramMap D).facePerm = D.edgePerm * D.facePerm⁻¹ * D.edgePerm⁻¹ := by
  rw [PD.facePerm, mul_inv_rev, mul_assoc, mul_assoc, mul_inv_cancel_left]
  refine congrArg (D.rotPerm⁻¹ * ·) (Equiv.ext fun d => ?_)
  exact (Equiv.eq_symm_apply _).2 (D.edge_edge d)

/-- Two darts have the same face on their right exactly when the other ends of their arcs have the
same face on their left. -/
theorem sameCycle_facePerm_diagramMap_iff (D : PD) (d e : D.Dart) :
    (diagramMap D).facePerm.SameCycle (D.edge d) (D.edge e) ↔ D.facePerm.SameCycle d e := by
  have h (x : D.Dart) : D.edgePerm⁻¹ (D.edge x) = x := D.edgePerm.symm_apply_apply x
  have key : (D.edgePerm * D.facePerm⁻¹ * D.edgePerm⁻¹).SameCycle (D.edge d) (D.edge e) ↔
      D.facePerm.SameCycle d e := by
    rw [Equiv.Perm.sameCycle_conj, Equiv.Perm.sameCycle_inv, h, h]
  exact facePerm_diagramMap D ▸ key

end Published3.Links
