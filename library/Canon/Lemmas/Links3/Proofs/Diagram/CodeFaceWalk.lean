import Canon.Bridge.Proofs.Montesinos.Regions
import Canon.Skein.Teichmuller.Fock.RibbonGraph

/-!
# The faces of an unoriented code are those of its combinatorial map

The slots of a code `Canon.UnorientedDiagram`, with the quarter turn counterclockwise at its
crossings and its edges, are a combinatorial map.  `CombinatorialMap.facePerm` goes along an edge
and turns clockwise, which keeps a face on the left; `Canon.UnorientedDiagram.facePerm` goes along
an edge and turns counterclockwise, which keeps a face on the right.  So the second is the first for
the clockwise turn, and for one turn the two run through the same faces, in opposite directions and
on opposite slots.

## Main definitions

* `Published3.Links.CodeFaceWalk.codeMap`: the combinatorial map of a code.

## Main results

* `Published3.Links.CodeFaceWalk.facePerm_clockwise`
* `Published3.Links.CodeFaceWalk.sameCycle_facePerm_codeMap_iff`
-/

namespace Published3.Links.CodeFaceWalk

open Canon

/-- The quarter turn counterclockwise at the crossings of a code, as a permutation of the slots. -/
def turnPerm (D : UnorientedDiagram) : Equiv.Perm (Fin D.numCrossings × Fin 4) where
  toFun := D.turn
  invFun := D.prevSlot
  left_inv := D.prevSlot_turn
  right_inv := D.turn_prevSlot

/-- The combinatorial map of a code: its slots, with the quarter turn counterclockwise at the
crossings and the edges. -/
def codeMap (D : UnorientedDiagram) : CombinatorialMap where
  H := Fin D.numCrossings × Fin 4
  rot := turnPerm D
  opp := D.edge
  opp_opp := D.edge_edge
  opp_ne := D.edge_ne

/-- **The face steps agree**: that of a code is that of its combinatorial map with the turn
clockwise. -/
theorem facePerm_clockwise (D : UnorientedDiagram) :
    ({ codeMap D with rot := (turnPerm D).symm } : CombinatorialMap).facePerm = D.facePerm :=
  Equiv.ext fun _ => rfl

/-- The face steps of a code and of its combinatorial map are inverse to each other, up to passing
from a slot to the other end of its edge. -/
theorem facePerm_codeMap (D : UnorientedDiagram) :
    (codeMap D).facePerm = D.edge * D.facePerm⁻¹ * D.edge⁻¹ := by
  refine Equiv.ext fun x => ?_
  have h : D.edge⁻¹ x = D.edge x := (Equiv.symm_apply_eq D.edge).2 (D.edge_edge x).symm
  show D.prevSlot (D.edge x) = D.edge (D.facePerm.symm (D.edge⁻¹ x))
  rw [h, ← D.edge_edge (D.prevSlot (D.edge x))]
  refine congrArg D.edge ((Equiv.eq_symm_apply _).2 ?_)
  rw [D.facePerm_apply, D.edge_edge, D.turn_prevSlot]

/-- **The faces agree**: two slots have the same face on their right exactly when the other ends of
their edges have the same face on their left. -/
theorem sameCycle_facePerm_codeMap_iff (D : UnorientedDiagram) (x y : Fin D.numCrossings × Fin 4) :
    (codeMap D).facePerm.SameCycle (D.edge x) (D.edge y) ↔ D.facePerm.SameCycle x y := by
  have h (z : Fin D.numCrossings × Fin 4) : D.edge⁻¹ (D.edge z) = z := D.edge.symm_apply_apply z
  have key : (D.edge * D.facePerm⁻¹ * D.edge⁻¹).SameCycle (D.edge x) (D.edge y) ↔
      D.facePerm.SameCycle x y := by
    rw [Equiv.Perm.sameCycle_conj, Equiv.Perm.sameCycle_inv, h, h]
  exact facePerm_codeMap D ▸ key

end Published3.Links.CodeFaceWalk
