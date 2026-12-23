import Canon.Lemmas.Links3.Proofs.Knot.WirtingerGroup
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Wirtinger

/-!
# The Wirtinger relators of the visits of a knot diagram

The official presentation of the group of an oriented link diagram `(P, o)` has a generator for each
arc and a relator for each crossing. The Alexander module is computed in the proofs from a
presentation with a generator and a relator for each of the two visits of a crossing. Here each
visit is sent to the inverse of the arc at which it arrives. The relator of a visit that passes over
becomes trivial, that of a visit that passes under becomes a conjugate of the inverse of the
official relator of the crossing, and the two sets of relators have the same consequences.

## Main definitions

* `Published3.Links.WirtingerVisits.visitArcs`: a word in the visits, read in the arcs.

## Main results

* `Published3.Links.WirtingerVisits.visitArcs_visitRel_of_under`: the relator of a visit that passes
  under.
* `Published3.Links.WirtingerVisits.normalClosure_visitRel`: the consequences of the relators.
-/

namespace Published3.Links.WirtingerVisits

open Diagram Published3.Wirtinger Published3.Links.Wirtinger

variable {P : PD} (o : P.Orientation)

/-- A word in the visits of the crossings, read in the arcs of the diagram: each visit becomes the
inverse of the arc at which it arrives. -/
def visitArcs : FreeGroup (Fin (P.toLinkDiagram o).numCrossings × Bool) →* FreeGroup (Arc P) :=
  FreeGroup.lift fun v => (FreeGroup.of (indexArc o (.inl ((P.toLinkDiagram o).visitIn v))))⁻¹

/-- A visit becomes the inverse of the arc at which it arrives. -/
theorem visitArcs_of (v : Fin (P.toLinkDiagram o).numCrossings × Bool) :
    visitArcs o (FreeGroup.of v) =
      (FreeGroup.of (indexArc o (.inl ((P.toLinkDiagram o).visitIn v))))⁻¹ :=
  FreeGroup.lift_apply_of

/-- The visit that comes next becomes the inverse of the arc at which a visit leaves. -/
theorem visitArcs_of_visitPerm (v : Fin (P.toLinkDiagram o).numCrossings × Bool) :
    visitArcs o (FreeGroup.of ((P.toLinkDiagram o).visitPerm v)) =
      (FreeGroup.of (indexArc o (.inl ((P.toLinkDiagram o).visitOut v))))⁻¹ := by
  rw [visitArcs_of, Canon.LinkDiagram.visitIn_visitPerm]
  exact congrArg (fun a => (FreeGroup.of a)⁻¹) (indexArc_edge o _)

/-- A visit that passes over arrives and leaves at one arc, the arc through the slot `1`. -/
theorem indexArc_upperVisit (c : Fin (P.toLinkDiagram o).numCrossings) :
    indexArc o (.inl ((P.toLinkDiagram o).visitIn (c, (P.toLinkDiagram o).upperVisit c))) =
        indexArc o (.inl (c, 1)) ∧
      indexArc o (.inl ((P.toLinkDiagram o).visitOut (c, (P.toLinkDiagram o).upperVisit c))) =
        indexArc o (.inl (c, 1)) := by
  have h : indexArc o (.inl (c, 3)) = indexArc o (.inl (c, 1)) :=
    indexArc_opposite o (x := (c, 1)) (Or.inl rfl)
  cases hc : (P.toLinkDiagram o).isPositive c <;>
    simp only [Canon.LinkDiagram.visitIn, Canon.LinkDiagram.visitOut, Canon.LinkDiagram.inSlot,
      Canon.LinkDiagram.outSlot, Canon.LinkDiagram.upperVisit, hc]
  · exact ⟨rfl, h⟩
  · exact ⟨h, rfl⟩

/-- The relator of a visit that passes over is trivial in the arcs. -/
theorem visitArcs_visitRel_of_over (c : Fin (P.toLinkDiagram o).numCrossings) :
    visitArcs o ((P.toLinkDiagram o).visitRel (c, (P.toLinkDiagram o).upperVisit c)) = 1 := by
  rw [Canon.LinkDiagram.visitRel, Canon.LinkDiagram.visitWord, if_pos rfl, map_mul, map_inv,
    visitArcs_of, visitArcs_of_visitPerm, (indexArc_upperVisit o c).1, (indexArc_upperVisit o c).2,
    mul_inv_cancel]

/-- **Wirtinger relators.** The relator of a visit that passes under becomes a conjugate of the
inverse of the official relator of the crossing, which is given by the dart at which the visit
arrives. -/
theorem visitArcs_visitRel_of_under (c : Fin (P.toLinkDiagram o).numCrossings) :
    visitArcs o ((P.toLinkDiagram o).visitRel (c, (P.toLinkDiagram o).isPositive c)) =
      (FreeGroup.of (arcOf (P.slotDart o (c, 0))))⁻¹ * (relator o (P.slotDart o (c, 0)))⁻¹ *
        FreeGroup.of (arcOf (P.slotDart o (c, 0))) := by
  have hne : (P.toLinkDiagram o).isPositive c ≠ (P.toLinkDiagram o).upperVisit c := by
    simp [Canon.LinkDiagram.upperVisit]
  have hin : (P.toLinkDiagram o).visitIn (c, (P.toLinkDiagram o).isPositive c) = (c, 0) := by
    simp [Canon.LinkDiagram.visitIn, Canon.LinkDiagram.inSlot]
  have hout : (P.toLinkDiagram o).visitOut (c, (P.toLinkDiagram o).isPositive c) = (c, 2) := by
    simp [Canon.LinkDiagram.visitOut, Canon.LinkDiagram.outSlot]
  have h0 := visitArcs_of o (c, (P.toLinkDiagram o).isPositive c)
  have h2 := visitArcs_of_visitPerm o (c, (P.toLinkDiagram o).isPositive c)
  have h1 := visitArcs_of_visitPerm o (c, (P.toLinkDiagram o).upperVisit c)
  rw [hin, show indexArc o (.inl (c, 0)) = arcOf (P.slotDart o (c, 0)) from rfl] at h0
  rw [hout, ← (indexArc_slot o c).2] at h2
  rw [(indexArc_upperVisit o c).2, ← (indexArc_slot o c).1] at h1
  have hu : (c, !(P.toLinkDiagram o).isPositive c) = (c, (P.toLinkDiagram o).upperVisit c) := rfl
  have hs : P.sign o (P.slotDart o (c, 0)).1 = if P.isPositiveAt o c then 1 else -1 :=
    P.sign_eq_ite_isPositiveAt o c
  rw [Canon.LinkDiagram.visitRel, Canon.LinkDiagram.visitWord, if_neg hne, relator, hs, map_mul,
    map_inv, h0]
  simp only [hu]
  cases hc : P.isPositiveAt o c
  · rw [if_neg (by rw [P.toLinkDiagram_isPositive, hc]; decide), if_neg (by decide), map_mul,
      map_mul, map_inv, h1, h2]
    simp [mul_assoc]
  · rw [if_pos (by rw [P.toLinkDiagram_isPositive, hc]), if_pos rfl, map_mul, map_mul, map_inv,
      h1, h2]
    simp [mul_assoc]

/-- **The presented groups.** A word in the visits follows from the relators of the visits exactly
when the word in the arcs follows from the official relators of the crossings. -/
theorem normalClosure_visitRel :
    Subgroup.normalClosure (Set.range (P.toLinkDiagram o).visitRel) =
      (Subgroup.normalClosure (relators P o)).comap (visitArcs o) := by
  have h : (groupEquiv o).toMonoidHom.comp (P.toLinkDiagram o).visitGen =
      (PresentedGroup.mk (relators P o)).comp (visitArcs o) := FreeGroup.ext_hom _ _ fun v =>
    (congrArg (groupEquiv o) (Canon.LinkDiagram.visitGen_of _ v)).trans
      ((groupEquiv_arcGen o _).trans
        (congrArg (PresentedGroup.mk (relators P o)) (visitArcs_of o v)).symm)
  rw [← Canon.LinkDiagram.ker_visitGen]
  ext w
  rw [Subgroup.mem_comap, ← PresentedGroup.mk_eq_one_iff, MonoidHom.mem_ker]
  exact (EmbeddingLike.map_eq_one_iff (f := groupEquiv o)).symm.trans
    (Eq.congr_left (DFunLike.congr_fun h w))

end Published3.Links.WirtingerVisits
