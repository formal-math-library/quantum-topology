/-
The upper faces on the two sides of a strand.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips

/-!
# The upper faces beside a strand

A strand runs from one undercrossing straight over the crossings on its way to the next
undercrossing.  The two upper faces beside it are those of the edges at the gap where it starts,
and, exchanged, those of the edges at the gap where it ends.

## Main results

* `FurtherTheory.upperFace_upperPartner`
-/

noncomputable section

open Equiv Equiv.Perm Canon Canon.UnorientedDiagram
open SkeinStructure.Guts.StateMap
open SkeinStructure.StateSurface (acrossBand)

namespace FurtherTheory

variable {D : Canon.UnorientedDiagram}

/-- The node on the left of the strand that leaves a crossing by a slot. -/
def slotNode (D : Canon.UnorientedDiagram) (x : Fin D.numCrossings × Fin 4) :
    Quotient (SameCycle.setoid (facePerm D)) × D.Side :=
  (Quotient.mk _ x, D.side x)

/-- The upper face on the left of the strand that leaves a crossing by a slot. -/
def slotFace (D : Canon.UnorientedDiagram) (x : Fin D.numCrossings × Fin 4) :
    (upperGraph D).ConnectedComponent :=
  (upperGraph D).connectedComponentMk (slotNode D x)

/-- The upper face of an edge is that of its slot. -/
theorem upperFace_eq_slotFace (g : Slot D) : upperFace D g = slotFace D g.1 := rfl

/-- Across the band lies one upper face. -/
theorem slotFace_arcPartner (g : Slot D) : slotFace D (D.arcPartner true g.1) = slotFace D g.1 := by
  by_cases h : slotNode D (D.arcPartner true g.1) = slotNode D g.1
  · rw [slotFace, h, slotFace]
  · refine SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ?_)
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨h, Or.inr ⟨g, rfl, rfl⟩⟩

/-- Where no band is met the node goes on along the circle. -/
theorem slotFace_nextSlot {x : Fin D.numCrossings × Fin 4} (h : ¬D.FacesBand (D.nextSlot x)) :
    slotFace D (D.nextSlot x) = slotFace D x := by
  rw [slotFace, slotFace, slotNode, slotNode, side_nextSlot,
    show (Quotient.mk (SameCycle.setoid (facePerm D)) (D.nextSlot x)) = Quotient.mk _ x from
      Quotient.sound (by
        rw [← (facesBand_facePerm x).2.1 h]
        exact sameCycle_apply_left.2 .rfl)]

/-- The upper face on the right of the strand that starts at the gap after an edge is that of the
next edge. -/
theorem slotFace_edge_arcPartner (g : Slot D) :
    slotFace D (D.edge (D.arcPartner true g.1)) = upperFace D (faceWalk D g) := by
  have hn : D.nextSlot (D.edge (D.arcPartner true g.1)) = acrossBand g.1 := by
    rw [nextSlot_apply, D.edge_edge]
    obtain ⟨⟨c, s⟩, hs⟩ := g
    obtain rfl | rfl : s = 1 ∨ s = 3 := hs <;>
      simp [acrossBand, arcPartner_false_apply, arcPartner_true_apply]
  have hb : D.FacesBand (D.nextSlot (D.edge (D.arcPartner true g.1))) :=
    hn ▸ SkeinStructure.StateSurface.facesBand_acrossBand g.2
  have hf : facePerm D (D.edge (D.arcPartner true g.1)) = g.1 := by
    rw [(facesBand_facePerm _).2.2 hb, hn, SkeinStructure.StateSurface.acrossBand_acrossBand]
  have hnode : slotNode D (D.edge (D.arcPartner true g.1)) = slotNode D (faceWalk D g).1 := by
    refine Prod.ext (Quotient.sound ?_) ?_
    · have h : (facePerm D).SameCycle (D.edge (D.arcPartner true g.1))
          (facePerm D (D.edge (D.arcPartner true g.1))) := sameCycle_apply_right.2 .rfl
      rw [hf] at h
      exact h.trans ((sameCycle_faceWalk_iff _ _).1 (sameCycle_apply_right.2 .rfl))
    · show D.side _ = D.side _
      rw [side_faceWalk, ← hn, side_nextSlot]
  rw [slotFace, hnode]
  rfl

/-- The arcs of the two smoothings at the opposite slot, read at a slot. -/
theorem arcPartner_add_two (y : Fin D.numCrossings × Fin 4) :
    D.arcPartner true (y.1, y.2 + 2) = D.arcPartner false y ∧
      D.arcPartner false (y.1, y.2 + 2) = D.arcPartner true y := by
  obtain ⟨c, s⟩ := y
  fin_cases s <;> simp [arcPartner_false_apply, arcPartner_true_apply]

/-- **A strand keeps its upper faces.**  At its other end they are those of the edges there,
exchanged. -/
theorem upperFace_upperPartner (g : Slot D) :
    upperFace D (upperPartner D g) = upperFace D (faceWalk D g) ∧
      upperFace D (faceWalk D (upperPartner D g)) = upperFace D g := by
  -- the slot by which the strand goes on
  let ahead : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 := fun x =>
    ((D.arcPartner true x).1, (D.arcPartner true x).2 + 2)
  have hstraight : ∀ x, straight D x = D.arcPartner true (D.edge (ahead x)) := straight_apply
  obtain ⟨hend, hbefore⟩ :=
    LinkDiagram.returnTime_spec (straight D) D.FacesBand (overBand D g).2
  set k := LinkDiagram.returnTime (straight D) D.FacesBand (overBand D g).1
  have hstart : ahead (overBand D g).1 = D.arcPartner true g.1 := by
    obtain ⟨⟨c, s⟩, hs⟩ := g
    obtain rfl | rfl : s = 1 ∨ s = 3 := hs <;>
      simp [ahead, overBand, acrossBand, arcPartner_false_apply, arcPartner_true_apply]
  have key : ∀ j ≤ k, slotFace D (ahead ((⇑(straight D))^[j] (overBand D g).1)) = upperFace D g ∧
      slotFace D (D.edge (ahead ((⇑(straight D))^[j] (overBand D g).1))) =
        upperFace D (faceWalk D g) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Function.iterate_zero_apply, hstart]
      exact ⟨slotFace_arcPartner g, slotFace_edge_arcPartner g⟩
    | succ j ih =>
      intro hj
      obtain ⟨h₁, h₂⟩ := ih (by omega)
      have hno := hbefore j (by omega)
      rw [Function.iterate_succ_apply'] at hno ⊢
      set d := ahead ((⇑(straight D))^[j] (overBand D g).1)
      rw [hstraight] at hno ⊢
      have hy : D.FacesBand (D.edge d) := by
        by_contra h
        exact hno ((facesBand_bandPartner _).2 h)
      have hd : ahead (D.arcPartner true (D.edge d)) = ((D.edge d).1, (D.edge d).2 + 2) := by
        simp [ahead, D.arcPartner_arcPartner]
      rw [hd]
      have hy' := (facesBand_add_two (D.edge d)).2 hy
      have hd' := slotFace_arcPartner ⟨_, hy'⟩
      have hy'' := slotFace_arcPartner ⟨_, hy⟩
      constructor
      · rw [← hd', ← h₁, ← slotFace_nextSlot (x := d) (by
          rw [nextSlot_apply, facesBand_arcPartner, not_not]; exact hy), nextSlot_apply]
        exact congrArg _ (arcPartner_add_two _).1
      · rw [← h₂, ← hy'', ← slotFace_nextSlot (by
          rw [nextSlot_apply, D.edge_edge, facesBand_arcPartner, not_not]; exact hy'),
          nextSlot_apply, D.edge_edge]
        exact congrArg _ (arcPartner_add_two _).2
  obtain ⟨h₁, h₂⟩ := key k le_rfl
  set d := ahead ((⇑(straight D))^[k] (overBand D g).1)
  have hlast : D.arcPartner true (upperPartner D g).1 = D.edge d := by
    show D.arcPartner true ((⇑(straight D))^[k + 1] (overBand D g).1) = _
    rw [Function.iterate_succ_apply', hstraight, D.arcPartner_arcPartner]
  rw [← h₁, ← h₂]
  constructor
  · rw [← hlast, slotFace_arcPartner]
    rfl
  · rw [← slotFace_edge_arcPartner, hlast, D.edge_edge]

end FurtherTheory

end
