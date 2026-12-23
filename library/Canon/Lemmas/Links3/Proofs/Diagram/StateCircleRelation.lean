import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Published3.Diagram.SameStateCircle

/-!
# Lying on one circle of a state in the two codes of link diagrams

For a set `B` of crossings `Canon.UnorientedDiagram.stateSetoid B` relates two slots that lie on one
circle when the crossings in `B` get the `B`-smoothing and the others the `A`-smoothing.  The
official relation `Published3.sameStateCircle` is about the darts of a code `Diagram.PD` and takes
the smoothings as a function on the crossings.  The two relations agree.

## Main results

* `Published3.Links.StateCircleRelation.sameStateCircle_ofUnoriented`: they agree on every planar
  code `Canon.UnorientedDiagram`, read as an official code.
* `Published3.Links.StateCircleRelation.stateSetoid_toUnoriented`: they agree on every official
  code, read with the over strands on the odd slots.
-/

namespace Published3.Links.StateCircleRelation

open Diagram Diagram.PD

/-- **Planar codes**: two slots of a planar code `Canon.UnorientedDiagram` lie on one circle of a
state exactly when the two ends of strands do in the official code. -/
theorem sameStateCircle_ofUnoriented (D : Canon.UnorientedDiagram) (h : D.IsPlanar)
    (s : (ofUnoriented D h).State) (x y : Fin D.numCrossings × Fin 4) :
    sameStateCircle (ofUnoriented D h) s x y ↔ D.stateSetoid (trueSet s) x y :=
  ((ofUnoriented D h).circleRel_iff_circleSetoid s x y).trans <|
    (mem_closureUnder_smoothPartner_iff D h s x y).symm.trans <|
      Canon.mem_closureUnder_iff D.edge.injective (D.smoothPartner_involutive _).injective

/-- A bijection that carries two maps to two others carries the relation that they generate. -/
theorem generatedSetoid_iff_circleSetoid {α β : Type*} (e : α ≃ β) {f g : α → α} {f' g' : β → β}
    (hf : ∀ x, e (f x) = f' (e x)) (hg : ∀ x, e (g x) = g' (e x)) (x y : α) :
    Canon.generatedSetoid f g x y ↔ StateCircles.circleSetoid f' g' (e x) (e y) := by
  have h1 : Canon.generatedSetoid f g ≤ (StateCircles.circleSetoid f' g').comap e := by
    refine Setoid.eqvGen_le ?_
    rintro a b (rfl | rfl)
    exacts [.rel _ _ (Or.inl (hf a)), .rel _ _ (Or.inr (hg a))]
  have h2 : StateCircles.circleSetoid f' g' ≤ (Canon.generatedSetoid f g).comap e.symm :=
    Setoid.eqvGen_le fun a b h => .rel _ _ <| h.imp
      (fun h => e.injective (by simp [h, hf])) fun h => e.injective (by simp [h, hg])
  exact ⟨fun h => h1 h, fun h => by simpa [Setoid.comap_rel] using h2 h⟩

variable (P : PD) (s : P.State)

/-- The slot names carry the arcs that replace the crossings to the official ones. -/
theorem slotMap_smoothPartner (x : P.Dart) :
    P.slotMap (P.toUnoriented.smoothPartner (trueSet s) x) = P.smooth s (P.slotMap x) := by
  obtain ⟨c, i⟩ := x
  have key : ∀ (b : Bool) (i u : Fin 4),
      (if b = true then (![3, 2, 1, 0] : Fin 4 → Fin 4) i else ![1, 0, 3, 2] i) + u =
        if decide (i = 1 ∨ i = 3) = b then i + u + 1 else i + u - 1 := by decide
  have hm : c ∈ trueSet s ↔ s c = true := by simp [trueSet]
  refine Eq.trans ?_ (P.smooth_apply s c (i + P.slotShift c)).symm
  refine Prod.ext rfl ((congrArg (· + P.slotShift c) (if_congr hm rfl rfl)).trans
    ((key (s c) i (P.slotShift c)).trans ?_))
  exact if_congr (Eq.congr ((P.isOver_slotMap (c, i)).symm.trans (P.isOver_eq _ _)) rfl) rfl rfl

/-- **Official codes**: two ends of strands of an official code lie on one circle of a state exactly
when the two slots do in the code with the over strands on the odd slots. -/
theorem stateSetoid_toUnoriented (x y : P.Dart) :
    P.toUnoriented.stateSetoid (trueSet s) x y ↔
      sameStateCircle P s (P.slotMap x) (P.slotMap y) :=
  (generatedSetoid_iff_circleSetoid P.slotMap P.slotMap_edge_toUnoriented
    (slotMap_smoothPartner P s) x y).trans (P.circleRel_iff_circleSetoid s _ _).symm

end Published3.Links.StateCircleRelation
