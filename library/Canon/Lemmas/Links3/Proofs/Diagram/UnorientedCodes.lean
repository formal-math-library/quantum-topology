import Canon.Bridge.Proofs.Diagram.SlotCode
import Canon.Lemmas.Diagram.Adequate
import Canon.Other.Proofs.Lemmas.Knot.SwitchSet

/-!
# Mirror images and adequacy of the two codes of link diagrams

The codes `Canon.UnorientedDiagram` fix the over strands on the odd slots, so their mirror image
turns the slots at every crossing by one; the official codes `Diagram.PD` carry labels over and
under, and their mirror image exchanges the labels.  `Diagram.PD.toUnoriented` and
`Diagram.PD.ofUnoriented` translate between the official codes and the planar ones among the
others.  Both translations carry one mirror image to the other, up to the names of the crossings
and slots, and adequate codes to adequate codes.

## Main results

* `Published3.Links.UnorientedDiagram.isIso_toUnoriented_mirror`, `iso_ofUnoriented_mirror`: the
  mirror images agree.
* `Published3.Links.UnorientedDiagram.isAdequate_ofUnoriented_iff`, `isAdequate_toUnoriented_iff`:
  the adequate diagrams agree.
-/

namespace Published3.Links.UnorientedDiagram

open Diagram.PD

/-- **The mirror images agree**: the official mirror image, read with the over strands on the odd
slots, is the mirror image of the code read in the same way, up to half turns at some crossings. -/
theorem isIso_toUnoriented_mirror (P : Diagram.PD) :
    P.mirror.toUnoriented.IsIso P.toUnoriented.mirror := by
  let φ : Fin P.numCrossings × Fin 4 → Fin P.numCrossings × Fin 4 :=
    fun x => (x.1, x.2 + if !P.oddOver x.1 then 2 else 0)
  let R := P.toUnoriented.rotateSlots fun _ => 1
  have hφ : ∀ x, P.slotMap (R (φ x)) = P.mirror.slotMap x := fun x => by
    have key : ∀ (b : Bool) (s : Fin 4), (s + (if !b then 2 else 0) + 1 + (if b then 0 else 1) :
        Fin 4) = s + if !b then 0 else 1 := by decide
    exact Prod.ext rfl (key (P.oddOver x.1) x.2)
  refine ⟨rfl, Equiv.refl _, fun c => !P.oddOver c, fun x => ?_⟩
  refine R.injective (P.slotMap.injective ?_)
  have h₁ : P.slotMap (R (φ (P.mirror.toUnoriented.edge x))) = P.edge (P.mirror.slotMap x) :=
    (hφ _).trans (P.mirror.slotMap_edge_toUnoriented x)
  have h₂ : P.slotMap (R (P.toUnoriented.mirror.edge (φ x))) = P.edge (P.slotMap (R (φ x))) :=
    (congrArg P.slotMap (R.apply_symm_apply _)).trans (P.slotMap_edge_toUnoriented _)
  exact h₁.trans ((congrArg P.edge (hφ x)).symm.trans h₂.symm)

/-- The mirror image of a planar code is planar. -/
theorem isPlanar_mirror {D : Canon.UnorientedDiagram} (h : D.IsPlanar) : D.mirror.IsPlanar :=
  h.rotate _

/-- **The mirror images agree**: the mirror image of a planar code, read as an official code, is
the official mirror image up to the names of the crossings and slots. -/
theorem iso_ofUnoriented_mirror {D : Canon.UnorientedDiagram} (h : D.IsPlanar) :
    (ofUnoriented D.mirror (isPlanar_mirror h)).Iso (ofUnoriented D h).mirror := by
  refine ⟨rfl, Equiv.refl _, fun _ => 1, fun c i => ?_, fun c i => ?_⟩
  · exact ((D.rotateSlots fun _ => 1).apply_symm_apply _).symm
  · have key : ∀ i : ZMod 4, (!(decide (i + 1 = 1 ∨ i + 1 = 3) == true)) =
        (decide (i = 1 ∨ i = 3) == true) := by decide
    exact key i

/-- **Adequate diagrams agree**: a planar code is adequate exactly when the official code read
from it is. -/
theorem isAdequate_ofUnoriented_iff {D : Canon.UnorientedDiagram} (h : D.IsPlanar) :
    (ofUnoriented D h).IsAdequate ↔ D.IsAdequate :=
  and_congr (isAAdequate_ofUnoriented_iff D h) (isBAdequate_ofUnoriented_iff D h)

/-- Codes that differ by the names of the crossings and slots are adequate together. -/
theorem isAdequate_iff_of_iso {P Q : Diagram.PD} (h : P.Iso Q) : P.IsAdequate ↔ Q.IsAdequate := by
  obtain ⟨e, r, hv⟩ := (iso_iff P Q).1 h
  have key : ∀ (b : Bool) (c : P.Crossing),
      P.numCircles (Function.update (fun _ => b) c (!b)) + 1 = P.numCircles (fun _ => b) ↔
        Q.numCircles (Function.update (fun _ => b) (e c) (!b)) + 1 = Q.numCircles fun _ => b := by
    intro b c
    rw [← hv.numCircles_eq, ← hv.numCircles_eq]
    exact iff_of_eq (congrArg (fun s => P.numCircles s + 1 = _)
      (Function.update_comp_eq_of_injective (fun _ => b) e.injective c (!b)).symm)
  unfold IsAdequate
  rw [isAAdequate_iff_numCircles, isAAdequate_iff_numCircles, isBAdequate_iff_numCircles,
    isBAdequate_iff_numCircles]
  exact and_congr (e.forall_congr fun {c} => key false c) (e.forall_congr fun {c} => key true c)

/-- **Adequate diagrams agree**: an official code is adequate exactly when the code read from it,
with the over strands on the odd slots, is. -/
theorem isAdequate_toUnoriented_iff (P : Diagram.PD) :
    P.toUnoriented.IsAdequate ↔ P.IsAdequate :=
  (isAdequate_ofUnoriented_iff P.isPlanar_toUnoriented).symm.trans
    (isAdequate_iff_of_iso (iso_ofUnoriented_toUnoriented P))

end Published3.Links.UnorientedDiagram
