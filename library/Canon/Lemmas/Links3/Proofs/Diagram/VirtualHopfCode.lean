import Canon.Lemmas.Links3.Proofs.Diagram.SmallCodes
import Canon.Lemmas.Links3.Proofs.Diagram.VirtualCode
import Canon.Published3.Virtual.VirtualHopfLink

/-!
# The code of the virtual Hopf link

The code `Canon.LinkDiagram.virtualHopfLink`, with one crossing at which two circles meet, is the
code of the official diagram `Published3.virtualHopfLink` with a positive classical crossing.

## Main results

* `Published3.Links.virtualCode_virtualHopfLink`
-/

namespace Published3.Links

/-- From each end of a strand at the classical crossing of the virtual Hopf link, the strand runs
through the virtual crossing to the opposite end. -/
theorem straightened_virtualHopfLink (s : Fin 4) :
    (virtualHopfLink 1).code.straightened (virtualHopfLink 1).virtualCrossings
        ((virtualHopfLink 1).code.slotDart (virtualHopfLink 1).orientation ((0 : Fin 2), s)) =
      (virtualHopfLink 1).code.slotDart (virtualHopfLink 1).orientation ((0 : Fin 2), s + 2) := by
  revert s
  decide +kernel

/-- The first crossing of the virtual Hopf link is its only classical crossing. -/
theorem classicalCrossing_virtualHopfLink (c : (virtualHopfLink 1).ClassicalCrossing) :
    c.1 = (0 : Fin 2) := by
  obtain ⟨c, hc⟩ := c
  change Fin 2 at c
  fin_cases c
  · rfl
  · exact Bool.noConfusion hc

/-- **The virtual Hopf link.** The diagram of the virtual Hopf link with a positive classical
crossing has the code of two circles that meet at one positive crossing. -/
theorem virtualCode_virtualHopfLink (ν : Fin 1 ≃ (virtualHopfLink 1).ClassicalCrossing) :
    VirtualCode.virtualCode (virtualHopfLink 1) ν = Canon.LinkDiagram.virtualHopfLink := by
  have hslot : ∀ x : Fin 1 × Fin 4, (VirtualCode.classicalSlot (virtualHopfLink 1) ν x).1 =
      (virtualHopfLink 1).code.slotDart (virtualHopfLink 1).orientation ((0 : Fin 2), x.2) :=
    fun x => by rw [← classicalCrossing_virtualHopfLink (ν x.1)]; rfl
  refine code_ext (n := 1) (by decide +kernel) (fun x => ?_) fun i => ?_
  · refine (VirtualCode.classicalSlot (virtualHopfLink 1) ν).injective (Subtype.ext ?_)
    refine (VirtualCode.classicalSlot_edge_virtualCode (virtualHopfLink 1) ν x).trans ?_
    rw [hslot, straightened_virtualHopfLink]
    exact (hslot (x.1, x.2 + 2)).symm
  · rw [classicalCrossing_virtualHopfLink]
    decide +kernel

end Published3.Links
