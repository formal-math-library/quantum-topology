/-
The passages of a virtual link diagram and the visits of its code.
-/
import Canon.Lemmas.Links3.Proofs.Diagram.VirtualCode
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Diagram

/-!
# The visits of the code of a virtual link diagram

A passage of an oriented virtual link diagram is a pair of a classical crossing and the answer to
"over?".  A visit of a code is a pair of a crossing and the answer to "does the strand run north
when the other one runs east?".  For the code of the diagram the two correspond, and one passage
follows another along the diagram exactly when the visits follow each other.

## Main definitions

* `Published3.Links.VirtualVisits.passage`: the passage of a visit.

## Main results

* `Published3.Links.VirtualVisits.joinedTo_passage_iff`: the successors correspond.
-/

open Diagram Reidemeister
open Published3.Links.VirtualCode

namespace Published3.Links.VirtualVisits

variable (X : Virtual.OrientedDiagram) {n : ℕ} (ν : Fin n ≃ X.ClassicalCrossing)

/-- The passage of a visit of the code: it is over exactly at the upper visit. -/
def passage (v : Fin n × Bool) : X.Passage :=
  (ν v.1, v.2 == (virtualCode X ν).upperVisit v.1)

/-- The passage over or under at a given crossing is that of the upper or of the lower visit. -/
theorem passage_beq (i : Fin n) (o : Bool) :
    passage X ν (i, o == (virtualCode X ν).upperVisit i) = (ν i, o) :=
  Prod.ext rfl (by cases o <;> cases h : (virtualCode X ν).upperVisit i <;> simp [passage, h])

/-- Different visits are different passages. -/
theorem passage_injective : Function.Injective (passage X ν) := fun v w h => by
  obtain ⟨i, b⟩ := v
  obtain ⟨j, b'⟩ := w
  obtain rfl : i = j := ν.injective (congrArg Prod.fst h)
  have h2 : (b == (virtualCode X ν).upperVisit i) = (b' == (virtualCode X ν).upperVisit i) :=
    congrArg Prod.snd h
  cases b <;> cases b' <;> cases h : (virtualCode X ν).upperVisit i <;> simp_all

/-- The strand of a passage arrives at the slot at which its visit enters. -/
theorem pdInDart_passage (v : Fin n × Bool) :
    pdInDart X.code X.orientation ((passage X ν v).1.1, (passage X ν v).2) =
      (classicalSlot X ν ((virtualCode X ν).visitIn v)).1 := by
  set d : X.code.Dart := (classicalSlot X ν ((virtualCode X ν).visitIn v)).1 with hd
  have hout : X.orientation.out d = false :=
    (X.code.out_slotDart X.orientation ((ν v.1).1, ((virtualCode X ν).visitIn v).2)).trans
      ((virtualCode X ν).isOutgoing_visitIn v)
  have hover : X.code.isOver d = (passage X ν v).2 :=
    (X.code.isOver_slotDart X.orientation ((ν v.1).1, ((virtualCode X ν).visitIn v).2)).trans <| by
      obtain ⟨c, b⟩ := v
      cases b <;> cases h : (virtualCode X ν).isPositive c <;>
        simp [passage, Canon.LinkDiagram.visitIn, Canon.LinkDiagram.inSlot,
          Canon.LinkDiagram.upperVisit, h]
  rw [← pdInDart_pdPassage X.code X.orientation d hout]
  exact congrArg _ (Prod.ext rfl hover.symm)

/-- The strand of a passage leaves at the slot at which its visit leaves. -/
theorem pdOutDart_passage (v : Fin n × Bool) :
    pdOutDart X.code X.orientation ((passage X ν v).1.1, (passage X ν v).2) =
      (classicalSlot X ν ((virtualCode X ν).visitOut v)).1 := by
  set d : X.code.Dart := (classicalSlot X ν ((virtualCode X ν).visitOut v)).1 with hd
  have hout : X.orientation.out d = true :=
    (X.code.out_slotDart X.orientation ((ν v.1).1, ((virtualCode X ν).visitOut v).2)).trans
      ((virtualCode X ν).isOutgoing_visitOut v)
  have hover : X.code.isOver d = (passage X ν v).2 :=
    (X.code.isOver_slotDart X.orientation ((ν v.1).1, ((virtualCode X ν).visitOut v).2)).trans <| by
      obtain ⟨c, b⟩ := v
      cases b <;> cases h : (virtualCode X ν).isPositive c <;>
        simp [passage, Canon.LinkDiagram.visitOut, Canon.LinkDiagram.outSlot,
          Canon.LinkDiagram.upperVisit, h]
  rw [← pdOutDart_pdPassage X.code X.orientation d hout]
  exact congrArg _ (Prod.ext rfl hover.symm)

/-- A passage is followed by another, virtual crossings being ignored, exactly when its visit is
followed by that of the other in the code. -/
theorem joinedTo_passage_iff (v w : Fin n × Bool) :
    X.JoinedTo (passage X ν v) (passage X ν w) ↔ (virtualCode X ν).visitPerm v = w := by
  have hout : X.code.straightened X.virtualCrossings
      (pdOutDart X.code X.orientation ((passage X ν v).1.1, (passage X ν v).2)) =
        (classicalSlot X ν ((virtualCode X ν).visitIn ((virtualCode X ν).visitPerm v))).1 :=
    (congrArg _ (pdOutDart_passage X ν v)).trans ((classicalSlot_edge_virtualCode X ν _).symm.trans
      (congrArg (fun x => (classicalSlot X ν x).1) ((virtualCode X ν).visitIn_visitPerm v).symm))
  refine (Iff.of_eq (congrArg₂ (· = ·) hout (pdInDart_passage X ν w))).trans
    ⟨fun h => ?_, fun h => by rw [h]⟩
  exact ((virtualCode X ν).slotVisit_visitIn _).symm.trans
    ((congrArg _ ((classicalSlot X ν).injective (Subtype.ext h))).trans
      ((virtualCode X ν).slotVisit_visitIn w))

end Published3.Links.VirtualVisits
