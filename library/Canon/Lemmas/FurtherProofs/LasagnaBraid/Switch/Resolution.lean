/-
Resolutions and degrees of switched diagrams.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch.Agree
import Canon.LinkPoly.FoamEvaluation.Complex

/-!
# Resolutions of switched diagrams

The two strands of a crossing seen from below do not change when it is switched, so a switched
diagram has the same states and the same resolutions as the diagram.  Its degrees differ at the
switched crossings, and a step of the differential there runs backwards.

## Main definitions

* `FurtherProofs.LasagnaBraid.switchState`: the states of a switched diagram.

## Main results

* `FurtherProofs.LasagnaBraid.resolution_switchAt`: the resolutions are equal.
* `FurtherProofs.LasagnaBraid.stateDegree_switchAt`: the degrees.
-/

noncomputable section

open GlFoam FoamCat

namespace FurtherProofs.LasagnaBraid

variable {D D' : DrawnDiagram}

/-- Switching keeps the strands seen from below. -/
theorem strands_switchAt (P : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    (switchAt D P).leftStrand c = D.leftStrand c ∧
      (switchAt D P).rightStrand c = D.rightStrand c := by
  have hpos := isPositive_switchAt P c
  rcases D.strands c with ⟨h, hl, hr⟩ | ⟨h, hl, hr⟩ <;> by_cases hc : c ∈ P <;>
    simp only [hc, if_true, if_false, h, not_true_eq_false, not_false_eq_true] at hpos <;>
    rw [hl, hr] <;> rcases (switchAt D P).strands c with ⟨h', hl', hr'⟩ | ⟨h', hl', hr'⟩
  all_goals first
    | exact absurd (hpos.2 trivial) h'
    | exact absurd (hpos.1 h') (fun e => e)
    | exact ⟨hl'.trans (switchAt_of_mem hc).1, hr'.trans (switchAt_of_mem hc).2⟩
    | exact ⟨hl'.trans (switchAt_of_mem hc).2, hr'.trans (switchAt_of_mem hc).1⟩
    | exact ⟨hl'.trans (switchAt_of_notMem hc).1, hr'.trans (switchAt_of_notMem hc).2⟩
    | exact ⟨hl'.trans (switchAt_of_notMem hc).2, hr'.trans (switchAt_of_notMem hc).1⟩

/-- Switching keeps the colours seen from below. -/
theorem colours_switchAt (P : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    (switchAt D P).leftColour c = D.leftColour c ∧
      (switchAt D P).rightColour c = D.rightColour c :=
  ⟨congrArg D.colour (strands_switchAt P c).1, congrArg D.colour (strands_switchAt P c).2⟩

variable (D) in
/-- The states of a switched diagram are those of the diagram, choice by choice. -/
def switchState (P : Finset (Fin D.numCrossings)) : D.State ≃ (switchAt D P).State :=
  Equiv.piCongrRight fun c => finCongr
    (by rw [(colours_switchAt P c).1, (colours_switchAt P c).2])

/-- The choices of a state of a switched diagram. -/
@[simp]
theorem switchState_apply (P : Finset (Fin D.numCrossings)) (r : D.State)
    (c : Fin D.numCrossings) : (switchState D P r c : ℕ) = r c := rfl

/-- The choices of a state read in the diagram. -/
@[simp]
theorem switchState_symm_apply (P : Finset (Fin D.numCrossings)) (r : (switchAt D P).State)
    (c : Fin D.numCrossings) : ((switchState D P).symm r c : ℕ) = r c := rfl

/-- Switching keeps the nodes of the ladders. -/
theorem node_switchAt (P : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    (switchAt D P).node c = D.node c := by
  show ladderNode (D.tail ((switchAt D P).leftStrand c)) (D.tail ((switchAt D P).rightStrand c))
    (D.head ((switchAt D P).leftStrand c)) (D.head ((switchAt D P).rightStrand c)) = D.node c
  rw [(strands_switchAt P c).1, (strands_switchAt P c).2]
  rfl

/-- The pieces of a resolution of a switched diagram have the thicknesses of the diagram. -/
theorem pieceThickness_switchAt (P : Finset (Fin D.numCrossings)) (r : D.State) (x : D.Piece) :
    (switchAt D P).pieceThickness (switchState D P r) x = D.pieceThickness r x := by
  classical
  rcases x with e | ⟨c, i⟩
  · exact if_congr (isPlain_switchAt P e) rfl rfl
  · show ladderLabel ((switchAt D P).leftColour c) ((switchAt D P).rightColour c)
      ((switchAt D P).rightColour c - (switchAt D P).leftColour c + (r c : ℕ)) i =
        ladderLabel (D.leftColour c) (D.rightColour c) (D.rung r c) i
    rw [(colours_switchAt P c).1, (colours_switchAt P c).2]
    rfl

/-- The pieces of a resolution of a switched diagram start where those of the diagram do. -/
theorem pieceTail_switchAt (P : Finset (Fin D.numCrossings)) (x : D.Piece) :
    (switchAt D P).pieceTail x = D.pieceTail x := by
  rcases x with e | ⟨c, i⟩
  · have h₁ : (switchAt D P).pieceTail (Sum.inl e) = D.tail e := rfl
    have h₂ : D.pieceTail (Sum.inl e) = D.tail e := rfl
    exact h₁.trans h₂.symm
  · have h₁ : (switchAt D P).pieceTail (Sum.inr (c, i)) =
        (switchAt D P).node c (ladderSource i) := rfl
    have h₂ : D.pieceTail (Sum.inr (c, i)) = D.node c (ladderSource i) := rfl
    exact h₁.trans ((congrFun (node_switchAt P c) (ladderSource i)).trans h₂.symm)

/-- The pieces of a resolution of a switched diagram end where those of the diagram do. -/
theorem pieceHead_switchAt (P : Finset (Fin D.numCrossings)) (x : D.Piece) :
    (switchAt D P).pieceHead x = D.pieceHead x := by
  rcases x with e | ⟨c, i⟩
  · have h₁ : (switchAt D P).pieceHead (Sum.inl e) = D.head e := rfl
    have h₂ : D.pieceHead (Sum.inl e) = D.head e := rfl
    exact h₁.trans h₂.symm
  · have h₁ : (switchAt D P).pieceHead (Sum.inr (c, i)) =
        (switchAt D P).node c (ladderTarget i) := rfl
    have h₂ : D.pieceHead (Sum.inr (c, i)) = D.node c (ladderTarget i) := rfl
    exact h₁.trans ((congrFun (node_switchAt P c) (ladderTarget i)).trans h₂.symm)

/-- Webs with the same segments in the same order are equal. -/
theorem planeWeb_ext {V W : PlaneWeb} (h : V.numEdges = W.numEdges)
    (ht : ∀ i, V.tail i = W.tail (Fin.cast h i)) (hh : ∀ i, V.head i = W.head (Fin.cast h i))
    (hk : ∀ i, V.thickness i = W.thickness (Fin.cast h i)) : V = W := by
  obtain ⟨a, t, hd, k, _, _, _, _, _⟩ := V
  obtain ⟨b, t', hd', k', _, _, _, _, _⟩ := W
  obtain rfl : a = b := h
  obtain rfl : t = t' := funext ht
  obtain rfl : hd = hd' := funext hh
  obtain rfl : k = k' := funext hk
  rfl

/-- A switched diagram has the resolutions of the diagram. -/
theorem resolution_switchAt (P : Finset (Fin D.numCrossings)) (r : D.State) :
    (switchAt D P).resolution (switchState D P r) = D.resolution r := by
  classical
  have key : ∀ (s t : Finset (Fin (D.numEdges + D.numCrossings * 8))) (h : s = t) (i : Fin s.card),
      s.orderEmbOfFin rfl i = t.orderEmbOfFin rfl (Fin.cast (congrArg Finset.card h) i) := by
    rintro s t rfl i
    rfl
  have hp : (switchAt D P).present (switchState D P r) = D.present r :=
    Finset.filter_congr fun k _ => by
      exact not_congr (Iff.of_eq (congrArg (fun n => n = 0)
        (pieceThickness_switchAt P r (D.pieceNumber.symm k))))
  have hat : ∀ i, (switchAt D P).pieceAt (switchState D P r) i =
      D.pieceAt r (Fin.cast (congrArg Finset.card hp) i) :=
    fun i => congrArg D.pieceNumber.symm (key _ _ hp i)
  refine planeWeb_ext (congrArg Finset.card hp) (fun i => ?_) (fun i => ?_) fun i => ?_
  · exact (pieceTail_switchAt P _).trans (congrArg D.pieceTail (hat i))
  · exact (pieceHead_switchAt P _).trans (congrArg D.pieceHead (hat i))
  · exact (pieceThickness_switchAt P r _).trans (congrArg (D.pieceThickness r) (hat i))

/-- The degree of a state rises, on switching, by twice its choices weighted by the old signs of
the switched crossings. -/
theorem stateDegree_switchAt (P : Finset (Fin D.numCrossings)) (r : D.State) :
    (switchAt D P).stateDegree (switchState D P r) =
      D.stateDegree r + 2 * ∑ c ∈ P, D.crossingSign c * (r c : ℕ) := by
  have hsum : ∑ c, (switchAt D P).crossingSign c * (switchState D P r c : ℕ) =
      ∑ c : Fin D.numCrossings,
        (D.crossingSign c * (r c : ℕ) -
          2 * if c ∈ P then D.crossingSign c * (r c : ℕ) else 0) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [crossingSign_switchAt P c, switchState_apply P r c]
    split_ifs <;> ring
  show -∑ c, _ = -∑ c, _ + _
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  ring

/-- A step of a switched diagram at a switched crossing is a step of the diagram backwards. -/
theorem isStepAt_switchAt (P : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings)
    (r r' : D.State) :
    (switchAt D P).IsStepAt c (switchState D P r) (switchState D P r') ↔
      if c ∈ P then D.IsStepAt c r' r else D.IsStepAt c r r' := by
  classical
  have hother : (∀ d, d ≠ c → switchState D P r' d = switchState D P r d) ↔
      ∀ d : Fin D.numCrossings, d ≠ c → r' d = r d :=
    forall₂_congr fun d _ => ⟨fun h => Fin.ext (congrArg Fin.val h :), fun h =>
      Fin.ext (congrArg Fin.val h :)⟩
  refine (and_congr hother Iff.rfl).trans ?_
  simp only [DrawnDiagram.IsStepAt, switchState_apply, isPositive_switchAt P c]
  by_cases hc : c ∈ P <;> by_cases hD : D.IsPositive c <;>
    simp only [hc, hD, if_true, if_false, not_true_eq_false, not_false_eq_true] <;>
    exact and_congr_left' (forall₂_congr fun _ _ => eq_comm)

/-- The choices inside a disc are those of the diagram. -/
theorem innerState_switchAt (P : Finset (Fin D.numCrossings)) (m : ℕ) (r : D.State) (i : ℕ) :
    innerState (switchAt D P) m (switchState D P r) i = innerState D m r i := rfl

/-- States agree outside a disc after switching exactly if they did. -/
theorem sameOuter_switchAt (P : Finset (Fin D.numCrossings)) (P' : Finset (Fin D'.numCrossings))
    (m : ℕ) (r : D.State) (r' : D'.State) :
    SameOuter (switchAt D P) (switchAt D' P') m (switchState D P r) (switchState D' P' r') ↔
      SameOuter D D' m r r' := Iff.rfl

end FurtherProofs.LasagnaBraid

end
