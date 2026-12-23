/-
Diagrams with some of their crossings switched.
-/
import Canon.Lemmas.FloerLinks.SameLink.Joined

/-!
# Switched diagrams

Two moving links with one shadow are drawn by one diagram, in which the crossings where they differ
in height are switched: the over and the under segment are exchanged.  The switched diagram has the
same segments and crossings, so the same states, and the sign of a switched crossing is reversed.

## Main definitions

* `FurtherProofs.LasagnaBraid.switchAt`: the switched diagram.
* `FurtherProofs.LasagnaBraid.switchedDrawing`: the drawing of a twin link by it.

## Main results

* `FurtherProofs.LasagnaBraid.switchAt_switchAt`, `switchAt_empty`: switching twice undoes it.
* `FurtherProofs.LasagnaBraid.crossingSign_switchAt`: the signs.
-/

noncomputable section

open GlFoam FoamCat
open scoped Manifold

namespace FurtherProofs.LasagnaBraid

variable {D : DrawnDiagram}

variable (D) in
/-- The segments over and under at a crossing of a diagram switched at `P`, as one map. -/
def switchSide (P : Finset (Fin D.numCrossings)) :
    Fin D.numCrossings ⊕ Fin D.numCrossings → Fin D.numCrossings ⊕ Fin D.numCrossings :=
  Sum.elim (fun c => if c ∈ P then .inr c else .inl c) fun c => if c ∈ P then .inl c else .inr c

/-- Switching the sides twice changes nothing. -/
theorem switchSide_switchSide (P : Finset (Fin D.numCrossings))
    (x : Fin D.numCrossings ⊕ Fin D.numCrossings) : switchSide D P (switchSide D P x) = x := by
  rcases x with c | c <;> by_cases h : c ∈ P <;> simp [switchSide, h]

/-- The corners of a switched crossing are those of the crossing. -/
theorem switch_corners (a b c d : ℝ × ℝ) :
    ({c, d, a, b} : Set (ℝ × ℝ)) = {a, b, c, d} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

variable (D) in
/-- The diagram `D` switched at the crossings of `P`. -/
def switchAt (P : Finset (Fin D.numCrossings)) : DrawnDiagram where
  numEdges := D.numEdges
  tail := D.tail
  head := D.head
  colour := D.colour
  colour_pos := D.colour_pos
  tail_ne_head := D.tail_ne_head
  existsUnique_next := D.existsUnique_next
  existsUnique_prev := D.existsUnique_prev
  colour_next := D.colour_next
  numCrossings := D.numCrossings
  overEdge c := if c ∈ P then D.underEdge c else D.overEdge c
  underEdge c := if c ∈ P then D.overEdge c else D.underEdge c
  crossing_injective := by
    have h : Sum.elim (fun c => if c ∈ P then D.underEdge c else D.overEdge c)
        (fun c => if c ∈ P then D.overEdge c else D.underEdge c) =
          Sum.elim D.overEdge D.underEdge ∘ switchSide D P := by
      funext x
      rcases x with c | c <;> by_cases hc : c ∈ P <;> simp [switchSide, hc]
    rw [h]
    exact D.crossing_injective.comp (Function.Involutive.injective (switchSide_switchSide P))
  crosses c := by
    by_cases hc : c ∈ P
    · simp only [hc, if_true]
      refine ⟨fun h => (D.crosses c).1 ?_, by rw [Set.inter_comm]; exact (D.crosses c).2⟩
      simp only [det2] at h ⊢
      linarith
    · simpa only [hc, if_false] using D.crosses c
  meet e e' hne h := D.meet e e' hne fun c => by
    have := h c
    by_cases hc : c ∈ P <;> simp only [hc, if_true, if_false] at this <;> tauto
  quad_edge c e h h' := by
    by_cases hc : c ∈ P
    · simp only [hc, if_true] at h h' ⊢
      rw [switch_corners]
      exact D.quad_edge c e h' h
    · simp only [hc, if_false] at h h' ⊢
      exact D.quad_edge c e h h'
  quad_quad c c' hne := by
    by_cases hc : c ∈ P <;> by_cases hc' : c' ∈ P <;>
      simp only [hc, hc', if_true, if_false, switch_corners (D.tail (D.overEdge c)),
        switch_corners (D.tail (D.overEdge c'))] <;>
      exact D.quad_quad c c' hne

/-- Switching twice undoes it. -/
theorem switchAt_switchAt (P : Finset (Fin D.numCrossings)) :
    switchAt (switchAt D P) P = D := by
  have h₁ : (fun c => if c ∈ P then (switchAt D P).underEdge c else (switchAt D P).overEdge c) =
      D.overEdge := funext fun c => by by_cases h : c ∈ P <;> simp [switchAt, h]
  have h₂ : (fun c => if c ∈ P then (switchAt D P).overEdge c else (switchAt D P).underEdge c) =
      D.underEdge := funext fun c => by by_cases h : c ∈ P <;> simp [switchAt, h]
  obtain ⟨⟩ := D
  simp only [switchAt] at h₁ h₂ ⊢
  congr

/-- Switching nothing changes nothing. -/
theorem switchAt_empty : switchAt D ∅ = D := by
  obtain ⟨⟩ := D
  simp [switchAt]

/-- The switched diagram of an uncoloured diagram is uncoloured. -/
theorem isUncoloured_switchAt (h : D.IsUncoloured) (P : Finset (Fin D.numCrossings)) :
    (switchAt D P).IsUncoloured := h

/-- Switched crossings are apart where the crossings were. -/
theorem crossingsApart_switchAt (h : CrossingsApart D) (P : Finset (Fin D.numCrossings)) :
    CrossingsApart (switchAt D P) := by
  have key : ∀ e, D.IsPlain e → (switchAt D P).IsPlain e :=
    fun e hp (c : Fin D.numCrossings) => by
    show (if c ∈ P then D.underEdge c else D.overEdge c) ≠ e ∧
      (if c ∈ P then D.overEdge c else D.underEdge c) ≠ e
    split_ifs
    exacts [(hp c).symm, hp c]
  exact fun e e' he => (h e e' he).imp (key e) (key e')

/-- A twin link drawn by the switched diagram of a drawing, with the same chart. -/
abbrev switchedDrawing {n : ℕ}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (a : FloerLinks.SameLink.Drawing L) (P : Finset (Fin a.diagram.numCrossings))
    (h : Draws (switchAt a.diagram P) L' a.chart) : FloerLinks.SameLink.Drawing L' :=
  ⟨switchAt a.diagram P, a.chart, isUncoloured_switchAt a.uncoloured P,
    crossingsApart_switchAt a.apart P, h⟩

/-- Switching reverses the sign of the switched crossings and keeps the others. -/
theorem crossingSign_switchAt (P : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    (switchAt D P).crossingSign c = if c ∈ P then -D.crossingSign c else D.crossingSign c := by
  have hne := (D.crosses c).1
  have hswap : ∀ u v : ℝ × ℝ, det2 v u = -det2 u v := fun u v => by simp only [det2]; ring
  have hpos : ∀ (E : DrawnDiagram) (e : Fin E.numCrossings), E.crossingSign e =
      if 0 < det2 (E.head (E.overEdge e) - E.tail (E.overEdge e))
        (E.head (E.underEdge e) - E.tail (E.underEdge e)) then 1 else -1 := fun E e => by
    by_cases h : E.IsPositive e
    · rw [if_pos (show 0 < det2 _ _ from h), DrawnDiagram.crossingSign, if_pos h]
    · rw [if_neg (show ¬(0 < det2 _ _) from h), DrawnDiagram.crossingSign, if_neg h]
  rw [hpos D c, hpos (switchAt D P) c]
  by_cases hc : c ∈ P
  · simp only [switchAt, hc, if_true]
    rw [hswap (D.head (D.overEdge c) - D.tail (D.overEdge c))]
    rcases lt_or_gt_of_ne hne with h | h <;> split_ifs <;> first | rfl | linarith
  · simp only [switchAt, hc, if_false]

end FurtherProofs.LasagnaBraid

end
