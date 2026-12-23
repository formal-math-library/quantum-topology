/-
Colourings of the halves of the segments of a drawn diagram by sets of letters.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Colourings of the strands of a diagram

Every segment of a drawn diagram has a first and a second half, which meet at its crossing if it has
one.  The halves carry sets of letters that change only at crossings.

## Main definitions

* `GlFoam.DrawnDiagram.halfTail`, `GlFoam.DrawnDiagram.halfHead`: the ends of a half `(e, b)`, the
  first half of the segment `e` for `b = false` and the second one for `b = true`.
* `GlFoam.DrawnDiagram.nextHalf`: the half after a half.
* `GlFoam.DrawnDiagram.IsStrandColouring`: a colouring of the halves of the segments.
-/

namespace GlFoam

open Set

namespace DrawnDiagram

variable (D : DrawnDiagram) {N : ℕ}

/-- The direction of a segment. -/
def dir (e : Fin D.numEdges) : ℝ × ℝ := D.head e - D.tail e

/-- A segment has a direction. -/
theorem dir_ne_zero (e : Fin D.numEdges) : D.dir e ≠ 0 := sub_ne_zero.2 (D.tail_ne_head e).symm

/-- The point of a crossing. -/
noncomputable def crossingPoint (c : Fin D.numCrossings) : ℝ × ℝ := (D.crosses c).2.choose

/-- The point of a crossing lies inside both segments. -/
theorem crossingPoint_mem (c : Fin D.numCrossings) :
    D.crossingPoint c ∈ openSegment ℝ (D.tail (D.overEdge c)) (D.head (D.overEdge c)) ∩
      openSegment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c)) :=
  (D.crosses c).2.choose_spec

open Classical in
/-- The point at which the two halves of a segment meet: its crossing, or its midpoint. -/
noncomputable def cut (e : Fin D.numEdges) : ℝ × ℝ :=
  if h : ∃ c, D.overEdge c = e ∨ D.underEdge c = e then D.crossingPoint h.choose
  else AffineMap.lineMap (D.tail e) (D.head e) (1 / 2 : ℝ)

/-- On both segments of a crossing the halves meet at the crossing. -/
theorem cut_eq (c : Fin D.numCrossings) :
    D.cut (D.overEdge c) = D.crossingPoint c ∧ D.cut (D.underEdge c) = D.crossingPoint c := by
  have key : ∀ e, (D.overEdge c = e ∨ D.underEdge c = e) → D.cut e = D.crossingPoint c := by
    intro e he
    have hex : ∃ c, D.overEdge c = e ∨ D.underEdge c = e := ⟨c, he⟩
    rw [cut, dif_pos hex]
    congr 1
    have inj := D.crossing_injective
    rcases hex.choose_spec with h1 | h1 <;> rcases he with h2 | h2
    · exact Sum.inl_injective (inj (a₁ := .inl _) (a₂ := .inl c) (h1.trans h2.symm))
    · exact absurd (inj (a₁ := .inl _) (a₂ := .inr c) (h1.trans h2.symm)) (by simp)
    · exact absurd (inj (a₁ := .inr _) (a₂ := .inl c) (h1.trans h2.symm)) (by simp)
    · exact Sum.inr_injective (inj (a₁ := .inr _) (a₂ := .inr c) (h1.trans h2.symm))
  exact ⟨key _ (.inl rfl), key _ (.inr rfl)⟩

/-- The halves of a segment meet inside it. -/
theorem exists_cut_eq (e : Fin D.numEdges) :
    ∃ s ∈ Ioo (0 : ℝ) 1, D.cut e = AffineMap.lineMap (D.tail e) (D.head e) s := by
  by_cases hex : ∃ c, D.overEdge c = e ∨ D.underEdge c = e
  · obtain ⟨c, hc⟩ := hex
    have h := D.crossingPoint_mem c
    simp only [openSegment_eq_image_lineMap] at h
    rcases hc with rfl | rfl
    · obtain ⟨s, hs, he⟩ := h.1
      exact ⟨s, hs, (D.cut_eq c).1.trans he.symm⟩
    · obtain ⟨s, hs, he⟩ := h.2
      exact ⟨s, hs, (D.cut_eq c).2.trans he.symm⟩
  · exact ⟨1 / 2, by norm_num, by rw [cut, dif_neg hex]⟩

/-- The point at which a half of a segment starts. -/
noncomputable def halfTail (x : Fin D.numEdges × Bool) : ℝ × ℝ :=
  if x.2 then D.cut x.1 else D.tail x.1

/-- The point at which a half of a segment ends. -/
noncomputable def halfHead (x : Fin D.numEdges × Bool) : ℝ × ℝ :=
  if x.2 then D.head x.1 else D.cut x.1

/-- The half after a half of a segment. -/
noncomputable def nextHalf (x : Fin D.numEdges × Bool) : Fin D.numEdges × Bool :=
  if x.2 then (D.succEdge x.1, false) else (x.1, true)

/-- A colouring of the halves of the segments by sets of letters, `(e, false)` being the first and
`(e, true)` the second half of `e`: a half carries as many letters as the colour of the segment, and
the letters change only where a segment passes a crossing. -/
structure IsStrandColouring (χ : Fin D.numEdges × Bool → Finset (Fin N)) : Prop where
  card x : (χ x).card = D.colour x.1
  plain e : D.IsPlain e → χ (e, true) = χ (e, false)
  follow e : χ (D.succEdge e, false) = χ (e, true)

end DrawnDiagram

end GlFoam
