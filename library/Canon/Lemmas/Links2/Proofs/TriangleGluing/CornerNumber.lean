import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.CornerForm
import Canon.Published2.Triangulation.CornerNumber

/-!
# Corner numbers of a triangle gluing

The coordinates at the corners of a triangle gluing, `Canon.TriangleGluing.corner`, and the linear
forms `Canon.TriangleGluing.cornerForm` against the corner numbers
`Published2.Triangulation.cornerNumber` of the labelling of its sides. The forms are twice the
corner numbers, and the coordinates are the corner numbers rounded down. So the coordinates and the
corner numbers agree at every corner exactly for the balanced weights.

## Main results

* `Published2.Links.TriangleGluing.cornerForm_eq_two_mul_cornerNumber`
* `Published2.Links.TriangleGluing.corner_eq_floor_cornerNumber`
* `Published2.Links.TriangleGluing.corner_eq_cornerNumber_iff`
* `Published2.Links.TriangleGluing.forall_corner_eq_cornerNumber_iff`
-/

namespace Published2.Links.TriangleGluing

open Canon Canon.TriangleGluing Published2.Triangulation

variable {E F : Type*} (G : TriangleGluing E F) (x : E → ℤ) (h : F × Fin 3)

/-- The linear form of a corner of a triangle gluing is twice the corner number there, for all
integer weights on the edges. -/
theorem cornerForm_eq_two_mul_cornerNumber :
    (G.cornerForm h x : ℚ) = 2 * cornerNumber G.side x h.1 h.2 := by
  rw [cornerForm_apply, cornerNumber]
  ring

/-- The coordinate at a corner of a triangle gluing is the corner number there rounded down, for all
integer weights on the edges. -/
theorem corner_eq_floor_cornerNumber :
    G.corner x h = ⌊cornerNumber G.side x h.1 h.2⌋ :=
  (Rat.floor_intCast_div_natCast _ 2).symm

/-- The coordinate at a corner of a triangle gluing is the corner number there exactly if the
weights of the three sides of the face have an even sum. -/
theorem corner_eq_cornerNumber_iff :
    (G.corner x h : ℚ) = cornerNumber G.side x h.1 h.2 ↔
      Even (x (G.side h.1 0) + x (G.side h.1 1) + x (G.side h.1 2)) := by
  obtain ⟨f, n⟩ := h
  rw [cornerNumber, eq_div_iff two_ne_zero, corner]
  norm_cast
  rw [Int.even_iff]
  fin_cases n <;> simp [nextSide, prevSide] <;> omega

/-- The coordinates of an integer weight at the corners of a triangle gluing are its corner numbers
exactly if the weight is balanced. -/
theorem forall_corner_eq_cornerNumber_iff :
    (∀ h, (G.corner x h : ℚ) = cornerNumber G.side x h.1 h.2) ↔ G.IsBalanced x := by
  simp_rw [corner_eq_cornerNumber_iff]
  exact ⟨fun hx f => hx (f, 0), fun hx h => hx h.1⟩

end Published2.Links.TriangleGluing
