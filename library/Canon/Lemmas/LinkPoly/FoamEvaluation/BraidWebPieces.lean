/-
The pieces of the resolutions of a drawn braid closure and their ends.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidDrawingCode
import Canon.LinkPoly.FoamEvaluation.Resolution
import Mathlib.Tactic.FinCases

/-!
# The webs of a drawn braid closure

A resolution of the drawn closure of a braid word is the closure of a web with rows: in the row of
a letter it has either two smooth strands or a thick edge, and all other segments keep their
position.  The ends of its pieces are the points of the drawing and four points inside each
crossing; seen with both strands pointing up, the lower left corner of the ladder of a letter is
at the right position of the letter.

* `GlFoam.BraidDrawing.wide`: the letter gets the thick edge in a resolution.
* `GlFoam.BraidDrawing.tailPt`, `GlFoam.BraidDrawing.headPt`: the ends of the pieces.
* `GlFoam.BraidDrawing.existsUnique_tail`, `GlFoam.BraidDrawing.existsUnique_head`: at every point
  of the drawing one piece of thickness one starts and one ends.
-/

namespace GlFoam

namespace BraidDrawing

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The left position of a letter. -/
def lo (c : Fin w.length) : Fin m :=
  ⟨(w.get c).1.1, by have := (w.get c).1.isLt; omega⟩

/-- The right position of a letter. -/
def hi (c : Fin w.length) : Fin m :=
  ⟨(w.get c).1.1 + 1, by have := (w.get c).1.isLt; omega⟩

/-- The two positions of a letter differ. -/
theorem lo_ne_hi (c : Fin w.length) : lo w c ≠ hi w c := fun h => by
  simpa [lo, hi] using congrArg Fin.val h

/-- The index of the points above the crossing of a letter. -/
def row (c : Fin w.length) : Fin (turn w) :=
  ⟨2 * c.1, by have := c.isLt; simp only [turn]; omega⟩

/-- The index of the points below the crossing of a letter. -/
def rowBelow (c : Fin w.length) : Fin (turn w) :=
  ⟨2 * c.1 + 1, by have := c.isLt; simp only [turn]; omega⟩

/-- Below the row above a crossing comes the row below it. -/
theorem next_row (c : Fin w.length) : next w (row w c) = rowBelow w c :=
  Fin.ext (next_val w (by have := c.isLt; simp only [row]; omega))

/-- A letter moves its left position to the right. -/
theorem shift_lo (c : Fin w.length) : shift w (row w c) (lo w c) = hi w c := by
  rcases shift_eq w (row w c).1 (lo w c) with ⟨d, hd, h⟩ | ⟨-, h⟩
  · obtain rfl : c = d := Fin.ext (by simp only [row] at hd; omega)
    refine Fin.ext ?_
    simp only [lo, hi] at h ⊢
    omega
  · exact absurd rfl (h c rfl).1

/-- A letter moves its right position to the left. -/
theorem shift_hi (c : Fin w.length) : shift w (row w c) (hi w c) = lo w c := by
  rcases shift_eq w (row w c).1 (hi w c) with ⟨d, hd, h⟩ | ⟨-, h⟩
  · obtain rfl : c = d := Fin.ext (by simp only [row] at hd; omega)
    refine Fin.ext ?_
    simp only [lo, hi] at h ⊢
    omega
  · exact absurd rfl (h c rfl).2

/-- The crossing segments are those at the two positions of a letter. -/
theorem not_isPlain_seg_iff (j : Fin (turn w)) (p : Fin m) :
    ¬ (diagram w).IsPlain (seg w j p) ↔ ∃ c, j = row w c ∧ (p = lo w c ∨ p = hi w c) := by
  rw [isPlain_seg_iff]
  simp only [not_forall, not_not, exists_prop]
  refine exists_congr fun c => ?_
  simp only [Fin.ext_iff, row, lo, hi, Braid.Touches]

/-- Where a segment starts. -/
theorem tail_seg (j : Fin (turn w)) (p : Fin m) :
    (diagram w).tail (seg w j p) = node w j p := by
  simp only [diagram, seg, tail, Equiv.symm_apply_apply]

/-- Where a segment ends. -/
theorem head_seg (j : Fin (turn w)) (p : Fin m) :
    (diagram w).head (seg w j p) = node w (next w j) (shift w j p) := by
  simp only [diagram, seg, head, Equiv.symm_apply_apply]

/-- The points of the resolutions: those of the drawing and four inside each crossing. -/
abbrev Pt : Type := Edge w ⊕ Fin w.length × Fin 4

/-- The eight points of the ladder of a letter. -/
def ladderPt (c : Fin w.length) : Fin 8 → Pt w :=
  ![.inl (row w c, hi w c), .inl (row w c, lo w c), .inl (rowBelow w c, lo w c),
    .inl (rowBelow w c, hi w c), .inr (c, 0), .inr (c, 1), .inr (c, 2), .inr (c, 3)]

/-- The position of a point. -/
noncomputable def ptPos : Pt w → ℝ × ℝ :=
  Sum.elim (fun e => node w e.1 e.2) fun x =>
    (diagram w).node x.1 ⟨x.2.1 + 4, by have := x.2.isLt; omega⟩

/-- The point at which a piece starts. -/
def tailPt : (diagram w).Piece → Pt w :=
  Sum.elim (fun e => .inl (finProdFinEquiv.symm e)) fun x => ladderPt w x.1 (ladderSource x.2)

/-- The point at which a piece ends. -/
def headPt : (diagram w).Piece → Pt w :=
  Sum.elim (fun e => .inl (succ w (finProdFinEquiv.symm e))) fun x =>
    ladderPt w x.1 (ladderTarget x.2)

/-- The first point of a segment of the drawing. -/
theorem tailPt_seg (j : Fin (turn w)) (p : Fin m) :
    tailPt w (.inl (seg w j p)) = .inl (j, p) :=
  congrArg Sum.inl (finProdFinEquiv.symm_apply_apply (j, p))

/-- The last point of a segment of the drawing. -/
theorem headPt_seg (j : Fin (turn w)) (p : Fin m) :
    headPt w (.inl (seg w j p)) = .inl (succ w (j, p)) :=
  congrArg (fun e => Sum.inl (succ w e)) (finProdFinEquiv.symm_apply_apply (j, p))

/-- Different points have different positions. -/
theorem ptPos_injective : Function.Injective (ptPos w) := by
  have key : ∀ (e : Edge w) (x : Fin w.length × Fin 4),
      ptPos w (.inl e) ≠ ptPos w (.inr x) := fun e x h => by
    simp only [ptPos, Sum.elim_inl, Sum.elim_inr] at h
    exact ((diagram w).inner_ne_end x.1 (k := ⟨x.2.1 + 4, by have := x.2.isLt; omega⟩)
      (by simp [Fin.le_def]) (seg w e.1 e.2)).1 (h.symm.trans (tail_seg w e.1 e.2).symm)
  rintro (e | x) (e' | x') h
  · obtain ⟨h1, h2⟩ := node_inj w h
    exact congrArg Sum.inl (Prod.ext h1 h2)
  · exact absurd h (key e x')
  · exact absurd h.symm (key e' x)
  · simp only [ptPos, Sum.elim_inr] at h
    obtain ⟨h1, h2⟩ := (diagram w).inner_inj (c := x.1) (c' := x'.1)
      (k := ⟨x.2.1 + 4, by have := x.2.isLt; omega⟩)
      (k' := ⟨x'.2.1 + 4, by have := x'.2.isLt; omega⟩) (by simp [Fin.le_def]) h
    rw [Fin.ext_iff] at h2
    exact congrArg Sum.inr (Prod.ext h1 (Fin.ext (by simpa using h2)))

/-- The points of a ladder are its nodes. -/
theorem ptPos_ladderPt (c : Fin w.length) (k : Fin 8) :
    ptPos w (ladderPt w c k) = (diagram w).node c k := by
  have hl : (diagram w).leftStrand c = seg w (row w c) (hi w c) := leftStrand_eq w c
  have hr : (diagram w).rightStrand c = seg w (row w c) (lo w c) := rightStrand_eq w c
  have t₀ := tail_seg w (row w c) (hi w c)
  have t₁ := tail_seg w (row w c) (lo w c)
  have h₀ := head_seg w (row w c) (hi w c)
  have h₁ := head_seg w (row w c) (lo w c)
  rw [next_row, shift_hi] at h₀
  rw [next_row, shift_lo] at h₁
  rw [← hl] at t₀ h₀
  rw [← hr] at t₁ h₁
  fin_cases k
  · exact t₀.symm
  · exact t₁.symm
  · exact h₀.symm
  · exact h₁.symm
  all_goals rfl

/-- A piece starts at the position of its first point. -/
theorem pieceTail_eq (x : (diagram w).Piece) :
    (diagram w).pieceTail x = ptPos w (tailPt w x) := by
  rcases x with e | ⟨c, k⟩
  · rfl
  · exact (ptPos_ladderPt w c _).symm

/-- A piece ends at the position of its last point. -/
theorem pieceHead_eq (x : (diagram w).Piece) :
    (diagram w).pieceHead x = ptPos w (headPt w x) := by
  rcases x with e | ⟨c, k⟩
  · rfl
  · exact (ptPos_ladderPt w c _).symm

/-- The letter gets the thick edge in the resolution. -/
def wide (r : (diagram w).State) (c : Fin w.length) : Bool := decide ((r c : ℕ) = 1)

/-- The thicknesses in the ladder of a letter. -/
theorem thickness_ladder (r : (diagram w).State) (c : Fin w.length) (k : Fin 8) :
    (diagram w).pieceThickness r (.inr (c, k)) =
      if wide w r c then ![1, 1, 2, 0, 1, 1, 1, 1] k else ![1, 1, 1, 1, 0, 0, 1, 1] k := by
  have h : (r c : ℕ) < min 1 1 + 1 := (r c).isLt
  have e : (diagram w).pieceThickness r (.inr (c, k)) = ladderLabel 1 1 (0 + (r c : ℕ)) k := rfl
  rw [e]
  rcases (by omega : (r c : ℕ) = 0 ∨ (r c : ℕ) = 1) with h0 | h0 <;>
    simp only [wide, h0] <;> fin_cases k <;> rfl

/-- The thickness of a segment of the drawing. -/
theorem thickness_seg (r : (diagram w).State) (e : Fin (diagram w).numEdges) :
    (diagram w).pieceThickness r (.inl e) ≠ 0 ↔ (diagram w).IsPlain e := by
  classical
  simp only [DrawnDiagram.pieceThickness, Sum.elim_inl]
  split_ifs with h <;> simp [h, colour_diagram]

/-- The pieces with a point of the drawing as an end have thickness one where they are present. -/
theorem thickness_eq_one (r : (diagram w).State) (x : (diagram w).Piece) (e : Edge w)
    (hx : tailPt w x = .inl e ∨ headPt w x = .inl e)
    (h : (diagram w).pieceThickness r x ≠ 0) : (diagram w).pieceThickness r x = 1 := by
  classical
  rcases x with f | ⟨c, k⟩
  · have := (thickness_seg w r f).1 h
    simp [DrawnDiagram.pieceThickness, this, colour_diagram]
  · rw [thickness_ladder w r c k] at h ⊢
    fin_cases k <;> simp [tailPt, headPt, ladderPt, ladderSource, ladderTarget] at hx h ⊢

/-- At every point of the drawing one piece present starts. -/
theorem existsUnique_tail (r : (diagram w).State) (e : Edge w) :
    ∃! x, tailPt w x = .inl e ∧ (diagram w).pieceThickness r x ≠ 0 := by
  obtain ⟨j, p⟩ := e
  have hcase : ∀ x : (diagram w).Piece, tailPt w x = .inl (j, p) →
      (diagram w).pieceThickness r x ≠ 0 →
      ((diagram w).IsPlain (seg w j p) ∧ x = .inl (seg w j p)) ∨
      ∃ c, j = row w c ∧
        (p = hi w c ∧ x = .inr (c, 0) ∨ p = lo w c ∧ x = .inr (c, 1)) := by
    rintro (f | ⟨c, k⟩) hx hne
    · obtain ⟨a, b, rfl⟩ := exists_seg w f
      rw [tailPt_seg, Sum.inl.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact .inl ⟨(thickness_seg w r _).1 hne, rfl⟩
    · rw [thickness_ladder w r c k] at hne
      refine .inr ⟨c, ?_⟩
      fin_cases k <;> simp [tailPt, ladderPt, ladderSource] at hx hne ⊢ <;>
        simp [hx.1, hx.2]
  by_cases hp : (diagram w).IsPlain (seg w j p)
  · refine ⟨.inl (seg w j p), ⟨tailPt_seg w j p, (thickness_seg w r _).2 hp⟩,
      fun x ⟨hx, hne⟩ => ?_⟩
    rcases hcase x hx hne with ⟨-, h⟩ | ⟨c, hj, h⟩
    · exact h
    · exact absurd hp ((not_isPlain_seg_iff w j p).2 ⟨c, hj, h.symm.imp And.left And.left⟩)
  · obtain ⟨c, rfl, h⟩ := (not_isPlain_seg_iff w j p).1 hp
    rcases h with rfl | rfl
    · refine ⟨.inr (c, 1), ⟨by simp [tailPt, ladderPt, ladderSource], by
        rw [thickness_ladder]; split_ifs <;> decide⟩, fun x ⟨hx, hne⟩ => ?_⟩
      rcases hcase x hx hne with ⟨h, -⟩ | ⟨d, hd, h⟩
      · exact absurd h hp
      · obtain rfl : c = d := Fin.ext (by simpa [row, Fin.ext_iff] using hd)
        exact (h.resolve_left fun h => lo_ne_hi w c h.1).2
    · refine ⟨.inr (c, 0), ⟨by simp [tailPt, ladderPt, ladderSource], by
        rw [thickness_ladder]; split_ifs <;> decide⟩, fun x ⟨hx, hne⟩ => ?_⟩
      rcases hcase x hx hne with ⟨h, -⟩ | ⟨d, hd, h⟩
      · exact absurd h hp
      · obtain rfl : c = d := Fin.ext (by simpa [row, Fin.ext_iff] using hd)
        exact (h.resolve_right fun h => lo_ne_hi w c h.1.symm).2

/-- At every point of the drawing one piece present ends. -/
theorem existsUnique_head (r : (diagram w).State) (e : Edge w) :
    ∃! x, headPt w x = .inl e ∧ (diagram w).pieceThickness r x ≠ 0 := by
  obtain ⟨⟨j, p⟩, rfl⟩ := (succ_bijective w).2 e
  have hcase : ∀ x : (diagram w).Piece, headPt w x = .inl (succ w (j, p)) →
      (diagram w).pieceThickness r x ≠ 0 →
      ((diagram w).IsPlain (seg w j p) ∧ x = .inl (seg w j p)) ∨
      ∃ c, j = row w c ∧
        (p = hi w c ∧ x = .inr (c, 6) ∨ p = lo w c ∧ x = .inr (c, 7)) := by
    rintro (f | ⟨c, k⟩) hx hne
    · obtain ⟨a, b, rfl⟩ := exists_seg w f
      rw [headPt_seg, Sum.inl.injEq] at hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((succ_bijective w).1 hx)
      exact .inl ⟨(thickness_seg w r _).1 hne, rfl⟩
    · rw [thickness_ladder w r c k] at hne
      refine .inr ⟨c, ?_⟩
      have h1 : succ w (row w c, hi w c) = (rowBelow w c, lo w c) :=
        Prod.ext (next_row w c) (shift_hi w c)
      have h2 : succ w (row w c, lo w c) = (rowBelow w c, hi w c) :=
        Prod.ext (next_row w c) (shift_lo w c)
      fin_cases k <;> simp [headPt, ladderPt, ladderTarget] at hx hne ⊢
      · rw [← h1] at hx
        exact Prod.ext_iff.1 ((succ_bijective w).1 hx).symm
      · rw [← h2] at hx
        exact Prod.ext_iff.1 ((succ_bijective w).1 hx).symm
  by_cases hp : (diagram w).IsPlain (seg w j p)
  · refine ⟨.inl (seg w j p), ⟨headPt_seg w j p, (thickness_seg w r _).2 hp⟩,
      fun x ⟨hx, hne⟩ => ?_⟩
    rcases hcase x hx hne with ⟨-, h⟩ | ⟨c, hj, h⟩
    · exact h
    · exact absurd hp ((not_isPlain_seg_iff w j p).2 ⟨c, hj, h.symm.imp And.left And.left⟩)
  · obtain ⟨c, rfl, h⟩ := (not_isPlain_seg_iff w j p).1 hp
    rcases h with rfl | rfl
    · refine ⟨.inr (c, 7), ⟨by
        simp [headPt, ladderPt, ladderTarget, succ, next_row, shift_lo], by
        rw [thickness_ladder]; split_ifs <;> decide⟩, fun x ⟨hx, hne⟩ => ?_⟩
      rcases hcase x hx hne with ⟨h, -⟩ | ⟨d, hd, h⟩
      · exact absurd h hp
      · obtain rfl : c = d := Fin.ext (by simpa [row, Fin.ext_iff] using hd)
        exact (h.resolve_left fun h => lo_ne_hi w c h.1).2
    · refine ⟨.inr (c, 6), ⟨by
        simp [headPt, ladderPt, ladderTarget, succ, next_row, shift_hi], by
        rw [thickness_ladder]; split_ifs <;> decide⟩, fun x ⟨hx, hne⟩ => ?_⟩
      rcases hcase x hx hne with ⟨h, -⟩ | ⟨d, hd, h⟩
      · exact absurd h hp
      · obtain rfl : c = d := Fin.ext (by simpa [row, Fin.ext_iff] using hd)
        exact (h.resolve_right fun h => lo_ne_hi w c h.1.symm).2

end BraidDrawing

end GlFoam
