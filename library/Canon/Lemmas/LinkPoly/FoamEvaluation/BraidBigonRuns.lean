/-
Runs of pieces along a strand of a drawn braid closure.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWalk

/-!
# Runs along a strand

Through a row a strand that is not in a thick edge follows a segment or three pieces of the
smoothed ladder.  These pieces make runs from level to level, at whose inner points nothing else
is met.

* `GlFoam.BraidDrawing.rowPieces`, `GlFoam.BraidDrawing.strandPieces`: the pieces.
* `GlFoam.BraidDrawing.IsRun`: pieces that follow each other.
* `GlFoam.BraidDrawing.isRun_strandPieces`: the pieces along a strand make a run.
* `GlFoam.BraidDrawing.eq_of_tailPt_eq`, `GlFoam.BraidDrawing.eq_of_headPt_eq`: outside the
  thick crossings a piece present has one successor and one predecessor.
-/

namespace GlFoam

namespace BraidDrawing

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The index with the value `j`, taken round the turn. -/
def atIndex (j : ℕ) : Fin (turn w) :=
  ⟨j % turn w, Nat.mod_lt _ (by simp only [turn]; omega)⟩

/-- An index in range is the number of its level. -/
theorem val_atIndex {j : ℕ} (h : j < turn w) : (atIndex w j).1 = j := Nat.mod_eq_of_lt h

/-- The level of twice a letter number is the row of the letter. -/
theorem atIndex_row (c : Fin w.length) : atIndex w (2 * c.1) = row w c :=
  Fin.ext (val_atIndex w (by have := c.isLt; simp only [turn]; omega))

/-- The level after that is the one below the row. -/
theorem atIndex_rowBelow (c : Fin w.length) : atIndex w (2 * c.1 + 1) = rowBelow w c :=
  Fin.ext (val_atIndex w (by have := c.isLt; simp only [turn]; omega))

/-- The level after an index has the next index. -/
theorem next_atIndex {j : ℕ} (h : j < 2 * w.length + 4) :
    next w (atIndex w j) = atIndex w (j + 1) := by
  have e := val_atIndex w (j := j) (by simp only [turn]; exact Nat.lt_succ_of_le h.le)
  refine Fin.ext ?_
  rw [next_val w (e.le.trans_lt h), e, val_atIndex w
      (by simp only [turn]; exact Nat.succ_lt_succ h)]

/-- The piece `k` of the ladder of a letter. -/
def ladderPiece (c : Fin w.length) (k : Fin 8) : (diagram w).Piece := .inr (c, k)

/-- Pieces of ladders are equal by letter and number. -/
theorem ladderPiece_inj {c d : Fin w.length} {k l : Fin 8} :
    ladderPiece w c k = ladderPiece w d l ↔ c = d ∧ k = l :=
  ⟨fun e => Prod.mk.inj (Sum.inr_injective e), fun ⟨e, e'⟩ => by subst e e'; rfl⟩

/-- The piece of a ladder is no segment of the drawing. -/
theorem ladderPiece_ne_inl (c : Fin w.length) (k : Fin 8) (e : Fin (diagram w).numEdges) :
    ladderPiece w c k ≠ .inl e := Sum.inr_ne_inl

/-- Where a piece of a ladder starts and ends. -/
theorem pts_ladderPiece (c : Fin w.length) (k : Fin 8) :
    tailPt w (ladderPiece w c k) = ladderPt w c (ladderSource k) ∧
      headPt w (ladderPiece w c k) = ladderPt w c (ladderTarget k) :=
  ⟨rfl, rfl⟩

/-- The thickness of a piece of a ladder. -/
theorem thickness_ladderPiece (r : (diagram w).State) (c : Fin w.length) (k : Fin 8) :
    (diagram w).pieceThickness r (ladderPiece w c k) =
      if wide w r c then ![1, 1, 2, 0, 1, 1, 1, 1] k else ![1, 1, 1, 1, 0, 0, 1, 1] k :=
  thickness_ladder w r c k

/-- The pieces of the position `p` in the row of the index `j` when it is not in a thick edge. -/
def rowPieces (p : Fin m) (j : ℕ) : List (diagram w).Piece :=
  if h : j % 2 = 0 ∧ j / 2 < w.length then
    if p = lo w ⟨j / 2, h.2⟩ then
      [ladderPiece w ⟨j / 2, h.2⟩ 1, ladderPiece w ⟨j / 2, h.2⟩ 3, ladderPiece w ⟨j / 2, h.2⟩ 6]
    else if p = hi w ⟨j / 2, h.2⟩ then
      [ladderPiece w ⟨j / 2, h.2⟩ 0, ladderPiece w ⟨j / 2, h.2⟩ 2, ladderPiece w ⟨j / 2, h.2⟩ 7]
    else [.inl (seg w (atIndex w j) p)]
  else [.inl (seg w (atIndex w j) p)]

/-- The pieces of the position `p` from the index `j` through `n` rows. -/
def strandPieces (p : Fin m) : ℕ → ℕ → List (diagram w).Piece
  | _, 0 => []
  | j, n + 1 => rowPieces w p j ++ strandPieces p (j + 1) n

/-- Pieces that follow each other from a point to a point. -/
def IsRun : List (diagram w).Piece → Pt w → Pt w → Prop
  | [], P, Q => P = Q
  | x :: l, P, Q => tailPt w x = P ∧ IsRun l (headPt w x) Q

/-- Runs that meet join to a run. -/
theorem IsRun.append {w : List (Fin (m - 1) × Bool)} {l l' : List (diagram w).Piece}
    {P Q R : Pt w} (h : IsRun w l P Q) (h' : IsRun w l' Q R) : IsRun w (l ++ l') P R := by
  induction l generalizing P with
  | nil =>
    obtain rfl : P = Q := h
    exact h'
  | cons x l ih => exact ⟨h.1, ih h.2⟩

/-- The position `p` is in no thick edge of the rows from the index `j` through `n` rows. -/
def IsFree (r : (diagram w).State) (p : Fin m) (j n : ℕ) : Prop :=
  ∀ d : Fin w.length, j ≤ 2 * d.1 → 2 * d.1 < j + n → wide w r d = true → p ≠ lo w d ∧ p ≠ hi w d

/-- The forms of the pieces of a row. -/
theorem rowPieces_cases (p : Fin m) (j : ℕ) :
    (∃ d : Fin w.length, j = 2 * d.1 ∧ p = lo w d ∧
      rowPieces w p j = [ladderPiece w d 1, ladderPiece w d 3, ladderPiece w d 6]) ∨
    (∃ d : Fin w.length, j = 2 * d.1 ∧ p = hi w d ∧
      rowPieces w p j = [ladderPiece w d 0, ladderPiece w d 2, ladderPiece w d 7]) ∨
    rowPieces w p j = [.inl (seg w (atIndex w j) p)] ∧
      ∀ d : Fin w.length, j = 2 * d.1 → p ≠ lo w d ∧ p ≠ hi w d := by
  unfold rowPieces
  split_ifs with h h₁ h₂
  · exact .inl ⟨⟨j / 2, h.2⟩, by simp only; omega, h₁, rfl⟩
  · exact .inr (.inl ⟨⟨j / 2, h.2⟩, by simp only; omega, h₂, rfl⟩)
  · refine .inr (.inr ⟨rfl, fun d hd => ?_⟩)
    obtain rfl : d = ⟨j / 2, h.2⟩ := Fin.ext (by simp only; omega)
    exact ⟨h₁, h₂⟩
  · exact .inr (.inr ⟨rfl, fun d hd => absurd ⟨by omega, by have := d.isLt; omega⟩ h⟩)

/-- A segment whose position is in no letter of its row is plain. -/
theorem isPlain_atIndex {p : Fin m} {j : ℕ} (hj : j < turn w)
    (h : ∀ d : Fin w.length, j = 2 * d.1 → p ≠ lo w d ∧ p ≠ hi w d) :
    (diagram w).IsPlain (seg w (atIndex w j) p) := by
  by_contra hp
  obtain ⟨d, hd, hpd⟩ := (not_isPlain_seg_iff w _ p).1 hp
  have hd' : j = 2 * d.1 := by rw [← val_atIndex w hj, hd]; rfl
  exact hpd.elim (h d hd').1 (h d hd').2

/-- The pieces of a row lead one row down. -/
theorem isRun_rowPieces (p : Fin m) {j : ℕ} (hj : j < 2 * w.length) :
    IsRun w (rowPieces w p j) (.inl (atIndex w j, p)) (.inl (atIndex w (j + 1), p)) := by
  rcases rowPieces_cases w p j with ⟨d, rfl, rfl, h⟩ | ⟨d, rfl, rfl, h⟩ | ⟨h, hp⟩ <;> rw [h]
  · simp [IsRun, pts_ladderPiece, ladderPt, ladderSource, ladderTarget, atIndex_row,
      atIndex_rowBelow]
  · simp [IsRun, pts_ladderPiece, ladderPt, ladderSource, ladderTarget, atIndex_row,
      atIndex_rowBelow]
  · refine ⟨tailPt_seg w _ _, ?_⟩
    show headPt w _ = _
    rw [headPt_seg, succ, next_atIndex w (Nat.lt_add_right _ hj)]
    have hpl := isPlain_atIndex w (by simp only [turn]; exact Nat.lt_add_right _ hj) hp
    simp only [shift_of_isPlain w hpl]

/-- The pieces along a strand make a run. -/
theorem isRun_strandPieces (p : Fin m) :
    ∀ j n, j + n ≤ 2 * w.length →
      IsRun w (strandPieces w p j n) (.inl (atIndex w j, p)) (.inl (atIndex w (j + n), p))
  | j, 0, _ => rfl
  | j, n + 1, h => by
    rw [show j + (n + 1) = j + 1 + n by omega]
    exact (isRun_rowPieces w p (by omega)).append (isRun_strandPieces p (j + 1) n (by omega))

/-- A piece of a strand is in one of its rows, at its position. -/
theorem mem_strandPieces_cases (p : Fin m) :
    ∀ j n, j + n ≤ 2 * w.length → ∀ x ∈ strandPieces w p j n, ∃ i, j ≤ i ∧ i < j + n ∧
      x ∈ rowPieces w p i
  | _, 0, _, x, hx => absurd hx (List.not_mem_nil)
  | j, n + 1, h, x, hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨j, le_rfl, lt_add_of_pos_right _ (Nat.succ_pos _), hx⟩
    · obtain ⟨i, h₁, h₂, hi⟩ := mem_strandPieces_cases p (j + 1) n (by omega) x hx
      exact ⟨i, Nat.le_of_succ_le h₁, by omega, hi⟩

/-- A piece of a row knows the row and the position. -/
theorem rowPieces_inj {p q : Fin m} {i j : ℕ} (hi' : i < turn w) (hj : j < turn w)
    {x : (diagram w).Piece} (hx : x ∈ rowPieces w p i) (hy : x ∈ rowPieces w q j) :
    p = q ∧ i = j := by
  rcases rowPieces_cases w p i with ⟨d, rfl, rfl, h⟩ | ⟨d, rfl, rfl, h⟩ | ⟨h, -⟩ <;>
    rw [h] at hx <;>
    rcases rowPieces_cases w q j with ⟨d', rfl, rfl, h'⟩ | ⟨d', rfl, rfl, h'⟩ | ⟨h', -⟩ <;>
    rw [h'] at hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  all_goals try (rcases hx with rfl | rfl | rfl <;> rcases hy with hy | hy | hy <;>
    first
      | (obtain rfl := ((ladderPiece_inj w).1 hy).1; exact ⟨rfl, rfl⟩)
      | exact absurd ((ladderPiece_inj w).1 hy).2 (by decide))
  all_goals try (rcases hy with rfl | rfl | rfl <;> exact absurd hx (ladderPiece_ne_inl w _ _ _))
  subst hx
  have e : (atIndex w i, p) = (atIndex w j, q) := finProdFinEquiv.injective (Sum.inl_injective hy)
  simp only [Prod.mk.injEq, Fin.ext_iff, val_atIndex w hi', val_atIndex w hj] at e
  exact ⟨Fin.ext e.2, e.1⟩

/-- Two strands share no piece, and a strand has none twice. -/
theorem nodup_strandPieces (p : Fin m) :
    ∀ j n, j + n ≤ 2 * w.length → (strandPieces w p j n).Nodup
  | _, 0, _ => List.nodup_nil
  | j, n + 1, h => by
    refine List.nodup_append.2 ⟨?_, nodup_strandPieces p (j + 1) n (by omega), ?_⟩
    · rcases rowPieces_cases w p j with ⟨d, -, -, e⟩ | ⟨d, -, -, e⟩ | ⟨e, -⟩ <;> rw [e] <;>
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, ladderPiece_inj] <;>
        simp
    · rintro x hx y hy rfl
      obtain ⟨i, h₁, h₂, hi⟩ := mem_strandPieces_cases w p (j + 1) n (by omega) x hy
      have := (rowPieces_inj w (by simp only [turn]; omega) (by simp only [turn]; omega) hx hi).2
      exact h₁.not_gt (Nat.lt_succ_of_le this.ge)

/-- The pieces of a free strand have thickness one. -/
theorem thickness_rowPieces {r : (diagram w).State} {p : Fin m} {j : ℕ} (hj : j < 2 * w.length)
    (hf : IsFree w r p j 1) {x : (diagram w).Piece} (hx : x ∈ rowPieces w p j) :
    (diagram w).pieceThickness r x = 1 := by
  have smooth : ∀ d : Fin w.length, j = 2 * d.1 → (p = lo w d ∨ p = hi w d) →
      wide w r d = false := fun d hd hp => by
    by_contra hw
    have := hf d hd.le (Nat.lt_succ_of_le hd.ge) (by simpa using hw)
    exact hp.elim this.1 this.2
  rcases rowPieces_cases w p j with ⟨d, hd, hp, h⟩ | ⟨d, hd, hp, h⟩ | ⟨h, hp⟩ <;> rw [h] at hx <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl | rfl <;> rw [thickness_ladderPiece, smooth d hd (.inl hp)] <;> rfl
  · rcases hx with rfl | rfl | rfl <;> rw [thickness_ladderPiece, smooth d hd (.inr hp)] <;> rfl
  · subst hx
    exact thickness_eq_one w r _ _ (.inl (tailPt_seg w _ _))
      ((thickness_seg w r _).2 (isPlain_atIndex w (by simp only [turn]; exact Nat.lt_add_right _ hj)
          hp))

/-- The pieces of a free strand through several rows have thickness one. -/
theorem thickness_strandPieces {r : (diagram w).State} {p : Fin m} {j n : ℕ}
    (hn : j + n ≤ 2 * w.length) (hf : IsFree w r p j n) {x : (diagram w).Piece}
    (hx : x ∈ strandPieces w p j n) : (diagram w).pieceThickness r x = 1 := by
  obtain ⟨i, h₁, h₂, hi⟩ := mem_strandPieces_cases w p j n hn x hx
  exact thickness_rowPieces w (h₂.trans_le hn) (fun d _ _ => hf d (by omega) (by omega)) hi

/-- An inner point of a ladder names its crossing and its node. -/
theorem ladderPt_inr {e d : Fin w.length} {k : Fin 8} {t : Fin 4}
    (h : ladderPt w e k = .inr (d, t)) : e = d ∧ k.1 = t.1 + 4 := by
  fin_cases k <;> simp [ladderPt] at h <;> obtain ⟨rfl, rfl⟩ := h <;> exact ⟨rfl, rfl⟩

/-- A piece that ends inside a crossing belongs to it. -/
theorem ladderPt_eq_inr_iff_letter {e d : Fin w.length} {k : Fin 8} {t : Fin 4}
    (h : headPt w (.inr (e, k)) = .inr (d, t)) : e = d :=
  (ladderPt_inr w h).1

/-- Where a piece of a free strand ends inside a crossing, that crossing is smooth. -/
theorem wide_eq_false_of_headPt {r : (diagram w).State} {p : Fin m} {j n : ℕ}
    (hn : j + n ≤ 2 * w.length) (hf : IsFree w r p j n) {x : (diagram w).Piece}
    (hx : x ∈ strandPieces w p j n) {d : Fin w.length} {t : Fin 4}
    (hd : headPt w x = .inr (d, t)) : wide w r d = false := by
  obtain ⟨i, h₁, h₂, hi⟩ := mem_strandPieces_cases w p j n hn x hx
  by_contra hw
  rcases rowPieces_cases w p i with ⟨e, he, hp, h⟩ | ⟨e, he, hp, h⟩ | ⟨h, hp⟩ <;> rw [h] at hi <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  · obtain rfl : e = d := by
      rcases hi with rfl | rfl | rfl <;> exact ((ladderPt_eq_inr_iff_letter w hd))
    exact (hf e (h₁.trans he.le) (he.ge.trans_lt h₂) (by simpa using hw)).1 hp
  · obtain rfl : e = d := by
      rcases hi with rfl | rfl | rfl <;> exact ((ladderPt_eq_inr_iff_letter w hd))
    exact (hf e (h₁.trans he.le) (he.ge.trans_lt h₂) (by simpa using hw)).2 hp
  · subst hi
    rw [headPt_seg] at hd
    simp at hd

/-- Present pieces that start at one point are the same, if it is not inside a thick crossing. -/
theorem eq_of_tailPt_eq (r : (diagram w).State) {x y : (diagram w).Piece}
    (hx : (diagram w).pieceThickness r x ≠ 0) (hy : (diagram w).pieceThickness r y ≠ 0)
    (h : tailPt w x = tailPt w y)
    (hd : ∀ d t, tailPt w x = .inr (d, t) → wide w r d = false) : x = y := by
  rcases hP : tailPt w x with e | ⟨d, t⟩
  · exact (existsUnique_tail w r e).unique ⟨hP, hx⟩ ⟨h ▸ hP, hy⟩
  have hs := hd d t hP
  have hP' : tailPt w y = .inr (d, t) := h ▸ hP
  rcases x with e | ⟨cx, k⟩
  · simp [tailPt] at hP
  rcases y with e | ⟨cy, k'⟩
  · simp [tailPt] at hP'
  change Fin w.length at cx cy
  obtain ⟨ecy, hk'⟩ : cy = d ∧ (ladderSource k').1 = t.1 + 4 := ladderPt_inr w hP'
  obtain ⟨ecx, hk⟩ : cx = d ∧ (ladderSource k).1 = t.1 + 4 := ladderPt_inr w hP
  subst ecy
  subst ecx
  rw [thickness_ladder, hs] at hx hy
  have key : ∀ k k' : Fin 8, 4 ≤ (ladderSource k).1 → ladderSource k = ladderSource k' →
      ![1, 1, 1, 1, 0, 0, 1, 1] k ≠ (0 : ℕ) → ![1, 1, 1, 1, 0, 0, 1, 1] k' ≠ (0 : ℕ) → k = k' := by
    decide
  rw [key k k' ((Nat.le_add_left _ _).trans_eq hk.symm) (Fin.ext (hk.trans hk'.symm)) hx hy]

/-- Present pieces that end at one point are the same, if it is not inside a thick crossing. -/
theorem eq_of_headPt_eq (r : (diagram w).State) {x y : (diagram w).Piece}
    (hx : (diagram w).pieceThickness r x ≠ 0) (hy : (diagram w).pieceThickness r y ≠ 0)
    (h : headPt w x = headPt w y)
    (hd : ∀ d t, headPt w x = .inr (d, t) → wide w r d = false) : x = y := by
  rcases hP : headPt w x with e | ⟨d, t⟩
  · exact (existsUnique_head w r e).unique ⟨hP, hx⟩ ⟨h ▸ hP, hy⟩
  have hs := hd d t hP
  have hP' : headPt w y = .inr (d, t) := h ▸ hP
  rcases x with e | ⟨cx, k⟩
  · simp [headPt] at hP
  rcases y with e | ⟨cy, k'⟩
  · simp [headPt] at hP'
  change Fin w.length at cx cy
  obtain ⟨ecy, hk'⟩ : cy = d ∧ (ladderTarget k').1 = t.1 + 4 := ladderPt_inr w hP'
  obtain ⟨ecx, hk⟩ : cx = d ∧ (ladderTarget k).1 = t.1 + 4 := ladderPt_inr w hP
  subst ecy
  subst ecx
  rw [thickness_ladder, hs] at hx hy
  have key : ∀ k k' : Fin 8, 4 ≤ (ladderTarget k).1 → ladderTarget k = ladderTarget k' →
      ![1, 1, 1, 1, 0, 0, 1, 1] k ≠ (0 : ℕ) → ![1, 1, 1, 1, 0, 0, 1, 1] k' ≠ (0 : ℕ) → k = k' := by
    decide
  rw [key k k' ((Nat.le_add_left _ _).trans_eq hk.symm) (Fin.ext (hk.trans hk'.symm)) hx hy]

end BraidDrawing

end GlFoam
