/-
The regions of the picture of the diagonal piece.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Picture.CellCorners

/-!
# The regions of the picture

The complement of the curves of the picture on the torus falls into nine discs and the region of
the base point, named as the cells of the diagonal piece.

## Main statements

* `FloerTheory.BorderedUniqueness.nonempty_homeomorph_pictureCell`: the nine cells are discs.
* `FloerTheory.BorderedUniqueness.isPreconnected_pictureCell`, `disjoint_pictureCell`: the cells are
  connected and off the curves.
* `FloerTheory.BorderedUniqueness.exists_pictureCell`: every point off the curves is in a translate
  of a cell.
-/

open Set Metric Topology BorderedFloer BorderedFloer.CurvePairing FloerTheory.DiagonalPiece
open HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The cell at the coordinates `(t, y)`, where `γ` is the value of `g` at the height. -/
def cellAt (t y γ : ℝ) : Fin 4 × Fin 4 :=
  if y < 0 then
    if t + γ < 0 then (0, 1) else if t < 1 / 2 then (1, 1) else if t + γ < 1 then (0, 2) else (1, 2)
  else if y < 1 then
    if t + γ < 0 then (0, 0) else if t + γ < 1 then (1, 0) else if y < 3 / 5 then (2, 2) else (1, 3)
  else if t + γ < 1 then (3, 3) else (2, 3)

/-- The conditions of the ten regions. -/
theorem cellSide_cases {c : Fin 4 × Fin 4} {t y γ : ℝ} (h : CellSide c t y γ) :
    (c = (0, 1) ∧ y < 0 ∧ t + γ < 0) ∨ (c = (1, 1) ∧ y < 0 ∧ t < 1 / 2 ∧ 0 < t + γ) ∨
      (c = (0, 2) ∧ y < 0 ∧ 1 / 2 < t ∧ t + γ < 1) ∨ (c = (1, 2) ∧ y < 0 ∧ 1 < t + γ) ∨
      (c = (0, 0) ∧ 0 < y ∧ y < 1 ∧ t + γ < 0) ∨
      (c = (2, 2) ∧ 0 < y ∧ y < 3 / 5 ∧ 1 < t + γ) ∨
      (c = (1, 3) ∧ 3 / 5 < y ∧ y < 1 ∧ 1 < t + γ) ∨ (c = (3, 3) ∧ 1 < y ∧ t + γ < 1) ∨
      (c = (2, 3) ∧ 1 < y ∧ 1 < t + γ) ∨
      (IsOuterCell c ∧ 0 < y ∧ y < 1 ∧ 0 < t + γ ∧ t + γ < 1) := by
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j <;> simp [CellSide, IsOuterCell] at h ⊢ <;> exact h

/-- The conditions of a cell determine it, up to the region of the base point. -/
theorem eq_cellAt {c : Fin 4 × Fin 4} {t y γ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Icc (-(1 / 40) : ℝ) (7 / 20))
    (h : CellSide c t y γ) :
    c = cellAt t y γ ∨ IsOuterCell c ∧ IsOuterCell (cellAt t y γ) := by
  obtain ⟨hγ, hγ'⟩ := hγ
  obtain ⟨ht, ht'⟩ := ht
  rcases cellSide_cases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩ |
    ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2⟩ |
    ⟨rfl, h1, h2⟩ | ⟨ho, h1, h2, h3, h4⟩
  · exact Or.inl (by rw [cellAt, if_pos h1, if_pos h2])
  · exact Or.inl (by rw [cellAt, if_pos h1, if_neg (by linarith), if_pos h2])
  · exact Or.inl (by
      rw [cellAt, if_pos h1, if_neg (by linarith), if_neg (by linarith), if_pos h3])
  · exact Or.inl (by
      rw [cellAt, if_pos h1, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)])
  · exact Or.inl (by rw [cellAt, if_neg (by linarith), if_pos h2, if_pos h3])
  · exact Or.inl (by rw [cellAt, if_neg (by linarith), if_pos (by linarith), if_neg (by linarith),
      if_neg (by linarith), if_pos h2])
  · exact Or.inl (by rw [cellAt, if_neg (by linarith), if_pos h2, if_neg (by linarith),
      if_neg (by linarith), if_neg (by linarith)])
  · exact Or.inl (by rw [cellAt, if_neg (by linarith), if_neg (by linarith), if_pos h2])
  · exact Or.inl (by rw [cellAt, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)])
  · refine Or.inr ⟨ho, ?_⟩
    rw [cellAt, if_neg (by linarith), if_pos h2, if_neg (by linarith), if_pos h4]
    decide

/-- Off the axes a point of the strip meets the conditions of the cell at it. -/
theorem cellSide_cellAt {t y : ℝ} (h : (t, y) ∈ flatStrip)
    (hy : ∀ n : ℤ, y ≠ n) (hx : ∀ n : ℤ, t + sideways y ≠ n) :
    CellSide (cellAt t y (sideways y)) t y (sideways y) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hf := upright_mem t
  have hg := sideways_mem y
  have hy0 := (hy 0).lt_or_gt
  have hy1 := (hy 1).lt_or_gt
  have hx0 := (hx 0).lt_or_gt
  have hx1 := (hx 1).lt_or_gt
  push_cast at hy0 hy1 hx0 hx1
  unfold cellAt
  split_ifs with a b c d a' b' c' d' e <;>
    simp only [CellSide, Prod.mk.injEq, Fin.reduceEq, and_false, false_and, and_self, ↓reduceIte]
  · exact ⟨a, b⟩
  · exact ⟨a, c, hx0.resolve_left b⟩
  · refine ⟨a, lt_of_le_of_ne (not_lt.1 c) ?_, d⟩
    rintro rfl
    rw [upright_middle ⟨by norm_num, by norm_num⟩] at h2
    linarith
  · exact ⟨a, hx1.resolve_left d⟩
  · exact ⟨hy0.resolve_left a, a', b'⟩
  · exact ⟨hy0.resolve_left a, a', hx0.resolve_left b', c'⟩
  · exact ⟨hy0.resolve_left a, d', hx1.resolve_left c'⟩
  · refine ⟨lt_of_le_of_ne (not_lt.1 d') ?_, a', hx1.resolve_left c'⟩
    intro he
    have : sideways y = -(1 / 40) := by
      rw [← he, ← sideways_sub_int _ 1, sideways_low ⟨by norm_num, by norm_num⟩]
    linarith [hx1.resolve_left c']
  · exact ⟨hy1.resolve_left a', e⟩
  · exact ⟨hy1.resolve_left a', hx1.resolve_left e⟩

/-- A cell keeps off the axes. -/
theorem axes_apart {c : Fin 4 × Fin 4} {t y : ℝ} (h : (t, y) ∈ flatCell c) :
    (y < 0 ∨ (0 < y ∧ y < 1) ∨ (1 < y ∧ y < 2)) ∧ (t + sideways y < 0 ∨
      (0 < t + sideways y ∧ t + sideways y < 1) ∨ (1 < t + sideways y ∧ t + sideways y < 2)) := by
  obtain ⟨⟨h0, h1, h2, h3⟩, h⟩ := h
  change CellSide c t y (sideways y) at h
  have hg := sideways_mem y
  have hf := (upright_mem t).2
  have hr : 1 < y → 1 / 20 < t := fun hy => by
    obtain h' | ⟨-, h', -⟩ := (lt_upright_iff ⟨h0.le, h1.le⟩).1
      (show y - 1 < upright t by linarith)
    · linarith
    · rw [risingTime] at h'
      linarith
  obtain ⟨hg, hg'⟩ := hg
  rcases cellSide_cases h with ⟨-, h4, h5⟩ | ⟨-, h4, h5, h6⟩ | ⟨-, h4, h5, h6⟩ | ⟨-, h4, h5⟩ |
    ⟨-, h4, h5, h6⟩ | ⟨-, h4, h5, h6⟩ | ⟨-, h4, h5, h6⟩ | ⟨-, h4, h5⟩ | ⟨-, h4, h5⟩ |
    ⟨-, h4, h5, h6, h7⟩
  · exact ⟨Or.inl h4, Or.inl h5⟩
  · exact ⟨Or.inl h4, Or.inr (Or.inl ⟨h6, by linarith⟩)⟩
  · exact ⟨Or.inl h4, Or.inr (Or.inl ⟨by linarith, h6⟩)⟩
  · exact ⟨Or.inl h4, Or.inr (Or.inr ⟨h5, by linarith⟩)⟩
  · exact ⟨Or.inr (Or.inl ⟨h4, h5⟩), Or.inl h6⟩
  · exact ⟨Or.inr (Or.inl ⟨h4, by linarith⟩), Or.inr (Or.inr ⟨h6, by linarith⟩)⟩
  · exact ⟨Or.inr (Or.inl ⟨by linarith, h5⟩), Or.inr (Or.inr ⟨h6, by linarith⟩)⟩
  · exact ⟨Or.inr (Or.inr ⟨h4, by linarith⟩), Or.inr (Or.inl ⟨by linarith [hr h4], h5⟩)⟩
  · exact ⟨Or.inr (Or.inr ⟨h4, by linarith⟩), Or.inr (Or.inr ⟨h5, by linarith⟩)⟩
  · exact ⟨Or.inr (Or.inl ⟨h4, h5⟩), Or.inr (Or.inl ⟨h6, h7⟩)⟩

/-- A point of a cell in the coordinates `(t, y)`. -/
theorem mem_pictureCell {c : Fin 4 × Fin 4} {x : ℝ × ℝ} :
    x ∈ pictureCell c ↔ (x.1 - sideways x.2, x.2) ∈ flatCell c :=
  Iff.rfl

/-- Two points of cells that differ by a translation are equal. -/
theorem eq_of_isTranslate {c c' : Fin 4 × Fin 4} {x y : ℝ × ℝ} (hx : x ∈ pictureCell c)
    (hy : y ∈ pictureCell c') (h : IsTranslate x y) : x = y := by
  obtain ⟨i, j, rfl⟩ := h
  obtain ⟨⟨a0, a1, a2, a3⟩, -⟩ := mem_pictureCell.1 hy
  obtain ⟨⟨b0, b1, b2, b3⟩, -⟩ := mem_pictureCell.1 hx
  simp only [Prod.fst_add, Prod.snd_add, sideways_add_int] at b0 b1 b2 b3
  have hi : i = 0 := by
    have h1 : (i : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < i := by linarith
    have h1' : i < 1 := by exact_mod_cast h1
    have h2' : -1 < i := by exact_mod_cast h2
    omega
  subst hi
  simp only [Int.cast_zero, add_zero] at b2 b3
  have hj : j = 0 := by
    have h1 : (j : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < j := by linarith
    have h1' : j < 1 := by exact_mod_cast h1
    have h2' : -1 < j := by exact_mod_cast h2
    omega
  subst hj
  simp

/-- A number strictly between neighbouring integers is no integer. -/
theorem ne_intCast_of_between {r : ℝ} (m : ℤ) (h : (m : ℝ) < r) (h' : r < m + 1) (n : ℤ) :
    r ≠ n := by
  rintro rfl
  have h1 : m < n := by exact_mod_cast h
  have h2 : n < m + 1 := by exact_mod_cast h'
  omega

/-- The cells keep off the curves. -/
theorem disjoint_pictureCell (c : Fin 4 × Fin 4) : Disjoint (pictureCell c) pictureCurves := by
  refine Set.disjoint_left.2 fun x hx hc => ?_
  rw [mem_pictureCell] at hx
  obtain ⟨⟨h0, h1, h2, h3⟩, -⟩ := id hx
  obtain ⟨hy, hX⟩ := axes_apart hx
  rw [sub_add_cancel] at hX
  obtain ⟨κ, hκ⟩ := mem_iUnion.1 hc
  have key : ∀ r : ℝ, (-1 < r ∧ r < 0) ∨ (0 < r ∧ r < 1) ∨ (1 < r ∧ r < 2) → ∀ n : ℤ, r ≠ n := by
    rintro r (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩)
    · exact ne_intCast_of_between (-1) (by push_cast; linarith) (by push_cast; linarith)
    · exact ne_intCast_of_between 0 (by push_cast; linarith) (by push_cast; linarith)
    · exact ne_intCast_of_between 1 (by push_cast; linarith) (by push_cast; linarith)
  have hf := (upright_mem (x.1 - sideways x.2)).1
  have hg := (sideways_mem x.2).1
  fin_cases κ
  · obtain ⟨n, hn⟩ := mem_curveLine_zero.1 hκ
    exact key _ (Or.inr (Or.inl ⟨h0, h1⟩)) n hn
  · obtain ⟨n, hn⟩ := mem_curveLine_one.1 hκ
    exact key _ (Or.inr (Or.inl ⟨sub_pos.2 h2, by linarith⟩)) n hn
  · obtain ⟨n, hn⟩ := mem_curveLine_two.1 hκ
    exact key _ (hX.imp_left fun h => ⟨by linarith, h⟩) n hn
  · obtain ⟨n, hn⟩ := mem_curveLine_three.1 hκ
    exact key _ (hy.imp_left fun h => ⟨by linarith, h⟩) n hn

/-- Every point off the curves is a translate of a point of a cell. -/
theorem exists_pictureCell {x : ℝ × ℝ} (hx : x ∉ pictureCurves) :
    ∃ c, ∃ y ∈ pictureCell c, IsTranslate x y := by
  have h : ∀ κ, x ∉ curveLine κ := fun κ hκ => hx (mem_iUnion.2 ⟨κ, hκ⟩)
  let u := x.1 - sideways x.2
  let v := x.2 - upright u
  have hu := Int.floor_le u
  have hu' := Int.lt_floor_add_one u
  have hu0 : (⌊u⌋ : ℝ) ≠ u := fun e => h 0 (mem_curveLine_zero.2 ⟨_, e.symm⟩)
  have hv := Int.floor_le v
  have hv' := Int.lt_floor_add_one v
  have hv0 : (⌊v⌋ : ℝ) ≠ v := fun e => h 1 (mem_curveLine_one.2 ⟨_, e.symm⟩)
  have hg : sideways (x.2 - ⌊v⌋) = sideways x.2 := sideways_sub_int _ _
  have hf : upright (x.1 - ⌊u⌋ - sideways (x.2 - ⌊v⌋)) = upright u := by
    rw [hg, sub_right_comm, upright_sub_int]
  have hs : (x.1 - ⌊u⌋ - sideways (x.2 - ⌊v⌋), x.2 - ⌊v⌋) ∈ flatStrip := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hg]
      linarith [lt_of_le_of_ne hu hu0]
    · rw [hg]
      linarith
    · rw [hf]
      linarith [lt_of_le_of_ne hv hv0]
    · rw [hf]
      linarith
  refine ⟨_, (x.1 - ⌊u⌋, x.2 - ⌊v⌋), mem_pictureCell.2 ⟨hs, cellSide_cellAt hs ?_ ?_⟩,
    ⌊u⌋, ⌊v⌋, by simp⟩
  · intro n hn
    exact h 3 (mem_curveLine_three.2 ⟨n + ⌊v⌋, by push_cast; linarith⟩)
  · intro n hn
    exact h 2 (mem_curveLine_two.2 ⟨n + ⌊u⌋, by push_cast; linarith⟩)

/-- A cell in the plane is the same cell in the coordinates `(t, y)`. -/
def pictureCellHomeomorph (c : Fin 4 × Fin 4) : pictureCell c ≃ₜ flatCell c :=
  (shearFst sideways continuous_sideways).symm.subtype fun _ => Iff.rfl

/-- The nine cells are discs. -/
theorem nonempty_homeomorph_pictureCell {c : Fin 4 × Fin 4} (hc : ¬IsOuterCell c) :
    Nonempty (pictureCell c ≃ₜ ball (0 : ℂ) 1) := by
  suffices Nonempty (flatCell c ≃ₜ ball (0 : ℂ) 1) from
    this.map (pictureCellHomeomorph c).trans
  have hg := continuous_sideways
  have hf := continuous_upright
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : c = (0, 1) ∨ c = (1, 1) ∨
      c = (0, 2) ∨ c = (1, 2) ∨ c = (0, 0) ∨ c = (2, 2) ∨ c = (1, 3) ∨ c = (3, 3) ∨ c = (2, 3) := by
    revert hc c
    decide
  · refine nonempty_homeomorph_ball_of_between (lo := fun _ => 0) (hi := fun y => -sideways y)
      (by norm_num) continuous_const (by fun_prop) (fun y hy => ?_) fun p => mem_flatCell_zero_one
    have : sideways y < 0 := by
      rw [sideways_window ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      exact max_lt (by norm_num) ((min_le_right _ _).trans_lt
        ((min_le_left _ _).trans_lt (by linarith [hy.2])))
    linarith
  · refine nonempty_homeomorph_ball_of_between (lo := fun y => max 0 (-sideways y))
      (hi := risingTime) (by norm_num) (by fun_prop) (by unfold risingTime; fun_prop)
      (fun y hy => ?_) fun p => mem_flatCell_one_one
    rw [risingTime, max_lt_iff]
    constructor <;> linarith [hy.1, (sideways_mem y).1]
  · refine nonempty_homeomorph_ball_of_between (lo := fallingTime)
      (hi := fun y => min 1 (1 - sideways y)) (by norm_num) (by unfold fallingTime; fun_prop)
      (by fun_prop) (fun y hy => ?_) fun p => mem_flatCell_zero_two
    have : sideways y < 2 / 21 * (y + 39 / 100) := by
      rw [sideways_window ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      exact max_lt (by linarith [hy.1]) ((min_le_right _ _).trans_lt
        ((min_le_left _ _).trans_lt (by linarith [hy.2])))
    rw [fallingTime, lt_min_iff]
    constructor <;> linarith [hy.1]
  · refine nonempty_homeomorph_ball_of_between
      (lo := fun y => max (fallingTime y) (1 - sideways y)) (hi := fun _ => 1) (by norm_num)
      (by unfold fallingTime; fun_prop) continuous_const (fun y hy => ?_)
      fun p => mem_flatCell_one_two
    have : 0 < sideways y := by
      rw [sideways_window ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      exact lt_max_of_lt_right (lt_min (by norm_num)
        (lt_min (by linarith [hy.1]) (by linarith [hy.2])))
    rw [fallingTime, max_lt_iff]
    constructor <;> linarith [hy.1]
  · refine nonempty_homeomorph_ball_of_between (lo := fun _ => 0) (hi := fun y => -sideways y)
      (by norm_num) continuous_const (by fun_prop) (fun y hy => ?_) fun p => mem_flatCell_zero_zero
    have : sideways y < 0 := by
      rcases le_or_gt y (14 / 25) with h | h
      · rw [sideways_descending ⟨by linarith [hy.1], h⟩]
        linarith [hy.1]
      · rw [sideways_window_succ ⟨h.le, by linarith [hy.2]⟩]
        exact max_lt (by norm_num) ((min_le_right _ _).trans_lt
          ((min_le_left _ _).trans_lt (by linarith [hy.2])))
    linarith
  · let e : {p : ℝ × ℝ | Prod.swap p ∈ flatCell (2, 2)} ≃ₜ flatCell (2, 2) :=
      (Homeomorph.prodComm ℝ ℝ).subtype fun _ => Iff.rfl
    refine (nonempty_homeomorph_ball_of_between (a := 71 / 80) (b := 1)
      (lo := fun t => max 0 (upright t)) (hi := fun t => 27 / 50 - 4 / 5 * (1 - t)) (by norm_num)
      (by fun_prop) (by fun_prop) (fun t ht => ?_) fun p => mem_flatCell_two_two).map e.symm.trans
    rw [max_lt_iff]
    constructor <;> linarith [ht.1, (upright_mem t).2]
  · refine nonempty_homeomorph_ball_of_between (lo := fun y => 1 - sideways y)
      (hi := fun y => fallingTime (y - 1)) (by norm_num) (by fun_prop)
      (by unfold fallingTime; fun_prop) (fun y hy => ?_) fun p => mem_flatCell_one_three
    exact one_sub_sideways_lt_fallingTime ⟨hy.1, hy.2.trans (by norm_num)⟩
  · refine nonempty_homeomorph_ball_of_between (lo := fun y => risingTime (y - 1))
      (hi := fun y => 1 - sideways y) (by norm_num) (by unfold risingTime; fun_prop)
      (by fun_prop) (fun y hy => ?_) fun p => mem_flatCell_three_three
    rw [risingTime]
    linarith [hy.2, (sideways_mem y).2]
  · refine nonempty_homeomorph_ball_of_between (lo := fun y => 1 - sideways y)
      (hi := fun y => fallingTime (y - 1)) (by norm_num) (by fun_prop)
      (by unfold fallingTime; fun_prop) (fun y hy => ?_) fun p => mem_flatCell_two_three
    exact one_sub_sideways_lt_fallingTime ⟨(by norm_num : (13721 / 20600 : ℝ) < 1).trans hy.1, hy.2⟩

/-- The region of the base point is connected. -/
theorem isPreconnected_flatCell_outer {c : Fin 4 × Fin 4} (hc : IsOuterCell c) :
    IsPreconnected (flatCell c) := by
  have himage : Prod.snd '' flatCell c = Ioo (0 : ℝ) 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun p hp => ?_) fun y hy => ?_
    · obtain ⟨a, b, -⟩ := (cellSide_of_isOuterCell hc _ _ _).1 hp.2
      exact ⟨a, b⟩
    · obtain ⟨a, b⟩ := hy
      have hg := sideways_mem y
      obtain ⟨g1, g2⟩ := hg
      rcases le_or_gt y (9 / 20) with h | h
      · have : 0 ≤ sideways y := by
          rw [sideways_window ⟨by linarith, by linarith⟩]
          exact le_max_of_le_right (le_min (by norm_num) (le_min (by linarith) (by linarith)))
        refine ⟨(1 / 40, y), ⟨⟨by norm_num, by norm_num, ?_, ?_⟩,
          (cellSide_of_isOuterCell hc _ _ _).2 ⟨a, b, ?_, ?_⟩⟩, rfl⟩
        · rw [upright_low ⟨by norm_num, by norm_num⟩]; linarith
        · rw [upright_low ⟨by norm_num, by norm_num⟩]; linarith
        all_goals linarith
      · refine ⟨(1 / 2, y), ⟨⟨by norm_num, by norm_num, ?_, ?_⟩,
          (cellSide_of_isOuterCell hc _ _ _).2 ⟨a, b, ?_, ?_⟩⟩, rfl⟩
        · rw [upright_middle ⟨by norm_num, by norm_num⟩]; linarith
        · rw [upright_middle ⟨by norm_num, by norm_num⟩]; linarith
        all_goals linarith
  refine isPreconnected_of_slices (isOpen_flatCell c) (himage ▸ isPreconnected_Ioo) fun y => ?_
  refine Set.ordConnected_iff.2 fun s hs r hr _ t ⟨hst, htr⟩ => ?_
  obtain ⟨⟨s0, s1, s2, s3⟩, hs'⟩ := hs
  obtain ⟨⟨r0, r1, r2, r3⟩, hr'⟩ := hr
  obtain ⟨a, b, s4, -⟩ := (cellSide_of_isOuterCell hc _ _ _).1 hs'
  obtain ⟨-, -, -, r5⟩ := (cellSide_of_isOuterCell hc _ _ _).1 hr'
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨⟨by linarith, by linarith, ?_, ?_⟩,
    (cellSide_of_isOuterCell hc _ _ _).2 ⟨a, b, by linarith, by linarith⟩⟩
  · obtain ⟨hy, hy'⟩ := (upright_lt_iff ⟨r0.le, r1.le⟩).1 r2
    refine (upright_lt_iff ht).2 ⟨hy, ?_⟩
    rcases le_or_gt y (9 / 20) with h | h
    · refine Or.inr (Or.inl ?_)
      rcases hy' with h' | h' | h'
      · linarith
      · linarith
      · rw [fallingTime] at h'
        have : 2 / 21 * (y + 39 / 100) ≤ sideways y := by
          rw [sideways_window ⟨by linarith, by linarith⟩]
          exact le_max_of_le_right (le_min (by linarith) (le_min (by linarith) (by linarith)))
        linarith
    · exact Or.inl h
  · have key : y - 1 < upright t := by
      refine (lt_upright_iff ht).2 ?_
      obtain h | ⟨-, h, -⟩ := (lt_upright_iff ⟨s0.le, s1.le⟩).1
        (show y - 1 < upright s by linarith)
      · exact Or.inl h
      obtain h' | ⟨h', -, h''⟩ := (lt_upright_iff ⟨r0.le, r1.le⟩).1
        (show y - 1 < upright r by linarith)
      · exact Or.inl h'
      · exact Or.inr ⟨h', by linarith, by linarith⟩
    linarith

/-- The cells of the picture are connected. -/
theorem isPreconnected_pictureCell (c : Fin 4 × Fin 4) : IsPreconnected (pictureCell c) := by
  by_cases hc : IsOuterCell c
  · exact (Homeomorph.isPreconnected_preimage _).2 (isPreconnected_flatCell_outer hc)
  · obtain ⟨e⟩ := nonempty_homeomorph_pictureCell hc
    have : PreconnectedSpace (ball (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_ball _ _).isPreconnected
    have := e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
    exact isPreconnected_iff_preconnectedSpace.2 this

/-- The cells are open. -/
theorem isOpen_pictureCell (c : Fin 4 × Fin 4) : IsOpen (pictureCell c) :=
  (isOpen_flatCell c).preimage (Homeomorph.continuous _)

/-- The cells of the region of the base point are one set. -/
theorem pictureCell_eq_of_isOuterCell {c c' : Fin 4 × Fin 4} (hc : IsOuterCell c)
    (hc' : IsOuterCell c') : pictureCell c = pictureCell c' :=
  congrArg (_ ⁻¹' ·) (congrArg (flatStrip ∩ ·) (Set.ext fun _ =>
    (cellSide_of_isOuterCell hc _ _ _).trans (cellSide_of_isOuterCell hc' _ _ _).symm))

/-- Translates in two cells are in one. -/
theorem cell_eq_of_isTranslate {c c' : Fin 4 × Fin 4} {x y : ℝ × ℝ} (hx : x ∈ pictureCell c)
    (hy : y ∈ pictureCell c') (h : IsTranslate x y) :
    c = c' ∨ IsOuterCell c ∧ IsOuterCell c' := by
  obtain rfl := eq_of_isTranslate hx hy h
  obtain ⟨⟨h0, h1, -, -⟩, hs⟩ := mem_pictureCell.1 hx
  obtain rfl | ⟨hc, hc₀⟩ := eq_cellAt ⟨h0, h1⟩ (sideways_mem _) hs
  all_goals obtain rfl | ⟨hc', hc₀'⟩ :=
    eq_cellAt ⟨h0, h1⟩ (sideways_mem _) (mem_pictureCell.1 hy).2
  · exact Or.inl rfl
  · exact Or.inr ⟨hc₀', hc'⟩
  · exact Or.inr ⟨hc, hc₀⟩
  · exact Or.inr ⟨hc, hc'⟩

end FloerTheory.BorderedUniqueness

