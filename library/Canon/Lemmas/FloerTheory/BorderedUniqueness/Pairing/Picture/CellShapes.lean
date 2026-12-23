/-
The shapes of the regions of the picture of the diagonal piece.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Picture.Band
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Picture.Crossings
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Picture.ProfileBounds

/-!
# The shapes of the regions

In the coordinates `(t, y)` of the point `(t + g y, y)` the torus without the loops is the strip
`0 < t < 1`, `f t < y < f t + 1`, cut by the axes `y ∈ ℤ` and `t + g y ∈ ℤ`.  A cell is one of the
pieces, named as in the diagonal piece.  Nine of them lie between two graphs, so are discs.

## Main definitions

* `FloerTheory.BorderedUniqueness.flatCell`: a cell in the coordinates `(t, y)`.
* `FloerTheory.BorderedUniqueness.pictureCell`: a cell in the plane.
-/

open Set Metric FloerTheory.DiagonalPiece

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The conditions that single a cell out in the strip; `γ` is the value of `g` at the height. -/
def CellSide (c : Fin 4 × Fin 4) (t y γ : ℝ) : Prop :=
  if c = (0, 1) then y < 0 ∧ t + γ < 0
  else if c = (1, 1) then y < 0 ∧ t < 1 / 2 ∧ 0 < t + γ
  else if c = (0, 2) then y < 0 ∧ 1 / 2 < t ∧ t + γ < 1
  else if c = (1, 2) then y < 0 ∧ 1 < t + γ
  else if c = (0, 0) then 0 < y ∧ y < 1 ∧ t + γ < 0
  else if c = (2, 2) then 0 < y ∧ y < 3 / 5 ∧ 1 < t + γ
  else if c = (1, 3) then 3 / 5 < y ∧ y < 1 ∧ 1 < t + γ
  else if c = (3, 3) then 1 < y ∧ t + γ < 1
  else if c = (2, 3) then 1 < y ∧ 1 < t + γ
  else 0 < y ∧ y < 1 ∧ 0 < t + γ ∧ t + γ < 1

/-- The torus without the loops, as a strip. -/
def flatStrip : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ upright p.1 < p.2 ∧ p.2 < upright p.1 + 1}

/-- A cell in the coordinates `(t, y)`. -/
def flatCell (c : Fin 4 × Fin 4) : Set (ℝ × ℝ) :=
  flatStrip ∩ {p | CellSide c p.1 p.2 (sideways p.2)}

/-- A cell in the plane. -/
def pictureCell (c : Fin 4 × Fin 4) : Set (ℝ × ℝ) :=
  (shearFst sideways continuous_sideways).symm ⁻¹' flatCell c

/-- The cells of the region of the base point are one. -/
theorem cellSide_of_isOuterCell {c : Fin 4 × Fin 4} (hc : IsOuterCell c) (t y γ : ℝ) :
    CellSide c t y γ ↔ 0 < y ∧ y < 1 ∧ 0 < t + γ ∧ t + γ < 1 := by
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j <;> simp_all [CellSide, IsOuterCell]

/-- The cells are open. -/
theorem isOpen_flatCell (c : Fin 4 × Fin 4) : IsOpen (flatCell c) := by
  have h := continuous_sideways
  have h' := continuous_upright
  refine ((isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (h'.comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd ((h'.comp continuous_fst).add continuous_const))))).inter ?_
  unfold CellSide
  split_ifs <;>
    repeat' first
      | apply IsOpen.and
      | exact isOpen_lt (by fun_prop) (by fun_prop)

/-- A point between zero and a quarter of the period where `f` is below a negative height rises
later. -/
theorem lt_risingTime_of_upright_lt {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ≤ 9 / 20)
    (ht' : t < 23 / 25) (h : upright t < y) : t < risingTime y := by
  obtain ⟨-, h | h | h⟩ := (upright_lt_iff ht).1 h
  · linarith
  · exact h
  · rw [fallingTime] at h
    linarith

/-- The cell `(0, 1)` lies between two graphs. -/
theorem mem_flatCell_zero_one {p : ℝ × ℝ} : p ∈ flatCell (0, 1) ↔
    p.2 ∈ Ioo (-(39 / 100) : ℝ) (-(67 / 200)) ∧ p.1 ∈ Ioo (0 : ℝ) (-sideways p.2) := by
  obtain ⟨t, y⟩ := p
  have hg := sideways_mem y
  constructor
  · rintro ⟨⟨h0, h1, h2, -⟩, h3, h4⟩
    obtain ⟨hy, -⟩ := (upright_lt_iff ⟨h0.le, h1.le⟩).1 h2
    refine ⟨⟨hy, ?_⟩, h0, by linarith⟩
    by_contra hcon
    have : (0 : ℝ) ≤ sideways y := by
      rw [sideways_window ⟨by linarith, by linarith⟩]
      exact le_max_of_le_right (le_min (by norm_num) (le_min (by linarith) (by linarith)))
    linarith
  · rintro ⟨⟨hy1, hy2⟩, h0, h1⟩
    have ht : t < 1 / 20 := by linarith [hg.1]
    refine ⟨⟨h0, by linarith, ?_, ?_⟩, show y < 0 ∧ t + sideways y < 0 from
      ⟨by linarith, by linarith⟩⟩ <;>
      rw [upright_low ⟨h0.le, ht.le⟩] <;> linarith

/-- The cell `(1, 1)` lies between two graphs. -/
theorem mem_flatCell_one_one {p : ℝ × ℝ} : p ∈ flatCell (1, 1) ↔
    p.2 ∈ Ioo (-(39 / 100) : ℝ) 0 ∧ p.1 ∈ Ioo (max 0 (-sideways p.2)) (risingTime p.2) := by
  obtain ⟨t, y⟩ := p
  constructor
  · rintro ⟨⟨h0, h1, h2, -⟩, h3, h4, h5⟩
    exact ⟨⟨((upright_lt_iff ⟨h0.le, h1.le⟩).1 h2).1, h3⟩, max_lt h0 (by linarith),
      lt_risingTime_of_upright_lt ⟨h0.le, h1.le⟩ (by linarith) (by linarith) h2⟩
  · rintro ⟨⟨hy1, hy2⟩, h, h'⟩
    obtain ⟨h0, hg⟩ := max_lt_iff.1 h
    have ht : t < 1 / 10 := by rw [risingTime] at h'; linarith
    refine ⟨⟨h0, by linarith, (upright_lt_iff ⟨h0.le, by linarith⟩).2 ⟨hy1, Or.inr (Or.inl h')⟩,
      ?_⟩, show y < 0 ∧ t < 1 / 2 ∧ 0 < t + sideways y from ⟨hy2, by linarith, by linarith⟩⟩
    linarith [(upright_mem t).1]

/-- The cell `(0, 2)` lies between two graphs. -/
theorem mem_flatCell_zero_two {p : ℝ × ℝ} : p ∈ flatCell (0, 2) ↔
    p.2 ∈ Ioo (-(39 / 100) : ℝ) (-(6879 / 20600)) ∧
      p.1 ∈ Ioo (fallingTime p.2) (min 1 (1 - sideways p.2)) := by
  obtain ⟨t, y⟩ := p
  constructor
  · rintro ⟨⟨h0, h1, h2, -⟩, h3, h4, h5⟩
    obtain ⟨hy, h | h | h⟩ := (upright_lt_iff ⟨h0.le, h1.le⟩).1 h2
    · linarith
    · rw [risingTime] at h
      linarith
    refine ⟨⟨hy, ?_⟩, h, lt_min h1 (by linarith)⟩
    by_contra hcon
    rw [fallingTime] at h
    have : 2 / 21 * (y + 39 / 100) ≤ sideways y := by
      rw [sideways_window ⟨by linarith, by linarith⟩]
      exact le_max_of_le_right (le_min (by linarith) (le_min (by linarith) (by linarith)))
    linarith
  · rintro ⟨⟨hy1, hy2⟩, h, h'⟩
    obtain ⟨h1, hg⟩ := lt_min_iff.1 h'
    have ht : 9 / 10 < t := by rw [fallingTime] at h; linarith
    refine ⟨⟨by linarith, h1, (upright_lt_iff ⟨by linarith, h1.le⟩).2 ⟨hy1, Or.inr (Or.inr h)⟩,
      ?_⟩, show y < 0 ∧ 1 / 2 < t ∧ t + sideways y < 1 from
        ⟨by linarith, by linarith, by linarith⟩⟩
    linarith [(upright_mem t).1]

/-- The cell `(1, 2)` lies between two graphs. -/
theorem mem_flatCell_one_two {p : ℝ × ℝ} : p ∈ flatCell (1, 2) ↔
    p.2 ∈ Ioo (-(67 / 200) : ℝ) 0 ∧
      p.1 ∈ Ioo (max (fallingTime p.2) (1 - sideways p.2)) 1 := by
  obtain ⟨t, y⟩ := p
  constructor
  · rintro ⟨⟨h0, h1, h2, -⟩, h3, h4⟩
    have hg := (sideways_mem y).2
    obtain ⟨hy, h | h | h⟩ := (upright_lt_iff ⟨h0.le, h1.le⟩).1 h2
    · linarith
    · rw [risingTime] at h
      linarith
    refine ⟨⟨?_, h3⟩, max_lt h (by linarith), h1⟩
    by_contra hcon
    have : sideways y ≤ 0 := by
      rw [sideways_window ⟨by linarith, by linarith⟩]
      exact max_le (by norm_num) ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
    linarith
  · rintro ⟨⟨hy1, hy2⟩, h, h1⟩
    obtain ⟨h, hg⟩ := max_lt_iff.1 h
    have ht : 1 / 2 < t := by linarith [(sideways_mem y).2]
    refine ⟨⟨by linarith, h1, (upright_lt_iff ⟨by linarith, h1.le⟩).2
      ⟨by linarith, Or.inr (Or.inr h)⟩, ?_⟩,
        show y < 0 ∧ 1 < t + sideways y from ⟨hy2, by linarith⟩⟩
    linarith [(upright_mem t).1]

/-- The cell `(0, 0)` lies between two graphs. -/
theorem mem_flatCell_zero_zero {p : ℝ × ℝ} : p ∈ flatCell (0, 0) ↔
    p.2 ∈ Ioo (27 / 50 : ℝ) (61 / 100) ∧ p.1 ∈ Ioo (0 : ℝ) (-sideways p.2) := by
  obtain ⟨t, y⟩ := p
  have hg := sideways_mem y
  constructor
  · rintro ⟨⟨h0, h1, -, h2⟩, h3, -, h4⟩
    rw [upright_low ⟨h0.le, by linarith [hg.1]⟩] at h2
    refine ⟨⟨?_, by linarith⟩, h0, by linarith⟩
    by_contra hcon
    have : (0 : ℝ) ≤ sideways y := by
      rw [sideways_window ⟨by linarith, by linarith⟩]
      exact le_max_of_le_right (le_min (by norm_num) (le_min (by linarith) (by linarith)))
    linarith
  · rintro ⟨⟨hy1, hy2⟩, h0, h1⟩
    have ht : t < 1 / 20 := by linarith [hg.1]
    refine ⟨⟨h0, by linarith, ?_, ?_⟩,
      show 0 < y ∧ y < 1 ∧ t + sideways y < 0 from ⟨by linarith, by linarith, by linarith⟩⟩ <;>
      rw [upright_low ⟨h0.le, ht.le⟩] <;> linarith

/-- The cell `(2, 2)` lies between two graphs over an interval of the first axis. -/
theorem mem_flatCell_two_two {p : ℝ × ℝ} : p ∈ flatCell (2, 2) ↔
    p.1 ∈ Ioo (71 / 80 : ℝ) 1 ∧
      p.2 ∈ Ioo (max 0 (upright p.1)) (27 / 50 - 4 / 5 * (1 - p.1)) := by
  obtain ⟨t, y⟩ := p
  constructor
  · rintro ⟨⟨h0, h1, h2, -⟩, h3, h4, h5⟩
    have hy : y < 27 / 50 - 4 / 5 * (1 - t) := by
      by_contra hcon
      rcases le_or_gt y (14 / 25) with hy | hy
      · have : sideways y ≤ 1 - t := by
          rw [sideways_window ⟨by linarith, hy⟩]
          refine max_le (by linarith) ((min_le_right _ _).trans ((min_le_right _ _).trans ?_))
          linarith
        linarith
      · have : sideways y ≤ 0 := by
          rw [sideways_window_succ ⟨hy.le, by linarith⟩]
          exact max_le (by norm_num)
            ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
        linarith
    refine ⟨⟨?_, h1⟩, max_lt h3 h2, hy⟩
    by_contra hcon
    have := lt_risingTime_of_upright_lt ⟨h0.le, h1.le⟩ (by linarith) (by linarith) h2
    rw [risingTime] at this
    linarith [(sideways_mem y).2]
  · rintro ⟨⟨ht, h1⟩, h, hy⟩
    obtain ⟨h0, h2⟩ := max_lt_iff.1 h
    have hg : 1 - t < sideways y := by
      rw [sideways_window ⟨by linarith, by linarith⟩]
      exact lt_max_of_lt_right (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
    refine ⟨⟨by linarith, h1, h2, by linarith [(upright_mem t).1]⟩,
      show 0 < y ∧ y < 3 / 5 ∧ 1 < t + sideways y from ⟨h0, by linarith, by linarith⟩⟩

/-- The cell `(3, 3)` lies between two graphs. -/
theorem mem_flatCell_three_three {p : ℝ × ℝ} : p ∈ flatCell (3, 3) ↔
    p.2 ∈ Ioo (1 : ℝ) (29 / 20) ∧
      p.1 ∈ Ioo (risingTime (p.2 - 1)) (1 - sideways p.2) := by
  obtain ⟨t, y⟩ := p
  constructor
  · rintro ⟨⟨h0, h1, -, h2⟩, h3, h4⟩
    have h2' : y - 1 < upright t := by linarith
    obtain h | ⟨h, h', -⟩ := (lt_upright_iff ⟨h0.le, h1.le⟩).1 h2'
    · linarith
    · exact ⟨⟨h3, by linarith⟩, h', by linarith⟩
  · rintro ⟨⟨hy1, hy2⟩, h, h'⟩
    have hg : 2 / 21 * (y - 1 + 39 / 100) ≤ sideways y := by
      rw [sideways_window_succ ⟨by linarith, by linarith⟩]
      exact le_max_of_le_right (le_min (by linarith) (le_min (by linarith) (by linarith)))
    have h0 : 0 < t := by rw [risingTime] at h; linarith
    refine ⟨⟨h0, by linarith, by linarith [(upright_mem t).2], ?_⟩,
      show 1 < y ∧ t + sideways y < 1 from ⟨hy1, by linarith⟩⟩
    have := (lt_upright_iff (y := y - 1) ⟨h0.le, by linarith⟩).2
      (Or.inr ⟨by linarith, h, by rw [fallingTime]; linarith⟩)
    linarith

/-- The cell `(2, 3)` lies between two graphs. -/
theorem mem_flatCell_two_three {p : ℝ × ℝ} : p ∈ flatCell (2, 3) ↔
    p.2 ∈ Ioo (1 : ℝ) (29 / 20) ∧
      p.1 ∈ Ioo (1 - sideways p.2) (fallingTime (p.2 - 1)) := by
  obtain ⟨t, y⟩ := p
  constructor
  · rintro ⟨⟨h0, h1, -, h2⟩, h3, h4⟩
    have h2' : y - 1 < upright t := by linarith
    obtain h | ⟨h, -, h'⟩ := (lt_upright_iff ⟨h0.le, h1.le⟩).1 h2'
    · linarith
    · exact ⟨⟨h3, by linarith⟩, by linarith, h'⟩
  · rintro ⟨⟨hy1, hy2⟩, h, h'⟩
    have hg := (sideways_mem y).2
    have h1 : t < 1 := by rw [fallingTime] at h'; linarith
    refine ⟨⟨by linarith, h1, by linarith [(upright_mem t).2], ?_⟩,
      show 1 < y ∧ 1 < t + sideways y from ⟨hy1, by linarith⟩⟩
    have := (lt_upright_iff (y := y - 1) ⟨by linarith, h1.le⟩).2
      (Or.inr ⟨by linarith, by rw [risingTime]; linarith, h'⟩)
    linarith

/-- Above the height `13721 / 20600` the falling of `f` is later than the axis. -/
theorem one_sub_sideways_lt_fallingTime {y : ℝ} (h : y ∈ Ioo (13721 / 20600 : ℝ) (29 / 20)) :
    1 - sideways y < fallingTime (y - 1) := by
  obtain ⟨h1, h2⟩ := h
  have : 2 / 21 * (y - 1 + 39 / 100) < sideways y := by
    rw [sideways_window_succ ⟨by linarith, by linarith⟩]
    exact lt_max_of_lt_right (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  rw [fallingTime]
  linarith

/-- The cell `(1, 3)` lies between two graphs. -/
theorem mem_flatCell_one_three {p : ℝ × ℝ} : p ∈ flatCell (1, 3) ↔
    p.2 ∈ Ioo (13721 / 20600 : ℝ) 1 ∧
      p.1 ∈ Ioo (1 - sideways p.2) (fallingTime (p.2 - 1)) := by
  obtain ⟨t, y⟩ := p
  constructor
  · rintro ⟨⟨h0, h1, -, h2⟩, h3, h4, h5⟩
    have hy : 61 / 100 < y := by
      by_contra hcon
      have : sideways y ≤ 0 := by
        rcases le_or_gt y (14 / 25) with hy | hy
        · rw [sideways_window ⟨by linarith, hy⟩]
          exact max_le (by norm_num)
            ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
        · rw [sideways_window_succ ⟨hy.le, by linarith⟩]
          exact max_le (by norm_num)
            ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
      linarith
    have h2' : y - 1 < upright t := by linarith
    obtain h | ⟨-, -, h⟩ := (lt_upright_iff ⟨h0.le, h1.le⟩).1 h2'
    · linarith
    refine ⟨⟨?_, h4⟩, by linarith, h⟩
    by_contra hcon
    rw [fallingTime] at h
    have : sideways y ≤ 2 / 21 * (y - 1 + 39 / 100) := by
      rw [sideways_window_succ ⟨by linarith, by linarith⟩]
      exact max_le (by linarith) ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
    linarith
  · rintro ⟨⟨hy1, hy2⟩, h, h'⟩
    have hg := (sideways_mem y).2
    have h1 : t < 1 := by rw [fallingTime] at h'; linarith
    have ht : 1 / 2 < t := by linarith
    refine ⟨⟨by linarith, h1, by linarith [(upright_mem t).2], ?_⟩,
      show 3 / 5 < y ∧ y < 1 ∧ 1 < t + sideways y from ⟨by linarith, hy2, by linarith⟩⟩
    have := (lt_upright_iff (y := y - 1) ⟨by linarith, h1.le⟩).2
      (Or.inr ⟨by linarith, by rw [risingTime]; linarith, h'⟩)
    linarith

end FloerTheory.BorderedUniqueness
