/-
The corners at the points of the picture lie in the cells of the diagonal piece.
-/
import Canon.HeegaardFloer.Hat
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Picture.CellShapes

/-!
# The corners of the picture

Each of the four quarters of the chart at one of the ten points lies, up to a translation of the
lattice, in the cell that the diagonal piece gives to the corner.

## Main statements

* `FloerTheory.BorderedUniqueness.exists_mem_pictureCell_of_mem_sector`: the corners.
-/

open Set Metric HeegaardFloer BorderedFloer BorderedFloer.CurvePairing FloerTheory.DiagonalPiece

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The signs of the coordinates of a point of the quarter `k`. -/
def QuarterSigns (k : ZMod 4) (a b : ℝ) : Prop :=
  (k = 0 ∧ 0 < a ∧ 0 < b) ∨ (k = 1 ∧ a < 0 ∧ 0 < b) ∨ (k = 2 ∧ a < 0 ∧ b < 0) ∨
    (k = 3 ∧ 0 < a ∧ b < 0)

/-- The signs and bounds of a point of a quarter of the unit disc. -/
theorem sector_bounds {k : ZMod 4} {z : ℂ} (hz : z ∈ sector k) :
    |z.re| < 1 ∧ |z.im| < 1 ∧ QuarterSigns k z.re z.im := by
  obtain ⟨hn, hre, him⟩ := hz
  refine ⟨(Complex.abs_re_le_norm z).trans_lt hn, (Complex.abs_im_le_norm z).trans_lt hn, ?_⟩
  obtain rfl | rfl | rfl | rfl := (by decide : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k
  · simp only [show (0 : ZMod 4).val = 0 from rfl, pow_zero, mul_one] at hre him
    exact Or.inl ⟨rfl, hre, him⟩
  · simp only [show (1 : ZMod 4).val = 1 from rfl, pow_one] at hre him
    simp at hre him
    exact Or.inr (Or.inl ⟨rfl, him, hre⟩)
  · simp only [show (2 : ZMod 4).val = 2 from rfl, neg_sq, Complex.I_sq] at hre him
    simp at hre him
    exact Or.inr (Or.inr (Or.inl ⟨rfl, hre, him⟩))
  · simp only [show (3 : ZMod 4).val = 3 from rfl, pow_succ, pow_zero, one_mul] at hre him
    simp at hre him
    exact Or.inr (Or.inr (Or.inr ⟨rfl, him, hre⟩))

/-- A translate of a point is in a cell when its coordinates meet the conditions of the cell. -/
theorem exists_mem_pictureCell {c : Fin 4 × Fin 4} {X Y γ φ : ℝ} (i j : ℤ)
    (hg : sideways Y = γ) (hf : upright (X - γ - i) = φ)
    (h : 0 < X - γ - i ∧ X - γ - i < 1 ∧ φ < Y - j ∧ Y - j < φ + 1)
    (hs : CellSide c (X - γ - i) (Y - j) γ) :
    ∃ y ∈ pictureCell c, IsTranslate (X, Y) y := by
  have he : sideways (Y - j) = γ := by
    rw [← hg, ← sideways_add_int (Y - j) j, sub_add_cancel]
  refine ⟨(X - i, Y - j), ?_, i, j, by simp⟩
  have ht : X - i - sideways (Y - j) = X - γ - i := by rw [he]; ring
  change (X - (i : ℝ) - sideways (Y - j), Y - (j : ℝ)) ∈ flatCell c
  rw [ht]
  exact ⟨⟨h.1, h.2.1, by rw [hf]; exact h.2.2.1, by rw [hf]; exact h.2.2.2⟩,
    by rw [Set.mem_ofPred_eq, he]; exact hs⟩

/-- The corners at the crossing `(0, 0)` of the piece. -/
theorem exists_corner_zero_zero {k : ZMod 4} {a b : ℝ} (ha : |a| < 1 / 100000)
    (hb : |b| < 1 / 100000) (hk : QuarterSigns k a b) :
    ∃ y ∈ pictureCell (pointCell (Sum.inl ⟨(0, 0), by decide⟩) k),
      IsTranslate (-(5 / 4) * a, 27 / 50 + a + b) y := by
  obtain ⟨ha', ha⟩ := abs_lt.1 ha
  obtain ⟨hb', hb⟩ := abs_lt.1 hb
  have hg : sideways (27 / 50 + a + b) = -(5 / 4) * (a + b) := by
    rw [sideways_descending ⟨by linarith, by linarith⟩]
    ring
  obtain ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ := hk
  on_goal 4 => refine exists_mem_pictureCell (-1) 0 hg (upright_falling
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 3 => refine exists_mem_pictureCell (-1) 0 hg (upright_falling
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 2 => refine exists_mem_pictureCell 0 0 hg (upright_low
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 1 => refine exists_mem_pictureCell 0 0 hg (upright_low
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  all_goals first
    | (push_cast; linarith)
    | (simp [CellSide, pointCell, cornerCell]
       repeat' apply And.intro
       all_goals linarith)

/-- The corners at the crossing `(1, 1)` of the piece. -/
theorem exists_corner_one_one {k : ZMod 4} {a b : ℝ} (ha : |a| < 1 / 100000)
    (hb : |b| < 1 / 100000) (hk : QuarterSigns k a b) :
    ∃ y ∈ pictureCell (pointCell (Sum.inl ⟨(1, 1), by decide⟩) k),
      IsTranslate (25 / 56 - a - b, -(42 / 5) * a) y := by
  obtain ⟨ha', ha⟩ := abs_lt.1 ha
  obtain ⟨hb', hb⟩ := abs_lt.1 hb
  have hg : sideways (-(42 / 5) * a) = 7 / 20 := by
    exact sideways_middle ⟨by linarith, by linarith⟩
  obtain ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ := hk
  on_goal 4 => refine exists_mem_pictureCell 0 (-1) hg (upright_rising
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 3 => refine exists_mem_pictureCell 0 (-1) hg (upright_rising
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 2 => refine exists_mem_pictureCell 0 0 hg (upright_rising
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 1 => refine exists_mem_pictureCell 0 0 hg (upright_rising
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  all_goals first
    | (push_cast; linarith)
    | (simp [CellSide, pointCell, cornerCell]
       repeat' apply And.intro
       all_goals linarith)

/-- The corners at the crossing `(0, 1)` of the piece. -/
theorem exists_corner_zero_one {k : ZMod 4} {a b : ℝ} (ha : |a| < 1 / 100000)
    (hb : |b| < 1 / 100000) (hk : QuarterSigns k a b) :
    ∃ y ∈ pictureCell (pointCell (Sum.inl ⟨(0, 1), by decide⟩) k),
      IsTranslate (-a, 61 / 100 + b) y := by
  obtain ⟨ha', ha⟩ := abs_lt.1 ha
  obtain ⟨hb', hb⟩ := abs_lt.1 hb
  have hg : sideways (61 / 100 + b) = -(1 / 40) := by
    rw [← sideways_sub_int (61 / 100 + b) 1]
    exact sideways_low ⟨by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ := hk
  on_goal 4 => refine exists_mem_pictureCell 0 0 hg (upright_low
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 3 => refine exists_mem_pictureCell 0 0 hg (upright_low
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 2 => refine exists_mem_pictureCell 0 1 hg (upright_low
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 1 => refine exists_mem_pictureCell 0 1 hg (upright_low
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  all_goals first
    | (push_cast; linarith)
    | (simp [CellSide, pointCell, cornerCell]
       repeat' apply And.intro
       all_goals linarith)

/-- The corners at the crossing `(1, 2)` of the piece. -/
theorem exists_corner_one_two {k : ZMod 4} {a b : ℝ} (ha : |a| < 1 / 100000)
    (hb : |b| < 1 / 100000) (hk : QuarterSigns k a b) :
    ∃ y ∈ pictureCell (pointCell (Sum.inl ⟨(1, 2), by decide⟩) k),
      IsTranslate (7 / 20 - b, -a) y := by
  obtain ⟨ha', ha⟩ := abs_lt.1 ha
  obtain ⟨hb', hb⟩ := abs_lt.1 hb
  have hg : sideways (-a) = 7 / 20 := by
    exact sideways_middle ⟨by linarith, by linarith⟩
  obtain ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ := hk
  on_goal 4 => refine exists_mem_pictureCell 0 0 hg (upright_low
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 3 => refine exists_mem_pictureCell 0 0 hg (upright_low
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 2 => refine exists_mem_pictureCell (-1) 0 hg (upright_falling
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 1 => refine exists_mem_pictureCell (-1) 0 hg (upright_falling
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  all_goals first
    | (push_cast; linarith)
    | (simp [CellSide, pointCell, cornerCell]
       repeat' apply And.intro
       all_goals linarith)

/-- The corners at the crossing `(2, 3)` of the piece. -/
theorem exists_corner_two_three {k : ZMod 4} {a b : ℝ} (ha : |a| < 1 / 100000)
    (hb : |b| < 1 / 100000) (hk : QuarterSigns k a b) :
    ∃ y ∈ pictureCell (pointCell (Sum.inl ⟨(2, 3), by decide⟩) k),
      IsTranslate (a, 9 / 20 - b) y := by
  obtain ⟨ha', ha⟩ := abs_lt.1 ha
  obtain ⟨hb', hb⟩ := abs_lt.1 hb
  have hg : sideways (9 / 20 - b) = 9 / 80 + 5 / 4 * b := by
    rw [sideways_descending ⟨by linarith, by linarith⟩]
    ring
  obtain ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ := hk
  on_goal 4 => refine exists_mem_pictureCell (-1) 0 hg (upright_middle
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 3 => refine exists_mem_pictureCell (-1) 0 hg (upright_middle
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 2 => refine exists_mem_pictureCell (-1) (-1) hg (upright_middle
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 1 => refine exists_mem_pictureCell (-1) (-1) hg (upright_middle
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  all_goals first
    | (push_cast; linarith)
    | (simp [CellSide, pointCell, cornerCell]
       repeat' apply And.intro
       all_goals linarith)

/-- The corners at the crossing `(0, 2)` of the piece. -/
theorem exists_corner_zero_two {k : ZMod 4} {a b : ℝ} (ha : |a| < 1 / 100000)
    (hb : |b| < 1 / 100000) (hk : QuarterSigns k a b) :
    ∃ y ∈ pictureCell (pointCell (Sum.inl ⟨(0, 2), by decide⟩) k),
      IsTranslate (-(5 * a), 133 / 200 - a + b) y := by
  obtain ⟨ha', ha⟩ := abs_lt.1 ha
  obtain ⟨hb', hb⟩ := abs_lt.1 hb
  have hg : sideways (133 / 200 - a + b) = 5 * (b - a) := by
    rw [← sideways_sub_int _ 1, sideways_ascending ⟨by push_cast; linarith, by push_cast; linarith⟩]
    push_cast
    ring
  obtain ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ := hk
  on_goal 4 => refine exists_mem_pictureCell 0 1 hg (upright_low
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 3 => refine exists_mem_pictureCell 0 1 hg (upright_low
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 2 => refine exists_mem_pictureCell (-1) 1 hg (upright_falling
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 1 => refine exists_mem_pictureCell (-1) 1 hg (upright_falling
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  all_goals first
    | (push_cast; linarith)
    | (simp [CellSide, pointCell, cornerCell]
       repeat' apply And.intro
       all_goals linarith)

/-- The corners at the crossing `(1, 3)` of the piece. -/
theorem exists_corner_one_three {k : ZMod 4} {a b : ℝ} (ha : |a| < 1 / 100000)
    (hb : |b| < 1 / 100000) (hk : QuarterSigns k a b) :
    ∃ y ∈ pictureCell (pointCell (Sum.inl ⟨(1, 3), by decide⟩) k),
      IsTranslate (219 / 700 + a - b, -(21 / 2) * a) y := by
  obtain ⟨ha', ha⟩ := abs_lt.1 ha
  obtain ⟨hb', hb⟩ := abs_lt.1 hb
  have hg : sideways (-(21 / 2) * a) = 7 / 20 := by
    exact sideways_middle ⟨by linarith, by linarith⟩
  obtain ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ := hk
  on_goal 4 => refine exists_mem_pictureCell (-1) 0 hg (upright_falling
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 3 => refine exists_mem_pictureCell (-1) 0 hg (upright_falling
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 2 => refine exists_mem_pictureCell (-1) (-1) hg (upright_falling
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 1 => refine exists_mem_pictureCell (-1) (-1) hg (upright_falling
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  all_goals first
    | (push_cast; linarith)
    | (simp [CellSide, pointCell, cornerCell]
       repeat' apply And.intro
       all_goals linarith)

/-- The corners at the crossing `(0, 3)` of the piece. -/
theorem exists_corner_zero_three {k : ZMod 4} {a b : ℝ} (ha : |a| < 1 / 100000)
    (hb : |b| < 1 / 100000) (hk : QuarterSigns k a b) :
    ∃ y ∈ pictureCell (pointCell (Sum.inl ⟨(0, 3), by decide⟩) k),
      IsTranslate (-(103 / 2) * a, 13721 / 20600 - 21 / 2 * a + b) y := by
  obtain ⟨ha', ha⟩ := abs_lt.1 ha
  obtain ⟨hb', hb⟩ := abs_lt.1 hb
  have hg : sideways (13721 / 20600 - 21 / 2 * a + b) = 11 / 2060 + 5 * (b - 21 / 2 * a) := by
    rw [← sideways_sub_int _ 1, sideways_ascending ⟨by push_cast; linarith, by push_cast; linarith⟩]
    push_cast
    ring
  obtain ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ := hk
  on_goal 4 => refine exists_mem_pictureCell (-1) 1 hg (upright_falling
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 3 => refine exists_mem_pictureCell (-1) 1 hg (upright_falling
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 2 => refine exists_mem_pictureCell (-1) 0 hg (upright_falling
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 1 => refine exists_mem_pictureCell (-1) 0 hg (upright_falling
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  all_goals first
    | (push_cast; linarith)
    | (simp [CellSide, pointCell, cornerCell]
       repeat' apply And.intro
       all_goals linarith)

/-- The corners at the crossing of the loops. -/
theorem exists_corner_loops {k : ZMod 4} {a b : ℝ} (ha : |a| < 1 / 100000)
    (hb : |b| < 1 / 100000) (hk : QuarterSigns k a b) :
    ∃ y ∈ pictureCell (pointCell (Sum.inr 0) k), IsTranslate (shears 0 (-b, -a)) y := by
  obtain ⟨ha', ha⟩ := abs_lt.1 ha
  obtain ⟨hb', hb⟩ := abs_lt.1 hb
  have h : shears 0 (-b, -a) = (-b + sideways (-a + upright (-b)), -a + upright (-b)) := by
    ext <;> simp [shears, shearSnd, shearFst]
  have hpos : 0 < b → upright (-b) = 21 / 2 * b - 39 / 100 := fun hb0 => by
    rw [← upright_add_int (-b) 1, upright_falling ⟨by push_cast; linarith, by push_cast; linarith⟩]
    push_cast
    ring
  have hg : sideways (-a + upright (-b)) = -(1 / 40) := by
    have hf := (upright_mem (-b)).1
    have hf' : upright (-b) < -(38 / 100) := by
      rcases lt_or_ge 0 b with hb0 | hb0
      · rw [hpos hb0]
        linarith
      · rw [upright_low ⟨by linarith, by linarith⟩]
        norm_num
    rw [sideways_window ⟨by linarith, by linarith⟩]
    exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
  rw [h, hg]
  obtain ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ := hk
  on_goal 4 => rw [upright_low ⟨by linarith, by linarith⟩] at hg ⊢
               refine exists_mem_pictureCell 0 (-1) hg (upright_low
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 3 => rw [upright_low ⟨by linarith, by linarith⟩] at hg ⊢
               refine exists_mem_pictureCell 0 0 hg (upright_low
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 2 => rw [hpos hi] at hg ⊢
               refine exists_mem_pictureCell (-1) 0 hg (upright_falling
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  on_goal 1 => rw [hpos hi] at hg ⊢
               refine exists_mem_pictureCell (-1) (-1) hg (upright_falling
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  all_goals first
    | (push_cast; linarith)
    | (simp [CellSide, pointCell, cornerCell, topCorner, topTarget, pointAt, topEnd, sideOf]
       repeat' apply And.intro
       all_goals linarith)

/-- The corners at the crossing of the axes. -/
theorem exists_corner_axes {k : ZMod 4} {a b : ℝ} (ha : |a| < 1 / 4)
    (hb : |b| < 1 / 4) (hk : QuarterSigns k a b) :
    ∃ y ∈ pictureCell (pointCell (Sum.inr 1) k), IsTranslate (-b, -a) y := by
  obtain ⟨ha', ha⟩ := abs_lt.1 ha
  obtain ⟨hb', hb⟩ := abs_lt.1 hb
  have hg : sideways (-a) = 7 / 20 := sideways_middle ⟨by linarith, by linarith⟩
  refine exists_mem_pictureCell (-1) (-1) hg (upright_middle
      ⟨by push_cast; linarith, by push_cast; linarith⟩) ⟨?_, ?_, ?_, ?_⟩ ?_
  all_goals obtain ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ | ⟨rfl, hr, hi⟩ := hk
  all_goals first
    | (push_cast; linarith)
    | (simp [CellSide, pointCell, cornerCell, sideCorner, sideTarget, pointAt, rightEnd, sideOf]
       repeat' apply And.intro
       all_goals linarith)

/-- **The corners of the picture.** -/
theorem exists_mem_pictureCell_of_mem_sector (P : PicturePoint) (k : ZMod 4) :
    ∀ z ∈ sector k, ∃ y ∈ pictureCell (pointCell P k), IsTranslate (chartMap P z) y := by
  intro z hz
  obtain ⟨hre, him, hk⟩ := sector_bounds hz
  have hs : ∀ s : ℝ, 0 < s → |s * z.re| < s ∧ |s * z.im| < s ∧
      QuarterSigns k (s * z.re) (s * z.im) := fun s hs => by
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos hs]
      exact mul_lt_of_lt_one_right hs hre
    · rw [abs_mul, abs_of_pos hs]
      exact mul_lt_of_lt_one_right hs him
    · simpa [QuarterSigns, mul_pos_iff_of_pos_left hs, mul_neg_iff, hs, hs.not_gt] using hk
  obtain ⟨ha, hb, hk'⟩ := hs (1 / 100000) (by norm_num)
  have hsel : ∀ {c : Fin 4 × Fin 4} {x x' : ℝ × ℝ},
      (∃ y ∈ pictureCell c, IsTranslate x y) → x = x' → ∃ y ∈ pictureCell c, IsTranslate x' y :=
    fun h e => e ▸ h
  have hc₂ : curveCoord 2 = Homeomorph.prodComm ℝ ℝ := rfl
  have hc₃ : curveCoord 3 = Homeomorph.refl (ℝ × ℝ) := rfl
  rcases P with ⟨v, hv⟩ | o
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := (by decide : ∀ q : Path, q.1 = (0, 0) ∨
      q.1 = (1, 1) ∨ q.1 = (0, 1) ∨ q.1 = (1, 2) ∨ q.1 = (2, 3) ∨ q.1 = (0, 2) ∨ q.1 = (1, 3) ∨
      q.1 = (0, 3)) ⟨v, hv⟩
    · refine hsel (exists_corner_zero_zero ha hb hk') ?_
      simp only [chartMap, pointScale, if_neg Sum.inl_ne_inr,
        show curveOf (Sum.inl ⟨(0, 0), hv⟩) true = 2 from rfl]
      ext <;> norm_num [hc₂, hc₃,
        show pointVector (Sum.inl ⟨(0, 0), hv⟩) false = (-5 / 4, 1) from rfl,
        show pointVector (Sum.inl ⟨(0, 0), hv⟩) true = (0, 1) from rfl,
        show pointParam (Sum.inl ⟨(0, 0), hv⟩) true = 27 / 50 from rfl] <;> ring
    · refine hsel (exists_corner_one_one ha hb hk') ?_
      simp only [chartMap, pointScale, if_neg Sum.inl_ne_inr,
        show curveOf (Sum.inl ⟨(1, 1), hv⟩) true = 3 from rfl]
      ext <;> norm_num [hc₂, hc₃,
        show pointVector (Sum.inl ⟨(1, 1), hv⟩) false = (-1, -42 / 5) from rfl,
        show pointVector (Sum.inl ⟨(1, 1), hv⟩) true = (-1, 0) from rfl,
        show pointParam (Sum.inl ⟨(1, 1), hv⟩) true = 25 / 56 from rfl] <;> ring
    · refine hsel (exists_corner_zero_one ha hb hk') ?_
      simp only [chartMap, pointScale, if_neg Sum.inl_ne_inr,
        show curveOf (Sum.inl ⟨(0, 1), hv⟩) true = 2 from rfl]
      ext <;> norm_num [hc₂, hc₃,
        show pointVector (Sum.inl ⟨(0, 1), hv⟩) false = (-1, 0) from rfl,
        show pointVector (Sum.inl ⟨(0, 1), hv⟩) true = (0, 1) from rfl,
        show pointParam (Sum.inl ⟨(0, 1), hv⟩) true = 61 / 100 from rfl]
    · refine hsel (exists_corner_one_two ha hb hk') ?_
      simp only [chartMap, pointScale, if_neg Sum.inl_ne_inr,
        show curveOf (Sum.inl ⟨(1, 2), hv⟩) true = 3 from rfl]
      ext <;> norm_num [hc₂, hc₃,
        show pointVector (Sum.inl ⟨(1, 2), hv⟩) false = (0, -1) from rfl,
        show pointVector (Sum.inl ⟨(1, 2), hv⟩) true = (-1, 0) from rfl,
        show pointParam (Sum.inl ⟨(1, 2), hv⟩) true = 7 / 20 from rfl]
      ring
    · refine hsel (exists_corner_two_three ha hb hk') ?_
      simp only [chartMap, pointScale, if_neg Sum.inl_ne_inr,
        show curveOf (Sum.inl ⟨(2, 3), hv⟩) true = 2 from rfl]
      ext <;> norm_num [hc₂, hc₃,
        show pointVector (Sum.inl ⟨(2, 3), hv⟩) false = (1, 0) from rfl,
        show pointVector (Sum.inl ⟨(2, 3), hv⟩) true = (0, -1) from rfl,
        show pointParam (Sum.inl ⟨(2, 3), hv⟩) true = 9 / 20 from rfl]
      ring
    · refine hsel (exists_corner_zero_two ha hb hk') ?_
      simp only [chartMap, pointScale, if_neg Sum.inl_ne_inr,
        show curveOf (Sum.inl ⟨(0, 2), hv⟩) true = 2 from rfl]
      ext <;> norm_num [hc₂, hc₃,
        show pointVector (Sum.inl ⟨(0, 2), hv⟩) false = (-5, -1) from rfl,
        show pointVector (Sum.inl ⟨(0, 2), hv⟩) true = (0, 1) from rfl,
        show pointParam (Sum.inl ⟨(0, 2), hv⟩) true = 133 / 200 from rfl] <;> ring
    · refine hsel (exists_corner_one_three ha hb hk') ?_
      simp only [chartMap, pointScale, if_neg Sum.inl_ne_inr,
        show curveOf (Sum.inl ⟨(1, 3), hv⟩) true = 3 from rfl]
      ext <;> norm_num [hc₂, hc₃,
        show pointVector (Sum.inl ⟨(1, 3), hv⟩) false = (1, -21 / 2) from rfl,
        show pointVector (Sum.inl ⟨(1, 3), hv⟩) true = (-1, 0) from rfl,
        show pointParam (Sum.inl ⟨(1, 3), hv⟩) true = 219 / 700 from rfl] <;> ring
    · refine hsel (exists_corner_zero_three ha hb hk') ?_
      simp only [chartMap, pointScale, if_neg Sum.inl_ne_inr,
        show curveOf (Sum.inl ⟨(0, 3), hv⟩) true = 2 from rfl]
      ext <;> norm_num [hc₂, hc₃,
        show pointVector (Sum.inl ⟨(0, 3), hv⟩) false = (-103 / 2, -21 / 2) from rfl,
        show pointVector (Sum.inl ⟨(0, 3), hv⟩) true = (0, 1) from rfl,
        show pointParam (Sum.inl ⟨(0, 3), hv⟩) true = 13721 / 20600 from rfl] <;> ring
  · fin_cases o
    · refine hsel (exists_corner_loops ha hb hk') ?_
      norm_num [chartMap, pointScale, pointVector]
    · obtain ⟨ha, hb, hk'⟩ := hs (1 / 4) (by norm_num)
      refine hsel (exists_corner_axes ha hb hk') ?_
      ext <;> norm_num [chartMap, pointScale, pointVector, pointParam, curveOf, hc₃]

end FloerTheory.BorderedUniqueness
