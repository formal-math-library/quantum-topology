/-
The crossings of the picture of the diagonal piece.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Picture.Coordinates
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Crossings of the picture

Two curves of the picture meet exactly in the translates of the ten points: this comes down to
the zeros of the two profiles and to the solutions of `t + g (f t) ∈ ℤ`.  The loops keep away from
the square round the origin.

## Main results

* `FloerTheory.BorderedUniqueness.isTranslate_of_mem_two`: the points where two curves meet.
* `FloerTheory.BorderedUniqueness.point_unique`: the ten points are different on the torus.
* `FloerTheory.BorderedUniqueness.loop_outside`: the loops keep out of the central square.
-/

open Set BorderedFloer BorderedFloer.CurvePairing FloerTheory.DiagonalPiece

noncomputable section

namespace FloerTheory.BorderedUniqueness

theorem isTranslate_refl (x : ℝ × ℝ) : IsTranslate x x :=
  ⟨0, 0, by simp⟩

theorem IsTranslate.symm {x y : ℝ × ℝ} (h : IsTranslate x y) : IsTranslate y x := by
  obtain ⟨i, j, rfl⟩ := h
  exact ⟨-i, -j, by ext <;> simp⟩

theorem IsTranslate.trans {x y z : ℝ × ℝ} (h : IsTranslate x y) (h' : IsTranslate y z) :
    IsTranslate x z := by
  obtain ⟨i, j, rfl⟩ := h
  obtain ⟨i', j', rfl⟩ := h'
  exact ⟨i' + i, j' + j, by ext <;> push_cast <;> simp [add_assoc]⟩

theorem isTranslate_iff {x y : ℝ × ℝ} :
    IsTranslate x y ↔ (∃ i : ℤ, x.1 = y.1 + i) ∧ ∃ j : ℤ, x.2 = y.2 + j :=
  ⟨fun ⟨i, j, h⟩ => ⟨⟨i, congrArg Prod.fst h⟩, j, congrArg Prod.snd h⟩,
    fun ⟨⟨i, hi⟩, j, hj⟩ => ⟨i, j, Prod.ext hi hj⟩⟩

/-! ### The profiles -/

theorem sideways_sub_int (y : ℝ) (n : ℤ) : sideways (y - n) = sideways y := by
  simpa [sub_eq_add_neg] using sideways_add_int y (-n)

theorem upright_sub_int (t : ℝ) (n : ℤ) : upright (t - n) = upright t := by
  simpa [sub_eq_add_neg] using upright_add_int t (-n)

theorem sideways_middle {y : ℝ} (h : y ∈ Icc (-(13 / 50)) (13 / 50)) : sideways y = 7 / 20 := by
  rw [sideways_eq ⟨by linarith [h.1], by linarith [h.2]⟩]
  refine le_antisymm (max_le (max_le (by norm_num) ?_) (min_le_left _ _)) ?_
  · linarith [h.1]
  · exact le_max_of_le_right (le_min le_rfl (le_min (by linarith [h.1]) (by linarith [h.2])))

theorem upright_middle {t : ℝ} (h : t ∈ Icc (3 / 20) (23 / 25)) : upright t = 9 / 20 := by
  rw [upright_eq ⟨by linarith [h.1], by linarith [h.2]⟩]
  exact le_antisymm (max_le (by norm_num) (min_le_left _ _))
    (le_max_of_le_right (le_min le_rfl (le_min (by linarith [h.1]) (by linarith [h.2]))))

theorem upright_low {t : ℝ} (h : t ∈ Icc (0 : ℝ) (1 / 20)) : upright t = -(39 / 100) := by
  rw [upright_eq ⟨h.1, by linarith [h.2]⟩]
  exact le_antisymm (max_le le_rfl (min_le_of_right_le (min_le_of_left_le (by linarith [h.2]))))
    (le_max_left _ _)

theorem sideways_low {y : ℝ} (h : y ∈ Icc (-(11 / 25)) (-(17 / 50))) :
    sideways y = -(1 / 40) := by
  rw [sideways_eq ⟨by linarith [h.1], by linarith [h.2]⟩]
  refine le_antisymm (max_le (max_le le_rfl ?_) ?_) (le_max_of_le_left (le_max_left _ _))
  · linarith [h.1]
  · exact min_le_of_right_le (min_le_of_left_le (by linarith [h.2]))

theorem sideways_descending {y : ℝ} (h : y ∈ Icc (13 / 50) (14 / 25)) :
    sideways y = -(5 / 4) * (y - 27 / 50) := by
  rcases le_total y (1 / 2) with hy | hy
  · rw [sideways_eq ⟨by linarith [h.1], hy⟩]
    refine le_antisymm (max_le (max_le ?_ ?_) ?_) (le_max_of_le_right (le_min ?_ (le_min ?_ ?_)))
    · linarith
    · linarith [h.1]
    · exact min_le_of_right_le (min_le_right _ _)
    · linarith [h.1]
    · linarith [h.1]
    · exact le_rfl
  · rw [← sideways_sub_int y 1, Int.cast_one,
      sideways_eq ⟨by linarith, by linarith [h.2]⟩]
    refine le_antisymm (max_le (max_le ?_ ?_) ?_) (le_max_of_le_left (le_max_of_le_right ?_))
    · linarith [h.2]
    · linarith
    · exact min_le_of_right_le (min_le_of_left_le (by linarith [h.2]))
    · linarith

theorem sideways_ascending {y : ℝ} (h : y ∈ Icc (-(17 / 50)) (-(53 / 200))) :
    sideways y = 5 * (y + 67 / 200) := by
  rw [sideways_eq ⟨by linarith [h.1], by linarith [h.2]⟩]
  refine le_antisymm (max_le (max_le ?_ ?_) (min_le_of_right_le (min_le_left _ _)))
    (le_max_of_le_right (le_min ?_ (le_min le_rfl ?_)))
  all_goals linarith [h.1, h.2]

theorem upright_rising {t : ℝ} (h : t ∈ Icc (1 / 20) (3 / 20)) :
    upright t = 42 / 5 * (t - 1 / 20) - 39 / 100 := by
  rw [upright_eq ⟨by linarith [h.1], by linarith [h.2]⟩]
  refine le_antisymm (max_le ?_ (min_le_of_right_le (min_le_left _ _)))
    (le_max_of_le_right (le_min ?_ (le_min le_rfl ?_)))
  all_goals linarith [h.1, h.2]

theorem upright_falling {t : ℝ} (h : t ∈ Icc (23 / 25) (1 : ℝ)) :
    upright t = 21 / 2 * (1 - t) - 39 / 100 := by
  rw [upright_eq ⟨by linarith [h.1], h.2⟩]
  refine le_antisymm (max_le ?_ (min_le_of_right_le (min_le_right _ _)))
    (le_max_of_le_right (le_min ?_ (le_min ?_ le_rfl)))
  all_goals linarith [h.1, h.2]

/-- Near `0` the profile `f` stays near its least value. -/
theorem abs_upright_add_le {t : ℝ} (h : |t| ≤ 1 / 20) :
    |upright t + 39 / 100| ≤ 21 / 2 * |t| := by
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at h
    rw [upright_low ⟨h0, h⟩, neg_add_cancel, abs_zero]
    positivity
  · rw [abs_of_nonpos h0] at h ⊢
    rw [← upright_add_int t 1, Int.cast_one, upright_falling ⟨by linarith, by linarith⟩,
      abs_of_nonneg (by linarith)]
    linarith

/-- The profile `g` vanishes at two points of a period. -/
theorem sideways_eq_zero {y : ℝ} (h : y ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (h0 : sideways y = 0) :
    y = -(23 / 50) ∨ y = -(67 / 200) := by
  rw [sideways_eq h] at h0
  rcases lt_trichotomy y (-(23 / 50)) with h1 | h1 | h1
  · have : 0 < sidewaysPeriod y :=
      lt_max_of_lt_left (lt_max_of_lt_right (by linarith))
    linarith
  · exact Or.inl h1
  rcases lt_trichotomy y (-(67 / 200)) with h2 | h2 | h2
  · have : sidewaysPeriod y < 0 :=
      max_lt (max_lt (by norm_num) (by linarith))
        (min_lt_of_right_lt (min_lt_of_left_lt (by linarith)))
    linarith
  · exact Or.inr h2
  · have : 0 < sidewaysPeriod y :=
      lt_max_of_lt_right (lt_min (by norm_num) (lt_min (by linarith) (by linarith [h.2])))
    linarith

/-- The profile `f` vanishes at two points of a period. -/
theorem upright_eq_zero {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) (h0 : upright t = 0) :
    t = 27 / 280 ∨ t = 337 / 350 := by
  rw [upright_eq h] at h0
  rcases lt_trichotomy t (27 / 280) with h1 | h1 | h1
  · have : uprightPeriod t < 0 :=
      max_lt (by norm_num) (min_lt_of_right_lt (min_lt_of_left_lt (by linarith)))
    linarith
  · exact Or.inl h1
  rcases lt_trichotomy t (337 / 350) with h2 | h2 | h2
  · have : 0 < uprightPeriod t :=
      lt_max_of_lt_right (lt_min (by norm_num) (lt_min (by linarith) (by linarith)))
    linarith
  · exact Or.inr h2
  · have : uprightPeriod t < 0 :=
      max_lt (by norm_num) (min_lt_of_right_lt (min_lt_of_right_lt (by linarith)))
    linarith

/-- The upright loop crosses the vertical axis at three points of a period. -/
theorem add_sideways_upright_int {t : ℝ} (h : t ∈ Ico (0 : ℝ) 1) {n : ℤ}
    (hn : t + sideways (upright t) = n) : t = 1 / 40 ∨ t = 71 / 80 ∨ t = 2049 / 2060 := by
  have hg := sideways_mem (upright t)
  have hn0 : (-1 : ℤ) < n := by
    rify
    linarith [h.1, hg.1]
  have hn2 : n < (2 : ℤ) := by
    rify
    linarith [h.2, hg.2]
  rcases le_or_gt t (1 / 20) with h1 | h1
  · rw [upright_low ⟨h.1, h1⟩, sideways_low ⟨by norm_num, by norm_num⟩] at hn
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · left; push_cast at hn; linarith
    · push_cast at hn; linarith
  have hn1 : n = 1 := by
    by_contra hne
    obtain rfl : n = 0 := by omega
    push_cast at hn
    linarith [hg.1]
  subst hn1
  push_cast at hn
  rcases le_or_gt t (23 / 25) with h2 | h2
  · rw [upright_middle ⟨by linarith [hg.2], h2⟩,
      sideways_descending ⟨by norm_num, by norm_num⟩] at hn
    right; left; linarith
  right; right
  rw [upright_falling ⟨h2.le, h.2.le⟩] at hn hg
  rcases le_or_gt (21 / 2 * (1 - t) - 39 / 100) (-(17 / 50)) with h3 | h3
  · rw [sideways_low ⟨by linarith [h.2], h3⟩] at hn
    linarith [h.2]
  rcases le_or_gt (21 / 2 * (1 - t) - 39 / 100) (-(53 / 200)) with h4 | h4
  · rw [sideways_ascending ⟨h3.le, h4⟩] at hn
    linarith
  exfalso
  rcases le_or_gt (21 / 2 * (1 - t) - 39 / 100) (13 / 50) with h5 | h5
  · have h6 : sideways (21 / 2 * (1 - t) - 39 / 100) = 7 / 20 := by
      rcases le_or_gt (-(13 / 50)) (21 / 2 * (1 - t) - 39 / 100) with h7 | h7
      · exact sideways_middle ⟨h7, h5⟩
      · rw [sideways_eq ⟨by linarith, by linarith⟩]
        exact le_antisymm (max_le (max_le (by norm_num) (by linarith)) (min_le_left _ _))
          (le_max_of_le_right (le_min le_rfl (le_min (by linarith) (by linarith))))
    linarith
  · rw [sideways_descending ⟨h5.le, by linarith⟩] at hn
    linarith

/-! ### The curves -/

theorem mem_curveLine_zero {x : ℝ × ℝ} :
    x ∈ curveLine 0 ↔ ∃ n : ℤ, x.1 - sideways x.2 = n :=
  Iff.rfl

theorem mem_curveLine_one {x : ℝ × ℝ} :
    x ∈ curveLine 1 ↔ ∃ n : ℤ, x.2 - upright (x.1 - sideways x.2) = n := by
  simp [curveLine, curveCoord, shears, shearSnd, shearFst]

theorem mem_curveLine_two {x : ℝ × ℝ} : x ∈ curveLine 2 ↔ ∃ n : ℤ, x.1 = n :=
  Iff.rfl

theorem mem_curveLine_three {x : ℝ × ℝ} : x ∈ curveLine 3 ↔ ∃ n : ℤ, x.2 = n :=
  Iff.rfl

/-- The shears commute with the translations of the lattice. -/
theorem shears_add_int (r : ℝ) (x : ℝ × ℝ) (i j : ℤ) :
    shears r (x + ((i : ℝ), (j : ℝ))) = shears r x + ((i : ℝ), (j : ℝ)) := by
  have h : x.2 + (j : ℝ) + (1 - r) * upright x.1 = x.2 + (1 - r) * upright x.1 + j := by ring
  simp only [shears, shearSnd, shearFst, Homeomorph.trans_apply, Homeomorph.coe_prodComm,
    Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, Prod.swap_prod_mk, Prod.fst_add, Prod.snd_add,
    Prod.fst_swap, Prod.snd_swap, upright_add_int, h, sideways_add_int]
  ext <;> simp
  ring

/-- The value of the isotopy. -/
theorem shears_apply (r : ℝ) (x : ℝ × ℝ) :
    shears r x = (x.1 + (1 - r) * sideways (x.2 + (1 - r) * upright x.1),
      x.2 + (1 - r) * upright x.1) := by
  simp [shears, shearSnd, shearFst]

/-- At the time one the isotopy is the identity. -/
theorem shears_one (x : ℝ × ℝ) : shears 1 x = x := by
  simp [shears_apply]

/-- The isotopy is continuous jointly. -/
theorem continuous_shears : Continuous fun p : ℝ × (ℝ × ℝ) => shears p.1 p.2 := by
  simp only [shears_apply]
  have := continuous_sideways
  have := continuous_upright
  fun_prop

/-- A translation of the lattice is one in the coordinates along a curve. -/
theorem curveCoord_add_int (κ : Fin 4) (x : ℝ × ℝ) (i j : ℤ) :
    curveCoord κ (x + ((i : ℝ), (j : ℝ))) =
      curveCoord κ x + (if κ = 0 ∨ κ = 2 then ((j : ℝ), (i : ℝ)) else ((i : ℝ), (j : ℝ))) := by
  fin_cases κ
  · ext <;> simp [curveCoord, shearFst, sideways_add_int]
    ring
  · simpa [curveCoord] using shears_add_int 0 x i j
  · simp [curveCoord]
  · simp [curveCoord]

/-- The inverse coordinates commute with the translations as well. -/
theorem curveCoord_symm_add_int (κ : Fin 4) (x : ℝ × ℝ) (i j : ℤ) :
    (curveCoord κ).symm (x + ((i : ℝ), (j : ℝ))) =
      (curveCoord κ).symm x +
        (if κ = 0 ∨ κ = 2 then ((j : ℝ), (i : ℝ)) else ((i : ℝ), (j : ℝ))) := by
  refine (curveCoord κ).injective ?_
  split_ifs with h
  · rw [Homeomorph.apply_symm_apply, curveCoord_add_int κ _ j i, if_pos h,
      Homeomorph.apply_symm_apply]
  · rw [Homeomorph.apply_symm_apply, curveCoord_add_int κ _ i j, if_neg h,
      Homeomorph.apply_symm_apply]

theorem IsTranslate.curveCoord_symm {x y : ℝ × ℝ} (h : IsTranslate x y) (κ : Fin 4) :
    IsTranslate ((curveCoord κ).symm x) ((curveCoord κ).symm y) := by
  obtain ⟨i, j, rfl⟩ := h
  rw [curveCoord_symm_add_int]
  split_ifs
  · exact ⟨j, i, rfl⟩
  · exact ⟨i, j, rfl⟩

theorem IsTranslate.curveCoord {x y : ℝ × ℝ} (h : IsTranslate x y) (κ : Fin 4) :
    IsTranslate (BorderedUniqueness.curveCoord κ x) (BorderedUniqueness.curveCoord κ y) := by
  obtain ⟨i, j, rfl⟩ := h
  rw [curveCoord_add_int]
  split_ifs
  · exact ⟨j, i, rfl⟩
  · exact ⟨i, j, rfl⟩

theorem IsTranslate.mem_curveLine_iff {x y : ℝ × ℝ} (h : IsTranslate x y) (κ : Fin 4) :
    x ∈ curveLine κ ↔ y ∈ curveLine κ := by
  suffices ∀ x y : ℝ × ℝ, IsTranslate x y → y ∈ curveLine κ → x ∈ curveLine κ from
    ⟨this y x h.symm, this x y h⟩
  rintro x y hxy ⟨n, hn⟩
  obtain ⟨i, j, e⟩ := hxy.curveCoord_symm κ
  exact ⟨n + j, by rw [e, Prod.snd_add, hn]; simp⟩

theorem curveCoord_mem_curveLine (κ : Fin 4) (t : ℝ) : curveCoord κ (t, 0) ∈ curveLine κ :=
  ⟨0, by simp⟩

/-! ### The points -/

/-- The curves at the eight crossings. -/
theorem curveOf_pathIndex : ∀ i : Fin 8,
    (curveOf (Sum.inl (pathIndex.symm i)) false, curveOf (Sum.inl (pathIndex.symm i)) true) =
      (![(0, 2), (1, 3), (1, 2), (0, 3), (1, 2), (0, 2), (1, 3), (1, 2)] : Fin 8 → Fin 4 × Fin 4)
        i := by
  decide

/-- The ten points in the plane. -/
def pointPosition (P : PicturePoint) : ℚ × ℚ :=
  Sum.elim
    (fun q => ![(0, 27 / 50), (25 / 56, 0), (0, 61 / 100), (7 / 20, 0), (0, 9 / 20), (0, 133 / 200),
      (219 / 700, 0), (0, 13721 / 20600)] (pathIndex q))
    (fun o => if o = 0 then (-(1 / 40), -(39 / 100)) else (0, 0)) P

/-- The centres of the charts. -/
theorem chartMap_zero (P : PicturePoint) :
    chartMap P 0 = (((pointPosition P).1 : ℝ), ((pointPosition P).2 : ℝ)) := by
  rcases P with q | o
  · obtain ⟨i, rfl⟩ := pathIndex.symm.surjective q
    have h := congrArg Prod.snd (curveOf_pathIndex i)
    simp only [chartMap, reduceCtorEq, if_false, Complex.zero_re, Complex.zero_im, zero_smul,
      add_zero, smul_zero] at h ⊢
    rw [h]
    fin_cases i <;>
      simp [pointPosition, pointParam, curveCoord]
  · fin_cases o
    · have hf := upright_low (t := 0) (by norm_num)
      have hg := sideways_low (y := -(39 / 100)) (by norm_num)
      simp [chartMap, pointPosition, shears, shearSnd, shearFst, hf, hg]
    · simp [chartMap, pointPosition, curveOf, pointParam, curveCoord]

/-- A point of the plane at the position of a point of the picture. -/
theorem isTranslate_chartMap_zero {x : ℝ × ℝ} (P : PicturePoint)
    (h1 : ∃ i : ℤ, x.1 = ((pointPosition P).1 : ℝ) + i)
    (h2 : ∃ j : ℤ, x.2 = ((pointPosition P).2 : ℝ) + j) : IsTranslate x (chartMap P 0) := by
  rw [chartMap_zero]
  exact isTranslate_iff.2 ⟨h1, h2⟩

theorem pointPosition_injective : ∀ P Q : PicturePoint,
    Int.fract (pointPosition P).1 = Int.fract (pointPosition Q).1 →
    Int.fract (pointPosition P).2 = Int.fract (pointPosition Q).2 → P = Q := by
  decide +kernel

/-- The ten points are different on the torus. -/
theorem point_unique {P Q : PicturePoint} (h : IsTranslate (chartMap P 0) (chartMap Q 0)) :
    P = Q := by
  obtain ⟨⟨i, hi⟩, j, hj⟩ := isTranslate_iff.1 h
  simp only [chartMap_zero] at hi hj
  have hi' : (pointPosition P).1 = (pointPosition Q).1 + i := by exact_mod_cast hi
  have hj' : (pointPosition P).2 = (pointPosition Q).2 + j := by exact_mod_cast hj
  refine pointPosition_injective P Q ?_ ?_
  · rw [hi', Int.fract_add_intCast]
  · rw [hj', Int.fract_add_intCast]

theorem exists_point_zero_two {x : ℝ × ℝ} (h : x ∈ curveLine 0) (h' : x ∈ curveLine 2) :
    ∃ P, IsTranslate x (chartMap P 0) ∧ curveOf P false = 0 ∧ curveOf P true = 2 := by
  obtain ⟨n, hn⟩ := mem_curveLine_zero.1 h
  obtain ⟨m, hm⟩ := mem_curveLine_two.1 h'
  have hg := sideways_mem x.2
  have hk : m - n = 0 := by
    have h1 : (-1 : ℤ) < m - n := by rify; linarith [hg.1]
    have h2 : m - n < (1 : ℤ) := by rify; linarith [hg.2]
    omega
  have h0 : sideways (x.2 - ⌊x.2 + 1 / 2⌋) = 0 := by
    rw [sideways_sub_int]
    have : (m : ℝ) = n := by exact_mod_cast sub_eq_zero.1 hk
    linarith
  have hl := Int.floor_le (x.2 + 1 / 2)
  have hu := Int.lt_floor_add_one (x.2 + 1 / 2)
  rcases sideways_eq_zero ⟨by linarith, by linarith⟩ h0 with hy | hy
  · refine ⟨Sum.inl (pathIndex.symm 0), isTranslate_chartMap_zero _ ⟨m, ?_⟩
      ⟨⌊x.2 + 1 / 2⌋ - 1, ?_⟩, by decide, by decide⟩
    all_goals simp [pointPosition]; linarith
  · refine ⟨Sum.inl (pathIndex.symm 5), isTranslate_chartMap_zero _ ⟨m, ?_⟩
      ⟨⌊x.2 + 1 / 2⌋ - 1, ?_⟩, by decide, by decide⟩
    all_goals simp [pointPosition]; linarith

theorem exists_point_one_two {x : ℝ × ℝ} (h : x ∈ curveLine 1) (h' : x ∈ curveLine 2) :
    ∃ P, IsTranslate x (chartMap P 0) ∧ curveOf P false = 1 ∧ curveOf P true = 2 := by
  obtain ⟨n, hn⟩ := mem_curveLine_one.1 h
  obtain ⟨m, hm⟩ := mem_curveLine_two.1 h'
  set u := x.1 - sideways x.2 with hu
  have hfu : upright (Int.fract u) = x.2 - n := by
    rw [← Int.self_sub_floor, upright_sub_int]
    linarith
  have hgu : Int.fract u + sideways (upright (Int.fract u)) = ((m - ⌊u⌋ : ℤ) : ℝ) := by
    rw [hfu, sideways_sub_int, ← Int.self_sub_floor]
    push_cast
    linarith
  rcases add_sideways_upright_int ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩ hgu with e | e | e
  · rw [e, upright_low ⟨by norm_num, by norm_num⟩] at hfu
    refine ⟨Sum.inl (pathIndex.symm 2), isTranslate_chartMap_zero _ ⟨m, ?_⟩ ⟨n - 1, ?_⟩,
      by decide, by decide⟩
    all_goals simp [pointPosition]; linarith
  · rw [e, upright_middle ⟨by norm_num, by norm_num⟩] at hfu
    refine ⟨Sum.inl (pathIndex.symm 4), isTranslate_chartMap_zero _ ⟨m, ?_⟩ ⟨n, ?_⟩,
      by decide, by decide⟩
    all_goals simp [pointPosition]; linarith
  · rw [e, upright_falling ⟨by norm_num, by norm_num⟩] at hfu
    refine ⟨Sum.inl (pathIndex.symm 7), isTranslate_chartMap_zero _ ⟨m, ?_⟩ ⟨n - 1, ?_⟩,
      by decide, by decide⟩
    all_goals simp [pointPosition]; linarith

theorem exists_point_zero_three {x : ℝ × ℝ} (h : x ∈ curveLine 0) (h' : x ∈ curveLine 3) :
    ∃ P, IsTranslate x (chartMap P 0) ∧ curveOf P false = 0 ∧ curveOf P true = 3 := by
  obtain ⟨n, hn⟩ := mem_curveLine_zero.1 h
  obtain ⟨m, hm⟩ := mem_curveLine_three.1 h'
  have h0 : sideways x.2 = 7 / 20 := by
    rw [hm, show (m : ℝ) = 0 + m by simp, sideways_add_int]
    exact sideways_middle ⟨by norm_num, by norm_num⟩
  refine ⟨Sum.inl (pathIndex.symm 3), isTranslate_chartMap_zero _ ⟨n, ?_⟩ ⟨m, ?_⟩, by decide,
    by decide⟩
  all_goals simp [pointPosition]; linarith

theorem exists_point_one_three {x : ℝ × ℝ} (h : x ∈ curveLine 1) (h' : x ∈ curveLine 3) :
    ∃ P, IsTranslate x (chartMap P 0) ∧ curveOf P false = 1 ∧ curveOf P true = 3 := by
  obtain ⟨n, hn⟩ := mem_curveLine_one.1 h
  obtain ⟨m, hm⟩ := mem_curveLine_three.1 h'
  have h0 : sideways x.2 = 7 / 20 := by
    rw [hm, show (m : ℝ) = 0 + m by simp, sideways_add_int]
    exact sideways_middle ⟨by norm_num, by norm_num⟩
  rw [h0, hm] at hn
  set u := x.1 - 7 / 20 with hu
  have hf := upright_mem u
  have hk : m - n = 0 := by
    have h1 : (-1 : ℤ) < m - n := by rify; linarith [hf.1]
    have h2 : m - n < (1 : ℤ) := by rify; linarith [hf.2]
    omega
  have h0' : upright (Int.fract u) = 0 := by
    rw [← Int.self_sub_floor, upright_sub_int]
    have : (m : ℝ) = n := by exact_mod_cast sub_eq_zero.1 hk
    linarith
  have hfl : u - ⌊u⌋ = Int.fract u := Int.self_sub_floor u
  rcases upright_eq_zero ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩ h0' with e | e
  · refine ⟨Sum.inl (pathIndex.symm 1), isTranslate_chartMap_zero _ ⟨⌊u⌋, ?_⟩ ⟨m, ?_⟩, by decide,
      by decide⟩
    all_goals simp [pointPosition]; linarith
  · refine ⟨Sum.inl (pathIndex.symm 6), isTranslate_chartMap_zero _ ⟨⌊u⌋ + 1, ?_⟩ ⟨m, ?_⟩,
      by decide, by decide⟩
    all_goals simp [pointPosition]; linarith

theorem exists_point_zero_one {x : ℝ × ℝ} (h : x ∈ curveLine 0) (h' : x ∈ curveLine 1) :
    ∃ P, IsTranslate x (chartMap P 0) ∧ curveOf P false = 0 ∧ curveOf P true = 1 := by
  obtain ⟨n, hn⟩ := mem_curveLine_zero.1 h
  obtain ⟨m, hm⟩ := mem_curveLine_one.1 h'
  rw [hn, show (n : ℝ) = 0 + n by simp, upright_add_int,
    upright_low ⟨le_rfl, by norm_num⟩] at hm
  have hg : sideways x.2 = -(1 / 40) := by
    rw [show x.2 = -(39 / 100) + m by linarith, sideways_add_int]
    exact sideways_low ⟨by norm_num, by norm_num⟩
  refine ⟨Sum.inr 0, isTranslate_chartMap_zero _ ⟨n, ?_⟩ ⟨m, ?_⟩, by decide, by decide⟩
  all_goals simp [pointPosition]; linarith

theorem exists_point_two_three {x : ℝ × ℝ} (h : x ∈ curveLine 2) (h' : x ∈ curveLine 3) :
    ∃ P, IsTranslate x (chartMap P 0) ∧ curveOf P false = 2 ∧ curveOf P true = 3 := by
  obtain ⟨n, hn⟩ := mem_curveLine_two.1 h
  obtain ⟨m, hm⟩ := mem_curveLine_three.1 h'
  refine ⟨Sum.inr 1, isTranslate_chartMap_zero _ ⟨n, ?_⟩ ⟨m, ?_⟩, by decide, by decide⟩
  all_goals simp [pointPosition]; linarith

/-- Two curves meet only at translates of the ten points. -/
theorem isTranslate_of_mem_two {κ κ' : Fin 4} {x : ℝ × ℝ} (hx : x ∈ curveLine κ)
    (hx' : x ∈ curveLine κ') (hne : κ ≠ κ') :
    ∃ P, IsTranslate x (chartMap P 0) ∧
      ((κ = curveOf P false ∧ κ' = curveOf P true) ∨
        (κ = curveOf P true ∧ κ' = curveOf P false)) := by
  suffices ∀ a b : Fin 4, a < b → x ∈ curveLine a → x ∈ curveLine b →
      ∃ P, IsTranslate x (chartMap P 0) ∧ curveOf P false = a ∧ curveOf P true = b by
    rcases hne.lt_or_gt with h | h
    · obtain ⟨P, hP, ha, hb⟩ := this κ κ' h hx hx'
      exact ⟨P, hP, Or.inl ⟨ha.symm, hb.symm⟩⟩
    · obtain ⟨P, hP, ha, hb⟩ := this κ' κ h hx' hx
      exact ⟨P, hP, Or.inr ⟨hb.symm, ha.symm⟩⟩
  intro a b hab ha hb
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd hab (by decide)
    | exact exists_point_zero_one ha hb
    | exact exists_point_zero_two ha hb
    | exact exists_point_zero_three ha hb
    | exact exists_point_one_two ha hb
    | exact exists_point_one_three ha hb
    | exact exists_point_two_three ha hb

/-- The loops keep out of the square of half side `13 / 50` round each lattice point. -/
theorem loop_outside {κ : Fin 4} (hκ : κ = 0 ∨ κ = 1) {x : ℝ × ℝ} (hx : x ∈ curveLine κ)
    (i j : ℤ) : 13 / 50 ≤ max |x.1 - i| |x.2 - j| := by
  by_contra! h
  obtain ⟨h1, h2⟩ := max_lt_iff.1 h
  obtain ⟨h1l, h1u⟩ := abs_lt.1 h1
  obtain ⟨h2l, h2u⟩ := abs_lt.1 h2
  have hg : sideways x.2 = 7 / 20 := by
    rw [← sideways_sub_int x.2 j]
    exact sideways_middle ⟨h2l.le, h2u.le⟩
  rcases hκ with rfl | rfl
  · obtain ⟨n, hn⟩ := mem_curveLine_zero.1 hx
    have h3 : (-1 : ℤ) < n - i := by rify; linarith
    have h4 : n - i < (0 : ℤ) := by rify; linarith
    omega
  · obtain ⟨n, hn⟩ := mem_curveLine_one.1 hx
    rw [hg, ← upright_sub_int _ (i - 1),
      upright_middle ⟨by push_cast; linarith, by push_cast; linarith⟩] at hn
    have h3 : (-1 : ℤ) < n - j := by rify; linarith
    have h4 : n - j < (0 : ℤ) := by rify; linarith
    omega

end FloerTheory.BorderedUniqueness
