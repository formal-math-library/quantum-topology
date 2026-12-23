/-
The lower edge of the stretched cells of a fingered twisted collar.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Window

/-!
# The foot of the stretched cells

The cells of the old diagram above the loop are pushed up above the new curves.  Over a height `t`
the image of the loop is at the height `foot t`: on the crossings it is at the highest of the new
crossings, over the interval of the tip it runs over the tip, and it comes down to the loop only
where the finger does not stand between the two.

## Main definitions

* `FloerTheory.BorderedUniqueness.FingerDrawing.foot`: the lower edge.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.continuousOn_foot`: it is continuous.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.foot_mem`: it is below `1/2`.
-/

open Set

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

variable (n R : ℕ) (θ : ℕ → ℝ)

/-- The height from which the edge descends beyond the tip. -/
def mark : ℝ := if R = n then 1 - (1 - θ n) * width n R θ else tip n R θ + width n R θ

/-- The height of the copy at the last crossing, zero if there is none. -/
def lastH : ℝ := if n = 0 then 0 else copyH (θ n)

/-- The height of the copy at the first crossing, zero if there is none. -/
def firstH : ℝ := if n = 0 then 0 else copyH (θ 1)

/-- The edge after the first crossing. -/
def crest (t : ℝ) : ℝ :=
  max (copyH (min t (θ n))) (min (farH n R θ t)
    (min (top n R θ) (top n R θ * ((θ (R + 1) - t) / (θ (R + 1) - mark n R θ)))))

/-- The edge up to the first crossing. -/
def valley (t : ℝ) : ℝ :=
  if R = 0 then max (lastH n θ * (1 - t / θ 1)) (max (firstH n θ * (t / θ 1))
    (top n R θ * min 1 (min (t / (θ 1 * width n R θ)) ((θ 1 - t) / (θ 1 * (width n R θ / 2))))))
  else max (lastH n θ * (1 - 3 * (t / θ 1))) (max (farH n R θ (θ 1) * (3 * (t / θ 1) - 2)) 0)

/-- The lower edge of the stretched cells. -/
def foot (t : ℝ) : ℝ :=
  if t ≤ θ 1 then valley n R θ t else crest n R θ t

variable {n R : ℕ} {θ : ℕ → ℝ}

theorem copyH_lt_half {t : ℝ} (ht : t < 1) : copyH t < 1 / 2 := by
  unfold copyH
  linarith

theorem copyH_le_copyH {s t : ℝ} (h : s ≤ t) : copyH s ≤ copyH t := by
  unfold copyH
  linarith

namespace IsKnots

variable (h : IsKnots n R θ)
include h

theorem apply_one_pos : 0 < θ 1 :=
  h.zero ▸ h.apply_lt zero_lt_one (Nat.succ_le_succ (Nat.zero_le n))

theorem apply_last_lt_one : θ n < 1 :=
  h.succ_last ▸ h.apply_lt (Nat.lt_succ_self n) le_rfl

theorem farH_le_top {k : ℕ} (hk : k ≤ R) : farH n R θ (θ k) ≤ top n R θ := by
  rw [← h.farH_tip]
  refine h.monotone_farH ?_
  linarith [h.apply_le hk (h.le.trans (Nat.le_succ n)), h.margins.2.2.2.1, h.margins.1]

theorem mark_lt : mark n R θ < θ (R + 1) := by
  obtain ⟨hw, -, -, -, h4, -⟩ := h.margins
  unfold mark
  split_ifs with e
  · subst e
    rw [h.succ_last]
    linarith [mul_pos (sub_pos.2 h.apply_last_lt_one) hw]
  · linarith

theorem tip_add_le_mark : tip n R θ + width n R θ ≤ mark n R θ := by
  obtain ⟨hw, -, h2, -, -, h5, h6, -⟩ := h.margins
  unfold mark
  split_ifs
  · linarith [mul_le_mul_of_nonneg_right (show 1 - θ n ≤ 1 by linarith) hw.le]
  · exact le_rfl

theorem lastH_nonneg : 0 ≤ lastH n θ := by
  unfold lastH copyH
  split_ifs
  exacts [le_rfl, by linarith [h.margins.2.2.2.2.2.2.1]]

theorem lastH_lt_half : lastH n θ < 1 / 2 := by
  unfold lastH
  split_ifs
  exacts [by norm_num, copyH_lt_half h.apply_last_lt_one]

theorem firstH_mem : firstH n θ ∈ Ico (0 : ℝ) (1 / 2) := by
  unfold firstH
  split_ifs with e
  · norm_num
  · refine ⟨?_, copyH_lt_half ?_⟩
    · unfold copyH
      linarith [h.apply_one_pos]
    · exact (h.apply_le (Nat.pos_of_ne_zero e) (Nat.le_succ n)).trans_lt h.apply_last_lt_one

theorem crest_mem {t : ℝ} (ht : 0 ≤ t) : crest n R θ t ∈ Ico (0 : ℝ) (1 / 2) := by
  have h0 := h.margins.2.2.2.2.2.2.1
  refine ⟨le_max_of_le_left ?_, max_lt (copyH_lt_half ?_) ?_⟩
  · unfold copyH
    linarith [le_min ht h0]
  · exact (min_le_right _ _).trans_lt h.apply_last_lt_one
  · exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt h.top_mem.2)

theorem valley_mem {t : ℝ} (ht : t ∈ Icc 0 (θ 1)) : valley n R θ t ∈ Ico (0 : ℝ) (1 / 2) := by
  have h1 := h.apply_one_pos
  have hs : t / θ 1 ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 h1.le, (div_le_one h1).2 ht.2⟩
  have hl := h.lastH_nonneg
  have hl' := h.lastH_lt_half
  obtain ⟨hf, hf'⟩ := h.firstH_mem
  have htop := h.top_mem
  unfold valley
  split_ifs with e
  · refine ⟨le_max_of_le_left (mul_nonneg hl (by linarith [hs.2])), max_lt ?_ (max_lt ?_ ?_)⟩
    · exact (mul_le_of_le_one_right hl (by linarith [hs.1])).trans_lt hl'
    · exact (mul_le_of_le_one_right hf hs.2).trans_lt hf'
    · exact (mul_le_of_le_one_right (by linarith [htop.1]) (min_le_left _ _)).trans_lt htop.2
  · have hb := h.farH_le_top (Nat.pos_of_ne_zero e)
    have hb0 : 0 ≤ farH n R θ (θ 1) := by
      linarith [(h.farH_mem (h.mem_Icc (Nat.succ_le_succ (Nat.zero_le n)))).1]
    refine ⟨le_max_of_le_right (le_max_right _ _), max_lt ?_ (max_lt ?_ (by norm_num))⟩
    · exact (mul_le_of_le_one_right hl (by linarith [hs.1])).trans_lt hl'
    · exact (mul_le_of_le_one_right hb0 (by linarith [hs.2])).trans_lt (hb.trans_lt htop.2)

/-- The edge is below the height `1/2`. -/
theorem foot_mem {t : ℝ} (ht : 0 ≤ t) : foot n R θ t ∈ Ico (0 : ℝ) (1 / 2) := by
  unfold foot
  split_ifs with e
  exacts [h.valley_mem ⟨ht, e⟩, h.crest_mem ht]

/-- Up to its mark the edge is not below the finger. -/
theorem min_le_crest {t : ℝ} (ht : t ≤ mark n R θ) :
    min (farH n R θ t) (top n R θ) ≤ crest n R θ t := by
  refine le_max_of_le_right (le_min (min_le_left _ _) (le_min (min_le_right _ _) ?_))
  refine (min_le_right _ _).trans (le_mul_of_one_le_right (by linarith [h.top_mem.1]) ?_)
  rw [one_le_div₀ (sub_pos.2 h.mark_lt)]
  linarith

/-- Past the interval of the tip the edge is on the copy. -/
theorem crest_of_ge {t : ℝ} (ht : θ (R + 1) ≤ t) (ht0 : 0 ≤ t) :
    crest n R θ t = copyH (min t (θ n)) := by
  refine max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans ?_))
  have : 0 ≤ copyH (min t (θ n)) := by
    unfold copyH
    linarith [le_min ht0 h.margins.2.2.2.2.2.2.1]
  exact (mul_nonpos_of_nonneg_of_nonpos (by linarith [h.top_mem.1])
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [h.mark_lt]))).trans this

/-- Before the interval of the tip the edge is on the far side. -/
theorem crest_of_le {t : ℝ} (ht : t ∈ Icc 0 (θ R)) : crest n R θ t = farH n R θ t := by
  obtain ⟨hw, -, -, h3, -, -, h6, h7, h8, -⟩ := h.margins
  have ht1 : t ∈ Icc (0 : ℝ) 1 :=
    ⟨ht.1, ht.2.trans (h.mem_Icc (h.le.trans (Nat.le_succ n))).2⟩
  have htop : farH n R θ t ≤ top n R θ := by
    rw [← h.farH_tip]
    exact h.monotone_farH (by linarith [ht.2])
  refine le_antisymm (max_le ?_ (min_le_left _ _)) ?_
  · rw [min_eq_left (ht.2.trans h8)]
    exact ((h.copyH_lt_nearH_lt_farH ht1).1.trans (h.copyH_lt_nearH_lt_farH ht1).2).le
  · have := h.min_le_crest (t := t) (by linarith [h.tip_add_le_mark, ht.2])
    rwa [min_eq_left htop] at this

/-- The two parts of the edge agree at the first crossing. -/
theorem valley_one (hn : 1 ≤ n) : valley n R θ (θ 1) = crest n R θ (θ 1) := by
  have h1 := h.apply_one_pos
  have hw := h.margins.1
  unfold valley
  split_ifs with e
  · subst e
    rw [h.crest_of_ge le_rfl h1.le, min_eq_left (h.apply_le hn (Nat.le_succ n)), div_self h1.ne',
      firstH, if_neg (Nat.one_le_iff_ne_zero.1 hn)]
    have : 0 ≤ copyH (θ 1) := by
      unfold copyH
      linarith
    have h2 : (θ 1 - θ 1) / (θ 1 * (width n 0 θ / 2)) = 0 := by simp
    rw [h2, min_eq_right (div_nonneg h1.le (mul_nonneg h1.le hw.le)), min_eq_right zero_le_one]
    simp [this]
  · rw [h.crest_of_le ⟨h1.le, h.apply_le (Nat.pos_of_ne_zero e) (h.le.trans (Nat.le_succ n))⟩,
      div_self h1.ne']
    have := (h.farH_mem (h.mem_Icc (Nat.succ_le_succ (Nat.zero_le n)))).1
    have := h.lastH_nonneg
    have hb : farH n R θ (θ 1) * (3 * 1 - 2) = farH n R θ (θ 1) := by ring
    have hb' : (0 : ℝ) ≤ farH n R θ (θ 1) := by linarith
    rw [hb, max_eq_left hb', max_eq_right (show lastH n θ * (1 - 3 * 1) ≤ farH n R θ (θ 1) by
      linarith)]

/-- The edge is continuous on a period. -/
theorem continuousOn_foot : ContinuousOn (foot n R θ) (Icc 0 1) := by
  have hv : Continuous (valley n R θ) := by
    unfold valley
    split_ifs <;> fun_prop
  rcases Nat.eq_zero_or_pos n with hn | hn
  · refine hv.continuousOn.congr fun t ht => if_pos ?_
    rw [show (1 : ℕ) = n + 1 by omega, h.succ_last]
    exact ht.2
  · have hc : Continuous (crest n R θ) := by
      unfold crest
      fun_prop
    exact (Continuous.if_le hv hc continuous_id continuous_const
      fun t (e : t = θ 1) => e ▸ h.valley_one hn).continuousOn

/-- At the ends of the period the edge is at the copy of the last crossing. -/
theorem foot_zero : foot n R θ 0 = lastH n θ := by
  have h1 := h.apply_one_pos
  have hl := h.lastH_nonneg
  have hw := h.margins.1
  rw [foot, if_pos h1.le, valley]
  split_ifs with e
  · have h2 : min (0 / (θ 1 * width n R θ)) ((θ 1 - 0) / (θ 1 * (width n R θ / 2))) = 0 := by
      rw [zero_div, min_eq_left (by positivity)]
    rw [h2, min_eq_right zero_le_one]
    simp [hl]
  · simp only [zero_div, mul_zero, sub_zero, mul_one, zero_sub]
    have := (h.farH_mem (h.mem_Icc (Nat.succ_le_succ (Nat.zero_le n)))).1
    rw [max_eq_right (show farH n R θ (θ 1) * -2 ≤ 0 by linarith), max_eq_left hl]

theorem foot_one : foot n R θ 1 = lastH n θ := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have e : R = 0 := by have := h.le; omega
    have e1 : θ 1 = 1 := by rw [show (1 : ℕ) = n + 1 by omega, h.succ_last]
    rw [foot, if_pos e1.ge, valley, if_pos e, e1]
    have h2 : (1 - (1 : ℝ)) / (1 * (width n R θ / 2)) = 0 := by simp
    have h3 : (0 : ℝ) ≤ 1 / (1 * width n R θ) :=
      div_nonneg zero_le_one (by linarith [h.margins.1])
    rw [h2, min_eq_right h3, min_eq_right zero_le_one]
    simp [lastH, firstH, hn]
  · have hlt : ¬ (1 : ℝ) ≤ θ 1 :=
      ((h.apply_le hn (Nat.le_succ n)).trans_lt h.apply_last_lt_one).not_ge
    rw [foot, if_neg hlt, h.crest_of_ge h.margins.2.2.2.2.2.2.2.2.2 zero_le_one,
      min_eq_right h.apply_last_lt_one.le, lastH, if_neg (by omega)]

/-- After the first crossing the edge is the crest. -/
theorem foot_eq_crest (hn : 1 ≤ n) {t : ℝ} (ht : θ 1 ≤ t) : foot n R θ t = crest n R θ t := by
  unfold foot
  split_ifs with e
  · rw [le_antisymm e ht, h.valley_one hn]
  · rfl

/-- On a crossing the edge is at the highest new crossing. -/
theorem foot_apply {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ n) :
    foot n R θ (θ k) = if k ≤ R then farH n R θ (θ k) else copyH (θ k) := by
  have h0 := (h.mem_Icc (hk'.trans (Nat.le_succ n))).1
  rw [h.foot_eq_crest (hk.trans hk') (h.apply_le hk (hk'.trans (Nat.le_succ n)))]
  split_ifs with e
  · exact h.crest_of_le ⟨h0, h.apply_le e (h.le.trans (Nat.le_succ n))⟩
  · rw [h.crest_of_ge (h.apply_le (by omega) (hk'.trans (Nat.le_succ n))) h0,
      min_eq_left (h.apply_le hk' (Nat.le_succ n))]

end IsKnots

end FloerTheory.BorderedUniqueness.FingerDrawing

end
