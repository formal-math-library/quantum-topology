/-
The stretching of the old cells above a fingered twisted collar.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Foot

/-!
# Stretching the cells

A point at the height `y > 0` over `t` is raised to the height `raise t y` above the edge.  Then
the cell of the crossing before the extra point is moved to the left of the copy, and the cell after
it to the right of the copy and left of the far side.  Above `1/2` nothing moves.

## Main definitions

* `FloerTheory.BorderedUniqueness.FingerDrawing.stretch`: the map.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.continuousOn_stretch`: it is continuous.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.stretch_of_half`: it fixes the upper half.
-/

open Set

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

/-- The point at the position of `t` in `[a, b]`, placed in `[c, d]`. -/
def affine (a b c d t : ℝ) : ℝ := c + (t - a) / (b - a) * (d - c)

/-- The part of a number in the unit interval. -/
def clip (x : ℝ) : ℝ := max 0 (min 1 x)

variable (n R : ℕ) (θ : ℕ → ℝ)

/-- The height to which a point is raised. -/
def raise (t y : ℝ) : ℝ := max y (foot n R θ t + (1 - 2 * foot n R θ t) * y)

/-- The height from which a point is raised. -/
def sink (t Y : ℝ) : ℝ := min Y ((Y - foot n R θ t) / (1 - 2 * foot n R θ t))

/-- Where the first cell starts at a height. -/
def startT (Y : ℝ) : ℝ := if R = 0 then 0 else θ 1 / 3 * (1 - clip (Y / lastH n θ))

/-- Where the first cell stops at a height. -/
def stopT (Y : ℝ) : ℝ := if R = 0 then θ 1 else θ 1 / 3 * (2 + clip (Y / farH n R θ (θ 1)))

/-- The left side of the image of the first cell. -/
def leftT (Y : ℝ) : ℝ := max (θ n) (turned Y) - 1

/-- The right side of the image of the first cell. -/
def rightT (Y : ℝ) : ℝ :=
  if R = 0 then min (θ 1) (turned Y) else min (farT n R θ Y - 1) (θ 1)

/-- The horizontal move at a height. -/
def shift (t Y : ℝ) : ℝ :=
  if t ≤ θ 1 then affine (startT n R θ Y) (stopT n R θ Y) (leftT n θ Y) (rightT n R θ Y) t
  else if t ≤ θ n then t else affine (θ n) 1 (θ n) (max (θ n) (turned Y)) t

/-- The stretch. -/
def stretch (p : ℝ × ℝ) : ℝ × ℝ :=
  (shift n R θ p.1 (raise n R θ p.1 p.2), raise n R θ p.1 p.2)

variable {n R : ℕ} {θ : ℕ → ℝ}

theorem affine_left (a b c d : ℝ) : affine a b c d a = c := by
  simp [affine]

theorem affine_right {a b : ℝ} (hab : a < b) (c d : ℝ) : affine a b c d b = d := by
  rw [affine, div_self (sub_pos.2 hab).ne']
  ring

theorem affine_self {a b : ℝ} (hab : a < b) (t : ℝ) : affine a b a b t = t := by
  rw [affine, div_mul_cancel₀ _ (sub_pos.2 hab).ne']
  ring

theorem affine_affine {a b c d : ℝ} (hab : a < b) (hcd : c < d) (t : ℝ) :
    affine c d a b (affine a b c d t) = t := by
  have := (sub_pos.2 hab).ne'
  have := (sub_pos.2 hcd).ne'
  unfold affine
  field_simp
  ring

theorem affine_mem {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (ht : t ∈ Ioo a b) :
    affine a b c d t ∈ Ioo c d := by
  have h1 : 0 < (t - a) / (b - a) := div_pos (sub_pos.2 ht.1) (sub_pos.2 hab)
  have h2 : (t - a) / (b - a) < 1 := (div_lt_one (sub_pos.2 hab)).2 (by linarith [ht.2])
  unfold affine
  constructor
  · linarith [mul_pos h1 (sub_pos.2 hcd)]
  · linarith [mul_lt_mul_of_pos_right h2 (sub_pos.2 hcd)]

theorem clip_mem (x : ℝ) : clip x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clip_le {x : ℝ} (hx : 0 ≤ x) : clip x ≤ x :=
  max_le hx (min_le_right _ _)

theorem clip_of_one_le {x : ℝ} (hx : 1 ≤ x) : clip x = 1 := by
  rw [clip, min_eq_left hx, max_eq_right zero_le_one]

namespace IsKnots

variable (h : IsKnots n R θ)
include h



theorem foot_le_raise {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) : foot n R θ t ≤ raise n R θ t y := by
  refine le_max_of_le_right ?_
  linarith [mul_nonneg (show 0 ≤ 1 - 2 * foot n R θ t by linarith [(h.foot_mem ht).2]) hy]

theorem foot_lt_raise {t y : ℝ} (ht : 0 ≤ t) (hy : 0 < y) : foot n R θ t < raise n R θ t y := by
  refine lt_max_of_lt_right ?_
  linarith [mul_pos (show 0 < 1 - 2 * foot n R θ t by linarith [(h.foot_mem ht).2]) hy]

theorem raise_lt_one {t y : ℝ} (ht : 0 ≤ t) (hy : y < 1) : raise n R θ t y < 1 := by
  obtain ⟨h0, h1⟩ := h.foot_mem ht
  refine max_lt hy ?_
  linarith [mul_lt_mul_of_pos_left hy (show 0 < 1 - 2 * foot n R θ t by linarith)]

theorem raise_of_half {t y : ℝ} (ht : 0 ≤ t) (hy : 1 / 2 ≤ y) : raise n R θ t y = y := by
  refine max_eq_left ?_
  nlinarith [(h.foot_mem ht).1]

theorem raise_zero {t : ℝ} (ht : 0 ≤ t) : raise n R θ t 0 = foot n R θ t := by
  simp [raise, (h.foot_mem ht).1]

theorem sink_raise {t y : ℝ} (ht : 0 ≤ t) : sink n R θ t (raise n R θ t y) = y := by
  obtain ⟨h0, h1⟩ := h.foot_mem ht
  have hd : 0 < 1 - 2 * foot n R θ t := by linarith
  rcases le_total y (foot n R θ t + (1 - 2 * foot n R θ t) * y) with e | e
  · rw [sink, raise, max_eq_right e, add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne',
      min_eq_right e]
  · rw [sink, raise, max_eq_left e, min_eq_left]
    rw [le_div_iff₀ hd]
    nlinarith

theorem raise_sink {t Y : ℝ} (ht : 0 ≤ t) : raise n R θ t (sink n R θ t Y) = Y := by
  obtain ⟨h0, h1⟩ := h.foot_mem ht
  have hd : 0 < 1 - 2 * foot n R θ t := by linarith
  rcases le_total Y ((Y - foot n R θ t) / (1 - 2 * foot n R θ t)) with e | e
  · rw [sink, min_eq_left e, raise, max_eq_left]
    rw [le_div_iff₀ hd] at e
    linarith
  · rw [sink, min_eq_right e, raise, mul_div_cancel₀ _ hd.ne', add_sub_cancel, max_eq_right e]

theorem sink_mem {t Y : ℝ} (ht : 0 ≤ t) (hY : Y ∈ Ioo (foot n R θ t) 1) :
    sink n R θ t Y ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := h.foot_mem ht
  exact ⟨lt_min (by linarith [hY.1]) (div_pos (sub_pos.2 hY.1) (by linarith)),
    (min_le_left _ _).trans_lt hY.2⟩

theorem start_lt_stop (Y : ℝ) : startT n R θ Y < stopT n R θ Y := by
  have h1 := h.apply_one_pos
  unfold startT stopT
  split_ifs with e
  · exact h1
  · exact mul_lt_mul_of_pos_left (by linarith [(clip_mem (Y / lastH n θ)).1,
      (clip_mem (Y / farH n R θ (θ 1))).1]) (by linarith)

theorem start_nonneg (Y : ℝ) : 0 ≤ startT n R θ Y := by
  unfold startT
  split_ifs
  exacts [le_rfl, mul_nonneg (by linarith [h.apply_one_pos])
    (by linarith [(clip_mem (Y / lastH n θ)).2])]

theorem stop_le (Y : ℝ) : stopT n R θ Y ≤ θ 1 := by
  unfold stopT
  split_ifs
  · exact le_rfl
  · linarith [mul_le_mul_of_nonneg_left (show 2 + clip (Y / farH n R θ (θ 1)) ≤ 3 by
      linarith [(clip_mem (Y / farH n R θ (θ 1))).2]) (show 0 ≤ θ 1 / 3 by
      linarith [h.apply_one_pos])]

theorem lastH_pos (hn : 1 ≤ n) : 0 < lastH n θ := by
  rw [lastH, if_neg (by omega), copyH]
  linarith [h.margins.2.2.2.2.2.2.1]

/-- Above the copy at the last crossing the shear has turned past it. -/
theorem le_turned_of_lastH {Y : ℝ} (hY : lastH n θ ≤ Y) : θ n ≤ turned Y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact h.zero ▸ turned_nonneg Y
  · rw [lastH, if_neg (by omega)] at hY
    have h0 : 0 < θ n := h.zero ▸ h.apply_lt hn (Nat.le_succ n)
    calc θ n = turned (copyH (θ n)) := ((turned_eq_iff ⟨h0, h.apply_last_lt_one⟩).2 rfl).symm
      _ ≤ turned Y := monotone_turned hY

theorem lt_turned_of_lastH (hn : 1 ≤ n) {Y : ℝ} (hY : lastH n θ < Y) : θ n < turned Y := by
  rw [lastH, if_neg (by omega)] at hY
  exact (lt_turned_iff ⟨h.margins.2.2.2.2.2.2.1, h.apply_last_lt_one⟩).2 hY

theorem one_le_farT_of_farH (hR : 1 ≤ R) {Y : ℝ} :
    farH n R θ (θ 1) ≤ Y → θ 1 ≤ farT n R θ Y - 1 := fun hY => by
  have := h.farT_farH (h.mem_Icc (Nat.succ_le_succ (Nat.zero_le n)))
    ((h.farH_le_top hR).trans h.top_mem.2.le)
  linarith [h.strictMono_farT.monotone hY]

theorem left_lt_right {Y : ℝ} (hY : 0 < Y) :
    leftT n θ Y < rightT n R θ Y := by
  obtain ⟨hw, h1, -, -, -, -, h6, -⟩ := h.margins
  have hρ := turned_le_one Y
  have h0 := h.apply_one_pos
  have hl := h.apply_last_lt_one
  have hle : max (θ n) (turned Y) - 1 ≤ 0 := by linarith [max_le hl.le hρ]
  unfold leftT rightT
  split_ifs with e
  · refine lt_min (by linarith) ?_
    linarith [max_lt (show θ n < turned Y + 1 by linarith [turned_nonneg Y])
      (show turned Y < turned Y + 1 by linarith)]
  · obtain ⟨a, b⟩ := h.lt_farT hY.le
    exact lt_min (by linarith [max_lt b a]) (by linarith)

/-- The image of the first cell is in the window of the first interval. -/
theorem left_mem {Y : ℝ} : leftT n θ Y ∈ Icc (θ n - 1) 0 ∧ turned Y - 1 ≤ leftT n θ Y := by
  unfold leftT
  refine ⟨⟨by linarith [le_max_left (θ n) (turned Y)], ?_⟩,
    by linarith [le_max_right (θ n) (turned Y)]⟩
  linarith [max_le h.apply_last_lt_one.le (turned_le_one Y)]

omit h in
theorem right_le {Y : ℝ} : rightT n R θ Y ≤ θ 1 := by
  unfold rightT
  split_ifs
  exacts [min_le_left _ _, min_le_right _ _]

/-- The first cell. -/
theorem start_lt_of_foot_lt {t Y : ℝ} (ht : t ∈ Ioo 0 (θ 1)) (hY : foot n R θ t < Y) :
    t ∈ Ioo (startT n R θ Y) (stopT n R θ Y) := by
  have h1 := h.apply_one_pos
  rcases Nat.eq_zero_or_pos R with e | e
  · simpa [startT, stopT, e] using ht
  have hn : 1 ≤ n := le_trans e h.le
  have hv : valley n R θ t < Y := by
    rwa [foot, if_pos ht.2.le] at hY
  rw [valley, if_neg (by omega), max_lt_iff, max_lt_iff] at hv
  obtain ⟨va, vb, v0⟩ := hv
  have hs0 : 0 < t / θ 1 := div_pos ht.1 h1
  have hs1 : t / θ 1 < 1 := (div_lt_one h1).2 ht.2
  have hts : θ 1 * (t / θ 1) = t := mul_div_cancel₀ _ h1.ne'
  have hb : 0 < farH n R θ (θ 1) := by
    linarith [(h.farH_mem (h.mem_Icc (Nat.succ_le_succ (Nat.zero_le n)))).1]
  have ca : 1 - 3 * (t / θ 1) < clip (Y / lastH n θ) :=
    lt_max_of_lt_right (lt_min (by linarith) (by rwa [lt_div_iff₀' (h.lastH_pos hn)]))
  have cb : 3 * (t / θ 1) - 2 < clip (Y / farH n R θ (θ 1)) :=
    lt_max_of_lt_right (lt_min (by linarith) (by rwa [lt_div_iff₀' hb]))
  rw [startT, stopT, if_neg (by omega), if_neg (by omega)]
  constructor
  · linarith [mul_lt_mul_of_pos_left ca h1]
  · linarith [mul_lt_mul_of_pos_left cb h1]

/-- The upper half is fixed. -/
theorem stretch_of_half {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : 1 / 2 ≤ y) :
    stretch n R θ (t, y) = (t, y) := by
  have h1 := h.apply_one_pos
  have hl := h.apply_last_lt_one
  have hρ := turned_of_ge hy
  suffices shift n R θ t y = t by simp [stretch, h.raise_of_half ht.1 hy, this]
  unfold shift
  split_ifs with e e'
  · have hL : leftT n θ y = 0 := by
      rw [leftT, hρ, max_eq_right hl.le, sub_self]
    have hst : startT n R θ y = 0 ∧ stopT n R θ y = θ 1 ∧ rightT n R θ y = θ 1 := by
      rcases Nat.eq_zero_or_pos R with r | r
      · refine ⟨by simp [startT, r], by simp [stopT, r], ?_⟩
        rw [rightT, if_pos r, hρ, min_eq_left (h.mem_Icc (Nat.succ_le_succ (Nat.zero_le n))).2]
      · have hn : 1 ≤ n := le_trans r h.le
        have ca : 1 ≤ y / lastH n θ := by
          rw [one_le_div₀ (h.lastH_pos hn)]
          linarith [h.lastH_lt_half]
        have hb : farH n R θ (θ 1) ≤ y := (h.farH_le_top r).trans (h.top_mem.2.le.trans hy)
        have hb0 : 0 < farH n R θ (θ 1) := by
          linarith [(h.farH_mem (h.mem_Icc (Nat.succ_le_succ (Nat.zero_le n)))).1]
        have cb : 1 ≤ y / farH n R θ (θ 1) := by rwa [one_le_div₀ hb0]
        rw [startT, stopT, rightT, if_neg (by omega), if_neg (by omega), if_neg (by omega),
          clip_of_one_le ca, clip_of_one_le cb,
          min_eq_right (h.one_le_farT_of_farH r hb)]
        refine ⟨by ring, by ring, rfl⟩
    rw [hL, hst.1, hst.2.1, hst.2.2, affine_self h1]
  · rfl
  · rw [hρ, max_eq_right hl.le, affine_self hl]

/-- The stretch on the crossings. -/
theorem stretch_apply {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ n) {y : ℝ} (hy : 0 ≤ y) :
    stretch n R θ (θ k, y) = (θ k, raise n R θ (θ k) y) := by
  have h0 := (h.mem_Icc (hk'.trans (Nat.le_succ n))).1
  suffices shift n R θ (θ k) (raise n R θ (θ k) y) = θ k by simp [stretch, this]
  have hY := h.foot_le_raise h0 hy
  unfold shift
  split_ifs with e e'
  · have ek : θ k = θ 1 := le_antisymm e (h.apply_le hk (hk'.trans (Nat.le_succ n)))
    rw [ek] at hY ⊢
    have hs : stopT n R θ (raise n R θ (θ 1) y) = θ 1 ∧
        rightT n R θ (raise n R θ (θ 1) y) = θ 1 := by
      rcases Nat.eq_zero_or_pos R with r | r
      · rw [h.foot_apply le_rfl (hk.trans hk'), if_neg (by omega)] at hY
        have h1' : θ 1 < 1 := (h.apply_le (hk.trans hk') (Nat.le_succ n)).trans_lt
          h.apply_last_lt_one
        have : θ 1 ≤ turned (raise n R θ (θ 1) y) := calc
          θ 1 = turned (copyH (θ 1)) := ((turned_eq_iff ⟨h.apply_one_pos, h1'⟩).2 rfl).symm
          _ ≤ _ := monotone_turned hY
        subst r
        simp [stopT, rightT, this]
      · rw [h.foot_apply le_rfl (hk.trans hk'), if_pos (show 1 ≤ R from r)] at hY
        have hb0 : 0 < farH n R θ (θ 1) := by
          linarith [(h.farH_mem (h.mem_Icc (Nat.succ_le_succ (Nat.zero_le n)))).1]
        rw [stopT, rightT, if_neg (by omega), if_neg (by omega),
          clip_of_one_le ((one_le_div₀ hb0).2 hY), min_eq_right (h.one_le_farT_of_farH r hY)]
        exact ⟨by ring, rfl⟩
    have := affine_right (h.start_lt_stop (raise n R θ (θ 1) y))
      (leftT n θ (raise n R θ (θ 1) y)) (rightT n R θ (raise n R θ (θ 1) y))
    rw [hs.1] at this ⊢
    rw [this, hs.2]
  · rfl
  · exact absurd (h.apply_le hk' (Nat.le_succ n)) e'

/-- The two ends of the period go to the same point of the circle. -/
theorem stretch_ends {y : ℝ} (hy : 0 ≤ y) :
    stretch n R θ (0, y) = (turned (raise n R θ 0 y) - 1, raise n R θ 0 y) ∧
      stretch n R θ (1, y) = (turned (raise n R θ 0 y), raise n R θ 0 y) := by
  have hY := h.foot_le_raise (le_refl (0 : ℝ)) hy
  have e1 : raise n R θ 1 y = raise n R θ 0 y := by
    rw [raise, raise, h.foot_zero, h.foot_one]
  rw [h.foot_zero] at hY
  have hmax : max (θ n) (turned (raise n R θ 0 y)) = turned (raise n R θ 0 y) :=
    max_eq_right (h.le_turned_of_lastH hY)
  refine ⟨?_, ?_⟩
  · suffices shift n R θ 0 (raise n R θ 0 y) = turned (raise n R θ 0 y) - 1 by
      simp [stretch, this]
    have hs : startT n R θ (raise n R θ 0 y) = 0 := by
      rcases Nat.eq_zero_or_pos R with r | r
      · simp [startT, r]
      · rw [startT, if_neg (by omega),
          clip_of_one_le ((one_le_div₀ (h.lastH_pos (le_trans r h.le))).2 hY)]
        ring
    rw [shift, if_pos h.apply_one_pos.le, hs, affine_left, leftT, hmax]
  · suffices shift n R θ 1 (raise n R θ 0 y) = turned (raise n R θ 0 y) by
      simp [stretch, e1, this]
    rcases Nat.eq_zero_or_pos n with m | m
    · have r : R = 0 := by have := h.le; omega
      have t1 : θ 1 = 1 := by rw [show (1 : ℕ) = n + 1 by omega, h.succ_last]
      have := affine_right (h.start_lt_stop (raise n R θ 0 y))
        (leftT n θ (raise n R θ 0 y)) (rightT n R θ (raise n R θ 0 y))
      rw [show stopT n R θ (raise n R θ 0 y) = 1 by simp [stopT, r, t1]] at this
      rw [shift, if_pos t1.ge, show stopT n R θ (raise n R θ 0 y) = 1 by simp [stopT, r, t1],
        this, rightT, if_pos r, t1, min_eq_right (turned_le_one _)]
    · have hl := h.apply_last_lt_one
      have h1 : θ 1 ≤ θ n := h.apply_le m (Nat.le_succ n)
      rw [shift, if_neg (by linarith), if_neg (by linarith), affine_right hl, hmax]

/-- The stretch is continuous on the closed upper strip. -/
theorem continuousOn_stretch :
    ContinuousOn (stretch n R θ) (Icc 0 1 ×ˢ Icc 0 1) := by
  have h1 := h.apply_one_pos
  have hr : ContinuousOn (fun p : ℝ × ℝ => raise n R θ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
    have hf := h.continuousOn_foot.comp (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      continuous_fst.continuousOn fun p hp => hp.1
    unfold raise
    fun_prop
  have hpiece : ∀ f : ℝ → ℝ → ℝ, Continuous (Function.uncurry f) →
      ContinuousOn (fun p : ℝ × ℝ => (f p.1 (raise n R θ p.1 p.2), raise n R θ p.1 p.2))
        (Icc 0 1 ×ˢ Icc 0 1) := fun f hf =>
    (hf.comp_continuousOn (continuous_fst.continuousOn.prodMk hr)).prodMk hr
  have hA := hpiece (fun t Y => affine (startT n R θ Y) (stopT n R θ Y) (leftT n θ Y)
    (rightT n R θ Y) t) (by
      have : Continuous (startT n R θ) := by unfold startT clip; split_ifs <;> fun_prop
      have : Continuous (stopT n R θ) := by unfold stopT clip; split_ifs <;> fun_prop
      have : Continuous (leftT n θ) := by unfold leftT; fun_prop
      have : Continuous (rightT n R θ) := by unfold rightT; split_ifs <;> fun_prop
      show Continuous fun p : ℝ × ℝ => _
      unfold affine
      exact (by fun_prop : Continuous fun p : ℝ × ℝ => leftT n θ p.2).add
        (((continuous_fst.sub (by fun_prop)).div (by fun_prop)
          fun p => (sub_pos.2 (h.start_lt_stop p.2)).ne').mul (by fun_prop)))
  have hB := hpiece (fun t _ => t) continuous_fst
  have hC := hpiece (fun t Y => affine (θ n) 1 (θ n) (max (θ n) (turned Y)) t) (by
    unfold affine Function.uncurry
    fun_prop)
  set S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have hcA : ContinuousOn (stretch n R θ) (S ∩ {p | p.1 ≤ θ 1}) :=
    (hA.mono inter_subset_left).congr fun p hp => by
      simp [stretch, shift, show p.1 ≤ θ 1 from hp.2]
  have hS : IsClosed S := isClosed_Icc.prod isClosed_Icc
  rcases Nat.eq_zero_or_pos n with m | m
  · refine hcA.mono fun p hp => ⟨hp, ?_⟩
    show p.1 ≤ θ 1
    rw [show (1 : ℕ) = n + 1 by omega, h.succ_last]
    exact hp.1.2
  have hcB : ContinuousOn (stretch n R θ) (S ∩ {p | p.1 ∈ Icc (θ 1) (θ n)}) :=
    (hB.mono inter_subset_left).congr fun p hp => by
      rcases eq_or_lt_of_le hp.2.1 with e | e
      · obtain ⟨t, y⟩ := p
        simp only at e
        subst e
        exact h.stretch_apply le_rfl m hp.1.2.1
      · simp [stretch, shift, e.not_ge, show p.1 ≤ θ n from hp.2.2]
  have hcC : ContinuousOn (stretch n R θ) (S ∩ {p | θ n ≤ p.1}) :=
    (hC.mono inter_subset_left).congr fun p hp => by
      rcases eq_or_lt_of_le (show θ n ≤ p.1 from hp.2) with e | e
      · obtain ⟨t, y⟩ := p
        simp only at e
        subst e
        simp only [affine_left]
        exact h.stretch_apply m le_rfl hp.1.2.1
      · have e1 : θ 1 < p.1 := (h.apply_le m (Nat.le_succ n)).trans_lt e
        simp [stretch, shift, e1.not_ge, e.not_ge]
  have c1 : IsClosed (S ∩ {p | p.1 ≤ θ 1}) :=
    hS.inter (isClosed_le continuous_fst continuous_const)
  have c2 : IsClosed (S ∩ {p | p.1 ∈ Icc (θ 1) (θ n)}) :=
    hS.inter (isClosed_Icc.preimage continuous_fst)
  have c3 : IsClosed (S ∩ {p | θ n ≤ p.1}) :=
    hS.inter (isClosed_le continuous_const continuous_fst)
  refine ((hcA.union_of_isClosed hcB c1 c2).union_of_isClosed hcC (c1.union c2) c3).mono ?_
  intro p hp
  rcases le_total p.1 (θ 1) with e | e
  · exact .inl (.inl ⟨hp, e⟩)
  rcases le_total p.1 (θ n) with e' | e'
  exacts [.inl (.inr ⟨hp, e, e'⟩), .inr ⟨hp, e'⟩]

end IsKnots

end FloerTheory.BorderedUniqueness.FingerDrawing

end
