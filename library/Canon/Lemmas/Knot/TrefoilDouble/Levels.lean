/-
Where the drawn pattern meets itself, seen from above.
-/
import Canon.Lemmas.Knot.TrefoilDouble.Pattern

/-!
# The levels of the drawn pattern

Seen along the second coordinate of the disc, the drawn pattern meets itself in four points, the
two halves of the twist and the two crossings of the clasp.  Over `(-π/2, π/2)` it consists of two
flat strands at the levels `3/4` and `1/4`.

## Main definitions and results

* `Knot.TrefoilDouble.level`: the level of the drawn pattern.
* `Knot.TrefoilDouble.overPairs`: the four self-meetings, the upper point first.
* `Knot.TrefoilDouble.exists_mem_overPairs`: there are no others.
* `Knot.TrefoilDouble.overPairs_spec`: heights and directions at them.
* `Knot.TrefoilDouble.armParam`: the parameters of the two strands over `(-π/2, π/2)`.
-/

open scoped ContDiff Topology
open Real Filter Set

noncomputable section

namespace Knot.TrefoilDouble

/-- The level of the drawn pattern. -/
def level (s : ℝ) : ℝ := cos (turning (swing s)) * spreadLevel (cos s)

/-- The height of the drawn pattern. -/
def height (s : ℝ) : ℝ :=
  sin (turning (swing s)) * spreadLevel (cos s) + cos (turning (swing s)) * claspHeight s

/-- The level is smooth. -/
theorem contDiff_level : ContDiff ℝ ∞ level :=
  (contDiff_turning.comp (contDiff_const.mul contDiff_sin)).cos.mul
    (contDiff_spreadLevel.comp contDiff_cos)

/-- The slope of the position on the circle. -/
theorem hasDerivAt_swing (s : ℝ) : HasDerivAt swing (101 * π / 100 * cos s) s :=
  (hasDerivAt_sin s).const_mul _

/-- The pattern turns back before one and a fifth half turns. -/
theorem abs_swing_le (s : ℝ) : |swing s| ≤ 101 * π / 100 := by
  rw [swing, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one s)

/-- The pattern stays where the twist is the twist of the period. -/
theorem abs_swing_lt (s : ℝ) : |swing s| < 6 * π / 5 :=
  lt_of_le_of_lt (abs_swing_le s) (by linarith [pi_pos])

/-- Where the twist is not a half turn, the pattern has no height of its own. -/
theorem claspHeight_or (s : ℝ) : claspHeight s = 0 ∨
    cos (turning (swing s)) = -1 ∧ sin (turning (swing s)) = 0 := by
  rcases le_or_gt (4 * π / 5) |swing s| with h | h
  · exact Or.inr (turning_cos_sin h (abs_swing_lt s))
  · refine Or.inl ?_
    rw [swing, abs_mul, abs_of_pos (show (0 : ℝ) < 101 * π / 100 by positivity)] at h
    have h' : |sin s| ≤ 80 / 101 := by nlinarith [pi_pos, abs_nonneg (sin s)]
    rw [claspHeight, claspWeight_eq_zero, zero_mul]
    rw [← sq_abs]
    nlinarith [abs_nonneg (sin s)]

/-- The real part of the disc coordinate of the drawn pattern is its level. -/
theorem re_drawn (m k s : ℝ) : (drawn m k s).2.re = level s := by
  rw [drawn, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, level]
  rcases claspHeight_or s with h | ⟨-, h⟩ <;> rw [h] <;> ring

/-- The imaginary part of the disc coordinate of the drawn pattern is its height. -/
theorem im_drawn (m k s : ℝ) : (drawn m k s).2.im = height s := by
  rw [drawn, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, height]
  ring

/-- Where both strands run straight the levels are constant. -/
theorem hasDerivAt_spreadLevel_cos {s : ℝ} (h : 1 / 2 < |cos s|) :
    HasDerivAt (fun x => spreadLevel (cos x)) 0 s := by
  rcases lt_abs.1 h with h | h
  · refine (hasDerivAt_const s (3 / 4 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_cos.continuousAt (x := s)).eventually (lt_mem_nhds h)] with x hx
    exact spreadLevel_of_le hx.le
  · refine (hasDerivAt_const s (1 / 4 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_cos.continuousAt (x := s)).eventually
      (gt_mem_nhds (show cos s < -(1 / 2) by linarith))] with x hx
    exact spreadLevel_of_le_neg hx.le

/-- Near `±π` the level is minus the level of the strand. -/
theorem hasDerivAt_level_of_le {s : ℝ} (h : 4 * π / 5 < |swing s|) :
    HasDerivAt level (deriv spreadLevel (cos s) * sin s) s := by
  have hΛ := ((contDiff_spreadLevel.differentiable (by simp)) (cos s)).hasDerivAt.comp s
    (hasDerivAt_cos s)
  refine (hΛ.neg.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [(((hasDerivAt_swing s).continuousAt).abs).eventually (lt_mem_nhds h)] with x hx
  rw [level, (turning_cos_sin hx.le (abs_swing_lt x)).1]
  simp

/-! ### The points of self-meeting -/

/-- The parameter of the twist. -/
def twistArg : ℝ := arcsin (65 / 101)

/-- The parameter of the clasp. -/
def claspArg : ℝ := arcsin (100 / 101)

/-- The self-meetings seen from above, the upper point first. -/
def overPairs : List (ℝ × ℝ) :=
  [(-twistArg, π + twistArg), (π - twistArg, twistArg), (-claspArg, claspArg),
    (π - claspArg, π + claspArg)]

/-- Sine and cosine of the two parameters. -/
theorem twistArg_claspArg :
    sin twistArg = 65 / 101 ∧ 1 / 2 < cos twistArg ∧ sin claspArg = 100 / 101 ∧
      0 < cos claspArg ∧ cos claspArg < 1 / 2 ∧ 0 < twistArg ∧ twistArg < claspArg ∧
        claspArg < π / 2 := by
  refine ⟨sin_arcsin (by norm_num) (by norm_num), ?_, sin_arcsin (by norm_num) (by norm_num), ?_,
    ?_,
    arcsin_pos.2 (by norm_num), ?_, arcsin_lt_pi_div_two.2 (by norm_num)⟩
  · rw [twistArg, cos_arcsin, lt_sqrt (by norm_num)]
    norm_num
  · rw [claspArg, cos_arcsin, sqrt_pos]
    norm_num
  · rw [claspArg, cos_arcsin, sqrt_lt' (by norm_num)]
    norm_num
  · exact (arcsin_lt_arcsin (by norm_num) (by norm_num) (by norm_num))

/-- Equal sines: equal parameters, or reflected ones. -/
theorem exists_int_of_sin_eq {s a : ℝ} (h : sin s = sin a) :
    (∃ n : ℤ, s - a = n * (2 * π)) ∨ ∃ n : ℤ, s - (π - a) = n * (2 * π) := by
  obtain ⟨n, hn⟩ := sin_eq_sin_iff.1 h
  rcases hn with hn | hn
  · exact Or.inl ⟨-n, by push_cast; linarith⟩
  · exact Or.inr ⟨n, by linarith⟩

/-- **The self-meetings seen from above.**  Two different points over one point of the circle with
the same level are one of the four pairs. -/
theorem exists_mem_overPairs {s t : ℝ} {n : ℤ} (hsw : swing s - swing t = n * (2 * π))
    (hlev : level s = level t) (hne : ¬ ∃ i : ℤ, s - t = i * (2 * π)) :
    ∃ q ∈ overPairs, (∃ i : ℤ, s - q.1 = i * (2 * π)) ∧ (∃ i : ℤ, t - q.2 = i * (2 * π)) ∨
      (∃ i : ℤ, s - q.2 = i * (2 * π)) ∧ ∃ i : ℤ, t - q.1 = i * (2 * π) := by
  have hπ := pi_pos
  obtain ⟨hT, hTc, hA, -, hA2, -, -, -⟩ := twistArg_claspArg
  have hsin : 101 / 100 * (sin s - sin t) = n * 2 := by
    have : π * (101 / 100 * (sin s - sin t)) = π * (n * 2) := by
      simp only [swing] at hsw
      linarith
    exact mul_left_cancel₀ hπ.ne' this
  have hper : Function.Periodic (fun θ => cos (turning θ)) (2 * π) := fun θ => by
    show cos (turning (θ + 2 * π)) = _
    rw [turning_add_two_pi, cos_sub_two_pi]
  have hcosturn : cos (turning (swing s)) = cos (turning (swing t)) := by
    rw [show swing s = swing t + n * (2 * π) by linarith]
    exact hper.int_mul n _
  rcases eq_or_ne n 0 with rfl | hn
  · -- over one point: the two strands, at a quarter turn
    have he : sin s = sin t := by simpa [sub_eq_zero] using hsin
    have hcs : cos t = -cos s := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show cos t ^ 2 = cos s ^ 2 by rw [cos_sq', cos_sq', he])
        with h | h
      · exact absurd (exists_int_sub_eq_of_cos_eq_of_sin_eq h.symm he) hne
      · exact h
    have hc0 : cos s ≠ 0 := fun h =>
      hne (exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [hcs, h, neg_zero]) he)
    have hzero : cos (turning (swing t)) = 0 := by
      simp only [level, hcosturn] at hlev
      by_contra h
      have hΛ := mul_left_cancel₀ h hlev
      rw [hcs] at hΛ
      rcases hc0.lt_or_gt with hneg | hpos
      · have := spreadLevel_neg_lt (neg_pos.2 hneg)
        rw [neg_neg] at this
        linarith
      · have := spreadLevel_neg_lt hpos
        linarith
    -- the two parameters with this sine
    have hfin : ∀ x, sin x = sin t → (∃ i : ℤ, s - x = i * (2 * π)) →
        ∃ i : ℤ, t - (π - x) = i * (2 * π) := by
      intro x hx hsx
      rcases exists_int_of_sin_eq hx.symm with ⟨i, hi⟩ | h
      · obtain ⟨i', hi'⟩ := hsx
        exact absurd ⟨i' - i, by push_cast; linarith⟩ hne
      · exact h
    rcases cos_turning_eq_zero (abs_swing_lt t) hzero with h | h
    · have ht : sin t = sin twistArg := by
        rw [hT]; simp only [swing] at h; field_simp at h ⊢; linarith
      refine ⟨(π - twistArg, twistArg), by simp [overPairs], ?_⟩
      rcases exists_int_of_sin_eq (he.trans ht) with hs | hs
      · obtain ⟨i, hi⟩ := hfin twistArg ht.symm hs
        exact Or.inr ⟨hs, i, hi⟩
      · obtain ⟨i, hi⟩ := hfin (π - twistArg) (by rw [sin_pi_sub]; exact ht.symm) hs
        exact Or.inl ⟨hs, i, by linarith⟩
    · have ht : sin t = sin (-twistArg) := by
        rw [sin_neg, hT]; simp only [swing] at h; field_simp at h ⊢; linarith
      refine ⟨(-twistArg, π + twistArg), by simp [overPairs], ?_⟩
      rcases exists_int_of_sin_eq (he.trans ht) with hs | hs
      · obtain ⟨i, hi⟩ := hfin (-twistArg) ht.symm hs
        exact Or.inl ⟨hs, i, by linarith⟩
      · rw [sub_neg_eq_add] at hs
        obtain ⟨i, hi⟩ := hfin (π + twistArg)
          (by rw [add_comm, sin_add_pi, ← sin_neg]; exact ht.symm) hs
        exact Or.inr ⟨hs, i, by linarith⟩
  · -- a period apart: the clasp
    have hs1 := abs_le.1 (abs_sin_le_one s)
    have ht1 := abs_le.1 (abs_sin_le_one t)
    have hn2 : (n : ℝ) = 1 ∨ (n : ℝ) = -1 := by
      have h1 : n < 2 := by exact_mod_cast (show (n : ℝ) < 2 by linarith)
      have h2 : -2 < n := by exact_mod_cast (show (-2 : ℝ) < n by linarith)
      rcases (show n = 1 ∨ n = -1 by omega) with rfl | rfl <;> simp
    have habs : 99 / 101 ≤ |sin s| ∧ 99 / 101 ≤ |sin t| := by
      rcases hn2 with h | h <;> rw [h] at hsin
      · exact ⟨le_abs.2 (Or.inl (by linarith)), le_abs.2 (Or.inr (by linarith))⟩
      · exact ⟨le_abs.2 (Or.inr (by linarith)), le_abs.2 (Or.inl (by linarith))⟩
    have hbig : ∀ x, 99 / 101 ≤ |sin x| →
        cos (turning (swing x)) = -1 ∧ cos x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
      intro x hx
      refine ⟨(turning_cos_sin ?_ (abs_swing_lt x)).1, ?_⟩
      · rw [swing, abs_mul, abs_of_pos (by positivity)]
        nlinarith
      · exact abs_le_of_sq_le_sq' (by rw [cos_sq', ← sq_abs (sin x)]; nlinarith) (by norm_num)
    simp only [level, (hbig s habs.1).1, (hbig t habs.2).1, neg_mul, one_mul, neg_inj] at hlev
    have hcos := strictMonoOn_spreadLevel.injOn (hbig s habs.1).2 (hbig t habs.2).2 hlev
    have hopp : sin t = -sin s := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show sin t ^ 2 = sin s ^ 2 by rw [sin_sq, sin_sq, hcos])
        with h | h
      · exact absurd (exists_int_sub_eq_of_cos_eq_of_sin_eq hcos h.symm) hne
      · exact h
    -- `t` is opposite to `s`
    obtain ⟨j, hj⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq
      (show cos t = cos (-s) by rw [cos_neg, hcos])
      (show sin t = sin (-s) by rw [sin_neg, hopp])
    have ht : ∀ x, (∃ i : ℤ, s - x = i * (2 * π)) → ∃ i : ℤ, t - -x = i * (2 * π) := by
      rintro x ⟨i, hi⟩
      exact ⟨j - i, by push_cast; linarith⟩
    rcases hn2 with h | h <;> rw [h] at hsin
    · have hsA : sin s = sin claspArg := by rw [hA]; linarith
      rcases exists_int_of_sin_eq hsA with hs | hs
      · exact ⟨(-claspArg, claspArg), by simp [overPairs], Or.inr ⟨hs, ht _ hs⟩⟩
      · obtain ⟨i, hi⟩ := ht _ hs
        exact ⟨(π - claspArg, π + claspArg), by simp [overPairs],
          Or.inl ⟨hs, i - 1, by push_cast; linarith⟩⟩
    · have hsA : sin s = sin (-claspArg) := by rw [sin_neg, hA]; linarith
      rcases exists_int_of_sin_eq hsA with hs | hs
      · obtain ⟨i, hi⟩ := ht _ hs
        exact ⟨(-claspArg, claspArg), by simp [overPairs], Or.inl ⟨hs, i, by linarith⟩⟩
      · rw [sub_neg_eq_add] at hs
        obtain ⟨i, hi⟩ := ht _ hs
        exact ⟨(π - claspArg, π + claspArg), by simp [overPairs],
          Or.inr ⟨hs, i - 1, by push_cast; linarith⟩⟩

/-- The values at a point of the twist. -/
theorem values_twist {s : ℝ} (h : swing s = 13 * π / 20 ∨ swing s = -(13 * π / 20))
    (hc : 1 / 2 < |cos s|) :
    level s = 0 ∧ height s = sin (turning (swing s)) * spreadLevel (cos s) ∧
      deriv level s =
        sin (turning (swing s)) * (20 / 3) * (101 * π / 100 * cos s) * spreadLevel (cos s) := by
  have h0 : cos (turning (swing s)) = 0 := by
    rcases h with h | h <;> rw [h]
    · simp [turning_twist.1]
    · simp [turning_twist.2]
  refine ⟨by simp [level, h0], by simp [height, h0], ?_⟩
  have h1 : HasDerivAt (fun x => cos (turning (swing x)))
      (-sin (turning (swing s)) * (-(20 / 3) * (101 * π / 100 * cos s))) s :=
    (hasDerivAt_cos _).comp s ((hasDerivAt_turning_twist h).comp s (hasDerivAt_swing s))
  have := (h1.mul (hasDerivAt_spreadLevel_cos hc)).deriv
  rw [show deriv level s = _ from this]
  ring

/-- **The four self-meetings.**  The two points lie over one point of the circle at one level, the
first is higher, and the two velocities form a positive pair. -/
theorem overPairs_spec : ∀ q ∈ overPairs,
    (∃ n : ℤ, swing q.1 - swing q.2 = n * (2 * π)) ∧ level q.1 = level q.2 ∧
      height q.2 < height q.1 ∧
        0 < 101 * π / 100 * cos q.1 * deriv level q.2 -
          deriv level q.1 * (101 * π / 100 * cos q.2) := by
  obtain ⟨hT, hTc, hA, hA0, hA2, -, -, -⟩ := twistArg_claspArg
  have hc : 0 < 101 * π / 100 := by positivity
  have hhi : spreadLevel (cos twistArg) = 3 / 4 := spreadLevel_of_le hTc.le
  have hlo : spreadLevel (-cos twistArg) = 1 / 4 := spreadLevel_of_le_neg (by linarith)
  have hTabs : 1 / 2 < |cos twistArg| ∧ 1 / 2 < |-cos twistArg| := by
    rw [abs_neg, and_self]
    exact hTc.trans_le (le_abs_self _)
  intro q hq
  simp only [overPairs, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · have hs : swing (-twistArg) = -(13 * π / 20) := by rw [swing, sin_neg, hT]; ring
    have ht : swing (π + twistArg) = -(13 * π / 20) := by
      rw [swing, add_comm π, sin_add_pi, hT]; ring
    have c2 : cos (π + twistArg) = -cos twistArg := by rw [add_comm, cos_add_pi]
    obtain ⟨l1, h1, d1⟩ := values_twist (Or.inr hs) (by rw [cos_neg]; exact hTabs.1)
    obtain ⟨l2, h2, d2⟩ := values_twist (Or.inr ht) (by rw [c2]; exact hTabs.2)
    rw [hs, turning_twist.2, sin_pi_div_two, cos_neg, hhi] at h1 d1
    rw [ht, turning_twist.2, sin_pi_div_two, c2, hlo] at h2 d2
    refine ⟨⟨0, by simp [hs, ht]⟩, l1.trans l2.symm, by rw [h1, h2]; norm_num, ?_⟩
    simp only [d1, d2, cos_neg, c2]
    nlinarith [mul_pos (mul_pos hc hc)
      (mul_pos (lt_trans one_half_pos hTc) (lt_trans one_half_pos hTc))]
  · have hs : swing (π - twistArg) = 13 * π / 20 := by rw [swing, sin_pi_sub, hT]; ring
    have ht : swing twistArg = 13 * π / 20 := by rw [swing, hT]; ring
    obtain ⟨l1, h1, d1⟩ := values_twist (Or.inl hs) (by rw [cos_pi_sub]; exact hTabs.2)
    obtain ⟨l2, h2, d2⟩ := values_twist (Or.inl ht) hTabs.1
    rw [hs, turning_twist.1, sin_neg, sin_pi_div_two, cos_pi_sub, hlo] at h1 d1
    rw [ht, turning_twist.1, sin_neg, sin_pi_div_two, hhi] at h2 d2
    refine ⟨⟨0, by simp [hs, ht]⟩, l1.trans l2.symm, by rw [h1, h2]; norm_num, ?_⟩
    simp only [d1, d2, cos_pi_sub]
    nlinarith [mul_pos (mul_pos hc hc)
      (mul_pos (lt_trans one_half_pos hTc) (lt_trans one_half_pos hTc))]
  all_goals
    have hA100 : swing claspArg = π := by rw [swing, hA]; ring
    have hπ : 4 * π / 5 < |π| := by rw [abs_of_pos pi_pos]; linarith [pi_pos]
    have hw : 0 < claspWeight claspArg := claspWeight_pos (by rw [hA]; norm_num)
    have hd : 0 < deriv spreadLevel (cos claspArg) := deriv_spreadLevel_pos (by
      rw [abs_of_pos hA0]; exact hA2)
    have hd' : 0 < deriv spreadLevel (-cos claspArg) := deriv_spreadLevel_pos (by
      rw [abs_neg, abs_of_pos hA0]; exact hA2)
  · have hs : swing (-claspArg) = -π := by rw [swing, sin_neg, hA]; ring
    obtain ⟨tc1, ts1⟩ := turning_cos_sin (θ := π) hπ.le
      (by rw [abs_of_pos pi_pos]; linarith [pi_pos])
    obtain ⟨tc2, ts2⟩ := turning_cos_sin (θ := -π) (by rw [abs_neg]; exact hπ.le)
      (by rw [abs_neg, abs_of_pos pi_pos]; linarith [pi_pos])
    refine ⟨⟨-1, by rw [hs, hA100]; push_cast; ring⟩, ?_, ?_, ?_⟩
    · simp [level, hs, hA100, tc1, tc2]
    · simp only [height, hs, hA100, tc1, ts1, tc2, ts2, claspHeight, claspWeight, sin_neg, neg_sq,
        mul_neg, sin_two_mul, cos_neg]
      rw [show smoothTransition _ = claspWeight claspArg from rfl]
      have := mul_pos hw (mul_pos (show (0 : ℝ) < sin claspArg by rw [hA]; norm_num) hA0)
      nlinarith
    · simp only [(hasDerivAt_level_of_le (s := -claspArg) (by rw [hs, abs_neg]; exact hπ)).deriv,
        (hasDerivAt_level_of_le (s := claspArg) (by rw [hA100]; exact hπ)).deriv, cos_neg, sin_neg,
        hA]
      nlinarith [mul_pos (mul_pos hc hA0) hd]
  · have hs : swing (π - claspArg) = π := by rw [swing, sin_pi_sub, hA]; ring
    have ht : swing (π + claspArg) = -π := by rw [swing, add_comm, sin_add_pi, hA]; ring
    have c1 : cos (π + claspArg) = -cos claspArg := by rw [add_comm, cos_add_pi]
    have s1 : sin (π + claspArg) = -sin claspArg := by rw [add_comm, sin_add_pi]
    obtain ⟨tc1, ts1⟩ := turning_cos_sin (θ := π) hπ.le
      (by rw [abs_of_pos pi_pos]; linarith [pi_pos])
    obtain ⟨tc2, ts2⟩ := turning_cos_sin (θ := -π) (by rw [abs_neg]; exact hπ.le)
      (by rw [abs_neg, abs_of_pos pi_pos]; linarith [pi_pos])
    refine ⟨⟨1, by rw [hs, ht]; push_cast; ring⟩, ?_, ?_, ?_⟩
    · simp [level, hs, ht, tc1, tc2, c1]
    · simp only [height, hs, ht, tc1, ts1, tc2, ts2, claspHeight, claspWeight, sin_pi_sub, s1,
        neg_sq,
        sin_two_mul, cos_pi_sub, c1]
      rw [show smoothTransition _ = claspWeight claspArg from rfl]
      have := mul_pos hw (mul_pos (show (0 : ℝ) < sin claspArg by rw [hA]; norm_num) hA0)
      nlinarith
    · simp only [(hasDerivAt_level_of_le (s := π - claspArg) (by rw [hs]; exact hπ)).deriv,
        (hasDerivAt_level_of_le (s := π + claspArg) (by rw [ht, abs_neg]; exact hπ)).deriv,
        cos_pi_sub, sin_pi_sub, c1, s1, hA]
      nlinarith [mul_pos (mul_pos hc hA0) hd']

/-! ### The two strands -/

/-- The level of the strand `a`. -/
def armLevel (a : Fin 2) : ℝ := if a = 0 then 3 / 4 else 1 / 4

/-- The parameter of the point of the strand `a` over `θ`. -/
def armParam (a : Fin 2) (θ : ℝ) : ℝ :=
  if a = 0 then arcsin (θ / (101 * π / 100)) else π - arcsin (θ / (101 * π / 100))

/-- The direction of the strand `a`. -/
def armSign (a : Fin 2) : ℝ := if a = 0 then 1 else -1

/-- The sine over `(-π/2, π/2)`. -/
theorem abs_sin_lt_of_abs_swing_lt {s : ℝ} (h : |swing s| < π / 2) : |sin s| < 50 / 101 := by
  rw [swing, abs_mul, abs_of_pos (show (0 : ℝ) < 101 * π / 100 by positivity)] at h
  nlinarith [pi_pos]

/-- The cosine over `(-π/2, π/2)`. -/
theorem half_lt_abs_cos_of_abs_swing_lt {s : ℝ} (h : |swing s| < π / 2) : 1 / 2 < |cos s| := by
  have h1 := abs_sin_lt_of_abs_swing_lt h
  have h2 := sin_sq_add_cos_sq s
  rw [← sq_abs (sin s), ← sq_abs (cos s)] at h2
  nlinarith [abs_nonneg (sin s), abs_nonneg (cos s)]

/-- The point of a strand over `θ`. -/
theorem armParam_spec (a : Fin 2) {θ : ℝ} (h : |θ| < π / 2) :
    swing (armParam a θ) = θ ∧ 1 / 2 < armSign a * cos (armParam a θ) := by
  have hπ := pi_pos
  set u := θ / (101 * π / 100) with hu
  have hu1 : |u| < 1 := by
    rw [hu, abs_div, div_lt_one (by positivity),
      abs_of_pos (show (0 : ℝ) < 101 * π / 100 by positivity)]
    linarith
  obtain ⟨hu2, hu3⟩ := abs_lt.1 hu1
  have hsw : swing (arcsin u) = θ := by
    rw [swing, sin_arcsin hu2.le hu3.le, hu]
    field_simp
  have hcos : 1 / 2 < cos (arcsin u) := by
    have := half_lt_abs_cos_of_abs_swing_lt (s := arcsin u) (by rwa [hsw])
    rwa [abs_of_nonneg (cos_arcsin_nonneg u)] at this
  fin_cases a
  · simp only [armParam, armSign, ← hu]
    simpa [one_div] using And.intro hsw hcos
  · simp only [armParam, armSign, ← hu]
    simpa [swing, one_div] using And.intro hsw hcos

/-- A point over `(-π/2, π/2)` lies on one of the strands. -/
theorem exists_armParam {s : ℝ} (h : |swing s| < π / 2) :
    ∃ a, ∃ n : ℤ, s - armParam a (swing s) = n * (2 * π) := by
  obtain ⟨h0, hc0⟩ := armParam_spec 0 h
  have hsin : sin s = sin (armParam 0 (swing s)) := by
    simp only [swing] at h0 ⊢
    exact (mul_left_cancel₀ (by positivity) h0).symm
  rcases exists_int_of_sin_eq hsin with h1 | h1
  · exact ⟨0, h1⟩
  · exact ⟨1, by simpa [armParam] using h1⟩

/-- On a strand over `(-π/2, π/2)` the level is constant and the height vanishes. -/
theorem values_arm (a : Fin 2) {s : ℝ} (h : |swing s| < π / 2) (ha : 1 / 2 < armSign a * cos s) :
    level s = armLevel a ∧ height s = 0 ∧ deriv level s = 0 := by
  have ht := turning_of_abs_le h.le
  have hw : claspHeight s = 0 := by
    rw [claspHeight, claspWeight_eq_zero, zero_mul]
    have := abs_sin_lt_of_abs_swing_lt h
    rw [← sq_abs]
    nlinarith [abs_nonneg (sin s)]
  refine ⟨?_, by simp [height, ht, hw], ?_⟩
  · rw [level, ht, cos_zero, one_mul]
    fin_cases a <;> simp [armLevel, armSign] at ha ⊢
    · rw [spreadLevel_of_le (by linarith)]
    · rw [spreadLevel_of_le_neg (by linarith)]; norm_num
  · refine ((hasDerivAt_spreadLevel_cos (half_lt_abs_cos_of_abs_swing_lt h)).congr_of_eventuallyEq
      ?_).deriv
    filter_upwards [(((hasDerivAt_swing s).continuousAt).abs).eventually (gt_mem_nhds h)] with x hx
    rw [level, turning_of_abs_le hx.le, cos_zero, one_mul]

end Knot.TrefoilDouble
