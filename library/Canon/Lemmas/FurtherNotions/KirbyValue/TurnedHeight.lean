/-
The height along a leg that is turned round a coupon.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.TurnedLeg
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# The height along a turned leg

A lower leg of a coupon is turned round the coupon.  For a suitable angle the leg starts on the
upper side of the coupon, rises up to one highest point and then falls.

## Main definitions

* `FurtherNotions.RelativeHandlebody.steepAngle`: the angle with the upward direction near the
  highest point.
* `FurtherNotions.RelativeHandlebody.legAngle`: the angle with the upward direction.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_isTurnAngle_eq`: a decreasing function gives angles at both
  feet.
* `FurtherNotions.RelativeHandlebody.exists_isHookAngle`: angles with one highest point.
-/

open Set Function Filter Topology RibbonGraphB Polynomial
open Real (sin cos)
open scoped ContDiff Real

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A decreasing function on `[1, ∞)` is continued to the angles at both feet of a handle. -/
theorem exists_isTurnAngle_eq {B : ℝ → ℝ} {a b c : ℝ} (hB : ContDiff ℝ ∞ B) (hanti : Antitone B)
    (hc : 1 < c) (ha : 1 < a) (hab : a < b) (hb : b < 2) (h1 : ∀ x ≤ c, B x = 5 * π / 6)
    (h0 : ∀ x, a ≤ x → B x = 0) : ∃ β, IsTurnAngle β b ∧ ∀ x, c⁻¹ < x → β x = B x := by
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith
  let β (x : ℝ) : ℝ := if 0 < x then B (max x x⁻¹) else 0
  have e1 : ∀ x, c⁻¹ < x → β x = B x := fun x hx => by
    have hx0 : 0 < x := (inv_pos.2 hc0).trans hx
    have h2 : x⁻¹ < c := inv_lt_of_inv_lt₀ hc0 hx
    simp only [β, if_pos hx0]
    rcases le_total x x⁻¹ with h | h
    · rw [max_eq_right h, h1 _ h2.le, h1 _ (h.trans h2.le)]
    · rw [max_eq_left h]
  have e2 : ∀ x ∈ Ioo (0 : ℝ) 1, β x = B x⁻¹ := fun x hx => by
    simp only [β, if_pos hx.1, max_eq_right (hx.2.le.trans ((one_le_inv₀ hx.1).2 hx.2.le))]
  have e3 : ∀ x, β x ≠ 0 → x ∈ Icc a⁻¹ a := fun x hx => by
    have h2 : 0 < x := by_contra fun h => hx (if_neg h)
    simp only [β, if_pos h2] at hx
    have h3 : max x x⁻¹ < a := by_contra fun h => hx (h0 _ (not_lt.1 h))
    exact ⟨(inv_le_comm₀ ha0 h2).2 ((le_max_right _ _).trans h3.le), (le_max_left _ _).trans h3.le⟩
  refine ⟨β, ⟨contDiff_iff_contDiffAt.2 fun x => ?_, ha.trans hab, hb, ?_, ?_, ?_, fun x => ?_⟩, e1⟩
  · rcases lt_or_ge x a⁻¹ with h | h
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with z hz
      exact by_contra fun h' => hz.not_ge (e3 z h').1
    rcases lt_or_ge x 1 with h' | h'
    · have hx0 : 0 < x := (inv_pos.2 ha0).trans_le h
      refine (hB.contDiffAt.comp x (contDiffAt_inv ℝ hx0.ne')).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx0 h'] with z hz using e2 z hz
    · refine hB.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ((inv_lt_one_of_one_lt₀ hc).trans_le h')] with z hz using e1 z hz
  · filter_upwards [Ioo_mem_nhds (inv_lt_one_of_one_lt₀ hc) hc] with x hx
    rw [e1 x hx.1, h1 x hx.2.le]
  · intro x hx y hy hxy
    have h2 := inv_lt_one_of_one_lt₀ hc
    rw [e1 x (h2.trans_le hx), e1 y (h2.trans_le hy)]
    exact hanti hxy
  · exact (closure_minimal e3 isClosed_Icc).trans fun x hx =>
      ⟨(inv_strictAnti₀ ha0 hab).trans_le hx.1, hx.2.trans_lt hab⟩
  · simp only [β, inv_pos, inv_inv, max_comm]

/-! ### An angle with one highest point -/

/-- The angle between the turned leg and the upward direction, up to its highest point. -/
def steepAngle (x : ℝ) : ℝ :=
  π / 6 + π / 3 * (Real.exp 4 * expNegInvGlue (20 / 7 * (x - 13 / 10)))

/-- The angle between the turned leg and the upward direction. -/
def legAngle (x : ℝ) : ℝ :=
  steepAngle x + smoothStep (139 / 100) (7 / 5) x * (π - steepAngle x)

/-- The angle with the upward direction near the highest point is a smooth function. -/
theorem contDiff_steepAngle : ContDiff ℝ ∞ steepAngle :=
  contDiff_const.add (contDiff_const.mul (contDiff_const.mul (expNegInvGlue.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))))

/-- The angle with the upward direction is a smooth function. -/
theorem contDiff_legAngle : ContDiff ℝ ∞ legAngle :=
  contDiff_steepAngle.add ((contDiff_smoothStep _ _).mul (contDiff_const.sub contDiff_steepAngle))

/-- Up to the distance `13 / 10` the angle is `π / 6`. -/
theorem steepAngle_of_le {x : ℝ} (hx : x ≤ 13 / 10) : steepAngle x = π / 6 := by
  rw [steepAngle, expNegInvGlue.zero_of_nonpos (by linarith), mul_zero, mul_zero, add_zero]

/-- At the distance `111 / 80` the leg is horizontal. -/
theorem steepAngle_middle : steepAngle (111 / 80) = π / 2 := by
  rw [steepAngle, expNegInvGlue, if_neg (by norm_num), ← Real.exp_add]
  norm_num
  ring

/-- The angle near the highest point grows with the distance. -/
theorem monotone_steepAngle : Monotone steepAngle := fun x y hxy => by
  have h := expNegInvGlue.monotone
    (show 20 / 7 * (x - 13 / 10) ≤ 20 / 7 * (y - 13 / 10) by linarith)
  have h1 := Real.pi_pos
  have h2 := Real.exp_pos 4
  rw [steepAngle, steepAngle]
  gcongr

/-- Up to the distance `7 / 5` the angle is at most `π`. -/
theorem steepAngle_le {x : ℝ} (hx : x ≤ 7 / 5) : steepAngle x ≤ π := by
  refine (monotone_steepAngle hx).trans ?_
  have h1 : Real.exp 4 * expNegInvGlue (20 / 7 * (7 / 5 - 13 / 10)) = Real.exp (1 / 2) := by
    rw [expNegInvGlue, if_neg (by norm_num), ← Real.exp_add]
    norm_num
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have h3 := Real.add_one_le_exp (-(1 / 2))
    rw [Real.exp_neg] at h3
    have h4 := (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).1 h3
    norm_num at h4 ⊢
    exact h4
  rw [steepAngle, h1]
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ π / 3 by positivity)
  linarith [Real.pi_pos]

/-- The derivative of the angle. -/
def steepAngle' (x : ℝ) : ℝ :=
  20 / 21 * π * Real.exp 4 * ((20 / 7 * (x - 13 / 10))⁻¹ ^ 2 *
    expNegInvGlue (20 / 7 * (x - 13 / 10)))

/-- The derivative of the angle near the highest point. -/
theorem hasDerivAt_steepAngle (x : ℝ) : HasDerivAt steepAngle (steepAngle' x) x := by
  have h1 : HasDerivAt (fun x : ℝ => 20 / 7 * (x - 13 / 10)) (20 / 7 * 1) x :=
    ((hasDerivAt_id x).sub_const _).const_mul _
  have h2 := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (20 / 7 * (x - 13 / 10))
  have h3 := (((h2.comp x h1).const_mul (Real.exp 4)).const_mul (π / 3)).const_add (π / 6)
  simp only [comp_def, eval_one, one_mul] at h3
  refine h3.congr_deriv ?_
  simp [steepAngle']
  ring

/-- Up to the distance `7 / 5` the second derivative of the angle is not negative. -/
theorem exists_hasDerivAt_steepAngle' {x : ℝ} (hx : x ≤ 7 / 5) :
    ∃ y ≥ 0, HasDerivAt steepAngle' y x := by
  have h1 : HasDerivAt (fun x : ℝ => 20 / 7 * (x - 13 / 10)) (20 / 7 * 1) x :=
    ((hasDerivAt_id x).sub_const _).const_mul _
  have h2 := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (X ^ 2) (20 / 7 * (x - 13 / 10))
  have h3 := (h2.comp x h1).const_mul (20 / 21 * π * Real.exp 4)
  simp only [comp_def, eval_pow, eval_X] at h3
  refine ⟨_, ?_, h3⟩
  have h4 : 0 ≤ (20 / 7 * (x - 13 / 10))⁻¹ ^ 2 - 2 * (20 / 7 * (x - 13 / 10))⁻¹ := by
    rcases le_or_gt (20 / 7 * (x - 13 / 10)) 0 with h | h
    · have := inv_nonpos.2 h
      nlinarith
    · have : 2 ≤ (20 / 7 * (x - 13 / 10))⁻¹ := (le_inv_comm₀ two_pos h).2 (by linarith)
      nlinarith
  have h5 := expNegInvGlue.nonneg (20 / 7 * (x - 13 / 10))
  simp only [eval_mul, eval_pow, eval_X, eval_sub, derivative_X_pow, map_natCast]
  have h6 := Real.pi_pos
  have h7 := Real.exp_pos 4
  norm_num at h4 ⊢
  positivity

/-- The derivative of the angle is not negative. -/
theorem steepAngle'_nonneg (x : ℝ) : 0 ≤ steepAngle' x := by
  have h1 := expNegInvGlue.nonneg (20 / 7 * (x - 13 / 10))
  have h2 := Real.pi_pos
  have h3 := Real.exp_pos 4
  rw [steepAngle']
  positivity

/-- Beyond the distance `13 / 10` the derivative of the angle is positive. -/
theorem steepAngle'_pos {x : ℝ} (hx : 13 / 10 < x) : 0 < steepAngle' x := by
  have h0 : 0 < 20 / 7 * (x - 13 / 10) := by linarith
  have h1 := expNegInvGlue.pos_of_pos h0
  have h2 := Real.pi_pos
  have h3 := Real.exp_pos 4
  have h4 := inv_pos.2 h0
  rw [steepAngle']
  positivity

/-- Up to the distance `13 / 10` the derivative of the angle is zero. -/
theorem steepAngle'_of_le {x : ℝ} (hx : x ≤ 13 / 10) : steepAngle' x = 0 := by
  rw [steepAngle', expNegInvGlue.zero_of_nonpos (by linarith), mul_zero, mul_zero]

/-- Up to the distance `139 / 100` the angle is that of `steepAngle`. -/
theorem legAngle_of_le {x : ℝ} (hx : x ≤ 139 / 100) : legAngle x = steepAngle x := by
  rw [legAngle, smoothStep_of_le (by norm_num) hx, zero_mul, add_zero]

/-- From the distance `7 / 5` on the leg points downwards. -/
theorem legAngle_of_ge {x : ℝ} (hx : 7 / 5 ≤ x) : legAngle x = π := by
  rw [legAngle, smoothStep_of_ge (by norm_num) hx]
  ring

/-- The derivative of the angle with the upward direction exists and is not negative. -/
theorem exists_hasDerivAt_legAngle (x : ℝ) : ∃ y ≥ 0, HasDerivAt legAngle y x := by
  rcases le_or_gt x (7 / 5) with hx | hx
  · have h1 := hasDerivAt_steepAngle x
    have h2 := ((contDiff_smoothStep (139 / 100) (7 / 5)).differentiable (by simp) x).hasDerivAt
    refine ⟨steepAngle' x * (1 - smoothStep (139 / 100) (7 / 5) x) +
      deriv (smoothStep (139 / 100) (7 / 5)) x * (π - steepAngle x), ?_,
      (h1.add (h2.mul (h1.const_sub π))).congr_deriv ?_⟩
    · exact add_nonneg (mul_nonneg (steepAngle'_nonneg x) (sub_nonneg.2 (smoothStep_le_one _ _ _)))
        (mul_nonneg (deriv_smoothStep_nonneg (by norm_num) x) (sub_nonneg.2 (steepAngle_le hx)))
    · ring
  · refine ⟨0, le_rfl, (hasDerivAt_const x π).congr_of_eventuallyEq ?_⟩
    filter_upwards [lt_mem_nhds hx] with z hz using legAngle_of_ge hz.le

/-- The angle with the upward direction grows with the distance. -/
theorem monotone_legAngle : Monotone legAngle :=
  monotone_of_deriv_nonneg (contDiff_legAngle.differentiable (by simp)) fun x => by
    obtain ⟨y, hy, h⟩ := exists_hasDerivAt_legAngle x
    rwa [h.deriv]

/-- **The leg rises up to one highest point**, and then it falls. -/
theorem exists_peak : ∃ μ ∈ Ioo (13 / 10 : ℝ) (7 / 5),
    (∀ x, 1 ≤ x → x ≠ μ → 0 < (μ - x) * deriv (fun x => x * cos (legAngle x)) x) ∧
      iteratedDeriv 2 (fun x => x * cos (legAngle x)) μ < 0 := by
  set D : ℝ → ℝ := fun x => cos (steepAngle x) - x * (sin (steepAngle x) * steepAngle' x) with hD
  have e1 : ∀ x < 139 / 100, deriv (fun x => x * cos (legAngle x)) x = D x := fun x hx => by
    have h1 := (hasDerivAt_id x).mul (hasDerivAt_steepAngle x).cos
    refine (h1.congr_of_eventuallyEq (f₁ := fun x => x * cos (legAngle x)) ?_).deriv.trans ?_
    · filter_upwards [gt_mem_nhds hx] with z hz
      rw [legAngle_of_le hz.le]
      rfl
    · simp [hD]
      ring
  have hD' : ∀ x ∈ Ioo (13 / 10 : ℝ) (111 / 80), ∃ y < 0, HasDerivAt D y x := fun x hx => by
    obtain ⟨y, hy, h1⟩ := exists_hasDerivAt_steepAngle' (x := x) (by linarith [hx.2])
    have h2 := hasDerivAt_steepAngle x
    refine ⟨_, ?_, h2.cos.sub ((hasDerivAt_id x).mul (h2.sin.mul h1))⟩
    have h3 : π / 6 ≤ steepAngle x := steepAngle_of_le le_rfl ▸ monotone_steepAngle hx.1.le
    have h4 : steepAngle x ≤ π / 2 := steepAngle_middle ▸ monotone_steepAngle hx.2.le
    have h5 := Real.pi_pos
    have h6 := Real.sin_pos_of_pos_of_lt_pi (x := steepAngle x) (by linarith) (by linarith)
    have h7 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := steepAngle x) (by linarith) h4
    have h8 := steepAngle'_pos hx.1
    have h9 : 0 < x := by linarith [hx.1]
    have h10 := mul_pos h6 h8
    have : 0 ≤ x * (cos (steepAngle x) * steepAngle' x * steepAngle' x +
      sin (steepAngle x) * y) := by positivity
    simp only [id, one_mul]
    linarith
  have hc : Continuous D := by
    have h1 : Continuous steepAngle := contDiff_steepAngle.continuous
    have h2 : Continuous steepAngle' := by
      have := contDiff_steepAngle.continuous_deriv (by simp)
      rwa [show deriv steepAngle = steepAngle' from
        funext fun x => (hasDerivAt_steepAngle x).deriv] at this
    fun_prop
  have hanti : StrictAntiOn D (Icc (13 / 10) (111 / 80)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      obtain ⟨y, hy, h⟩ := hD' x hx
      rwa [h.deriv]
  have hs : StrictMonoOn steepAngle (Icc (111 / 80) (139 / 100)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_steepAngle.continuous.continuousOn
      fun x hx => by
        rw [(hasDerivAt_steepAngle x).deriv]
        exact steepAngle'_pos (by linarith [(interior_subset hx).1])
  have h0 : ∀ x ≤ 13 / 10, 0 < D x := fun x hx => by
    simp [hD, steepAngle_of_le hx, steepAngle'_of_le hx]
  have h1 : D (111 / 80) < 0 := by
    have := steepAngle'_pos (x := 111 / 80) (by norm_num)
    simp only [hD, steepAngle_middle, Real.cos_pi_div_two, Real.sin_pi_div_two]
    linarith
  obtain ⟨μ, hμ, hμ0⟩ := intermediate_value_Ioo' (by norm_num) hc.continuousOn
    (show (0 : ℝ) ∈ Ioo (D (111 / 80)) (D (13 / 10)) from ⟨h1, h0 _ le_rfl⟩)
  refine ⟨μ, ⟨hμ.1, by linarith [hμ.2]⟩, fun x hx hne => ?_, ?_⟩
  · rcases le_or_gt x (13 / 10) with h2 | h2
    · rw [e1 x (by linarith)]
      exact mul_pos (by linarith [hμ.1]) (h0 x h2)
    rcases le_or_gt x (111 / 80) with h3 | h3
    · rw [e1 x (by linarith)]
      rcases hne.lt_or_gt with h4 | h4
      · exact mul_pos (sub_pos.2 h4)
          (hμ0.symm.trans_lt (hanti ⟨h2.le, h3⟩ (Ioo_subset_Icc_self hμ) h4))
      · exact mul_pos_of_neg_of_neg (sub_neg.2 h4)
          ((hanti (Ioo_subset_Icc_self hμ) ⟨h2.le, h3⟩ h4).trans_eq hμ0)
    · refine mul_pos_of_neg_of_neg (by linarith [hμ.2]) ?_
      obtain ⟨y, hy, h⟩ := exists_hasDerivAt_legAngle x
      have h4 := (hasDerivAt_id x).mul h.cos
      have h5 : π / 2 < legAngle x := by
        rw [← steepAngle_middle]
        refine (hs ⟨le_rfl, by norm_num⟩ ⟨le_min h3.le (by norm_num), min_le_right x _⟩
          (lt_min h3 (by norm_num))).trans_le ?_
        rw [← legAngle_of_le (min_le_right x _)]
        exact monotone_legAngle (min_le_left _ _)
      have h6 : legAngle x ≤ π := by
        rw [← legAngle_of_ge (le_max_right x (7 / 5))]
        exact monotone_legAngle (le_max_left _ _)
      have h7 := Real.cos_neg_of_pi_div_two_lt_of_lt h5 (by linarith [Real.pi_pos])
      have h8 := Real.sin_nonneg_of_nonneg_of_le_pi (x := legAngle x) (by linarith [Real.pi_pos]) h6
      rw [show deriv (fun x => x * cos (legAngle x)) x = _ from h4.deriv]
      have h9 := mul_nonneg (zero_le_one.trans hx) (mul_nonneg h8 hy)
      simp only [id, one_mul]
      linarith
  · obtain ⟨y, hy, h⟩ := hD' μ hμ
    have h2 : deriv (fun x => x * cos (legAngle x)) =ᶠ[𝓝 μ] D := by
      filter_upwards [gt_mem_nhds (show μ < 139 / 100 by linarith [hμ.2])] with x hx using e1 x hx
    rwa [iteratedDeriv_succ, iteratedDeriv_one, h2.deriv_eq, h.deriv]

/-- The leg that is turned by the angles `β` starts in a constant direction, rises up to the
distance `μ` from the centre of the foot and then falls. -/
structure IsHookAngle (β : ℝ → ℝ) (μ : ℝ) : Prop extends IsTurnAngle β (141 / 100) where
  eq_of_mem : ∀ x ∈ Ioo (10 / 13 : ℝ) (13 / 10), β x = 5 * π / 6
  mem : μ ∈ Ioo (13 / 10 : ℝ) (7 / 5)
  deriv_pos : ∀ x, 1 ≤ x → x ≠ μ → 0 < (μ - x) * deriv (fun x => turnedLeg β x 2) x
  iteratedDeriv_neg : iteratedDeriv 2 (fun x => turnedLeg β x 2) μ < 0

/-- **There are such angles.** -/
theorem exists_isHookAngle : ∃ β μ, IsHookAngle β μ := by
  obtain ⟨μ, hμ, h1, h2⟩ := exists_peak
  have h3 : ∀ x ≤ 13 / 10, π - legAngle x = 5 * π / 6 := fun x hx => by
    rw [legAngle_of_le (by linarith), steepAngle_of_le hx]
    ring
  obtain ⟨β, hβ, h4⟩ := exists_isTurnAngle_eq (B := fun x => π - legAngle x) (a := 7 / 5)
    (b := 141 / 100) (c := 13 / 10) (contDiff_const.sub contDiff_legAngle)
    (fun x y hxy => sub_le_sub_left (monotone_legAngle hxy) π) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h3 fun x hx => by rw [legAngle_of_ge hx, sub_self]
  have h5 : ∀ x, 1 ≤ x →
      (fun x => turnedLeg β x 2) =ᶠ[𝓝 x] fun x => x * cos (legAngle x) := fun x hx => by
    filter_upwards [lt_mem_nhds (show (13 / 10 : ℝ)⁻¹ < x by linarith)] with z hz
    show -(z * cos (β z)) = _
    rw [h4 z hz, Real.cos_pi_sub]
    ring
  refine ⟨β, μ, hβ, fun x hx => ?_, hμ, fun x hx hne => ?_, ?_⟩
  · rw [h4 x (by linarith [hx.1]), h3 x hx.2.le]
  · rw [(h5 x hx).deriv_eq]
    exact h1 x hx hne
  · rw [(h5 μ (by linarith [hμ.1])).iteratedDeriv_eq]
    exact h2

end FurtherNotions.RelativeHandlebody

end
