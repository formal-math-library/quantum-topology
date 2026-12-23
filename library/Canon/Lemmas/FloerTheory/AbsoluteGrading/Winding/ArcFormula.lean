/-
The turning of an embedded arc of the plane between an outer point and a round hole.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.ArcTurning
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The turning of an arc from outside to a hole

Let an embedded regular arc start farther from the origin than all its other points and end nearer
to a point `P` than all its other points, as an arc from outside all the holes to the round rim of
the hole round `P` does.  Seen from the start the other points lie in a half plane, and so do they
seen from the end and turned by their direction from `P`.  So the velocity turns exactly as the arc
does round `P`, up to principal arguments at the two ends.

## Main results

* `FloerTheory.AbsoluteGrading.im_increment_deriv_eq`: the turning of such an arc.
* `FloerTheory.AbsoluteGrading.exists_contDiff_eqOn`: a regular arc on a closed interval is the
  restriction of one on the line.
-/

open Set Complex Teichmuller.Umlaufsatz FloerAnalysis.Increment
open scoped ContDiff Interval

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {c f f' : ℝ → ℂ} {a b : ℝ} {P : ℂ}

/-- A curve with continuous derivative on a closed interval extends to the line. -/
theorem exists_contDiff_eqOn (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x) (hf' : ContinuousOn f' (Icc a b)) :
    ∃ c : ℝ → ℂ, ContDiff ℝ 1 c ∧ EqOn c f (Icc a b) ∧ EqOn (deriv c) f' (Icc a b) := by
  set u : ℝ → ℂ := IccExtend hab (Icc a b |>.domRestrict f')
  have hu : Continuous u := hf'.domRestrict.Icc_extend'
  have hue : EqOn u f' (Icc a b) := fun x hx => IccExtend_of_mem hab _ hx
  set c : ℝ → ℂ := fun x => f a + ∫ t in a..x, u t with hc
  have hd : ∀ x, HasDerivAt c (u x) x := fun x =>
    (intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable _ _)
      (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt).const_add _
  refine ⟨c, contDiff_one_iff_deriv.2 ⟨fun x => (hd x).differentiableAt,
    by simpa only [show deriv c = u from funext fun x => (hd x).deriv] using hu⟩, fun x hx => ?_,
    fun x hx => (hd x).deriv.trans (hue hx)⟩
  refine eq_of_has_deriv_right_eq (f' := f')
    (fun y hy => ((hd y).hasDerivWithinAt).congr_deriv (hue (Ico_subset_Icc_self hy)))
    (fun y hy => ?_) (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y hy => (hf y hy).continuousWithinAt) (by simp [hc]) x hx
  exact (hf y (Ico_subset_Icc_self hy)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hy)

/-- The real part of `1 - z` is positive for `z` in the open unit disc. -/
theorem re_one_sub_pos {z : ℂ} (h : ‖z‖ < 1) : 0 < (1 - z).re := by
  simp only [sub_re, one_re]
  linarith [re_le_norm z]

/-- The imaginary part of the increment of a function in a closed half plane off zero is the
difference of the principal arguments. -/
theorem im_increment_eq_arg {h : ℝ → ℂ} (hc : ContinuousOn h (uIcc a b))
    (hre : ∀ x ∈ uIcc a b, 0 ≤ (h x).re) (h0 : ∀ x ∈ uIcc a b, h x ≠ 0) :
    (increment h a b).im = arg (h b) - arg (h a) := by
  have hs : ∀ x ∈ uIcc a b, h x ∈ slitPlane := fun x hx => by
    rcases (hre x hx).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr fun hi => h0 x hx (Complex.ext heq.symm hi)
  rw [increment_eq (hc.clog hs) fun x hx => exp_log (h0 x hx), sub_im, log_im, log_im]

/-- **The turning of an embedded arc from outside to a hole** round `P`. -/
theorem im_increment_deriv_eq (hc : ContDiff ℝ 1 c) (hab : a < b)
    (hreg : ∀ t ∈ Icc a b, deriv c t ≠ 0) (hinj : InjOn c (Icc a b))
    (hstart : ∀ x ∈ Ioc a b, ‖c x‖ < ‖c a‖) (hend : ∀ x ∈ Ico a b, ‖c b - P‖ < ‖c x - P‖)
    (hP : ‖P‖ < ‖c a‖) (hb : c b ≠ P) :
    (increment (deriv c) a b).im = (increment (fun x => P - c x) a b).im +
      arg (deriv c b / (P - c b)) + arg (1 - P / c a) - arg (-deriv c a / c a) := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hA : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hB : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hca : c a ≠ 0 := fun e => by rw [e, norm_zero] at hP; exact (norm_nonneg P).not_gt hP
  have hPc : ∀ x ∈ Icc a b, P - c x ≠ 0 := fun x hx e => by
    rcases hx.2.lt_or_eq with hlt | rfl
    · have := hend x ⟨hx.1, hlt⟩
      rw [show c x - P = -(P - c x) by ring, e, neg_zero, norm_zero] at this
      exact (norm_nonneg _).not_gt this
    · exact hb (sub_eq_zero.1 e).symm
  have hms : ∀ e ∈ Icc a b, ∀ x ∈ Icc a b, meanSlope c e x ≠ 0 := fun e he x hx =>
    meanSlope_ne_zero hc hreg hinj he hx
  have hmc : ∀ e, Continuous (meanSlope c e) := fun e =>
    (continuous_meanSlope hc).comp (Continuous.prodMk_right e)
  have hsec : ∀ {e x : ℝ}, e ≠ x → meanSlope c e x = (c x - c e) / ((x - e : ℝ) : ℂ) :=
    fun {e x} h => by
      rw [eq_div_iff (ofReal_ne_zero.2 (sub_ne_zero.2 h.symm)), mul_comm, sub_mul_meanSlope hc]
  -- seen from the start
  set w : ℝ → ℂ := fun x => meanSlope c a x / -c a with hw
  have hwc : Continuous w := (hmc a).div_const _
  have hw0 : ∀ x ∈ Icc a b, w x ≠ 0 := fun x hx =>
    div_ne_zero (hms a hA x hx) (neg_ne_zero.2 hca)
  have hwe : ∀ x ∈ Ioc a b, w x = (((x - a)⁻¹ : ℝ) : ℂ) * (1 - c x / c a) := fun x hx => by
    simp only [hw, hsec hx.1.ne, ofReal_inv]
    field_simp
    ring
  have hwre : ∀ x ∈ Icc a b, 0 ≤ (w x).re := by
    rw [← closure_Ioc hab.ne]
    refine le_on_closure (fun x hx => ?_) continuousOn_const
      (continuous_re.comp hwc).continuousOn
    rw [hwe x hx, re_ofReal_mul]
    refine mul_nonneg (inv_nonneg.2 (by linarith [hx.1])) (re_one_sub_pos ?_).le
    rw [norm_div, div_lt_one (norm_pos_iff.2 hca)]
    exact hstart x hx
  -- seen from the end, turned by the direction from the centre
  set v : ℝ → ℂ := fun x => meanSlope c b x / (P - c x) with hv
  have hvc : ContinuousOn v (Icc a b) :=
    (hmc b).continuousOn.div (continuous_const.sub hc.continuous).continuousOn hPc
  have hv0 : ∀ x ∈ Icc a b, v x ≠ 0 := fun x hx => div_ne_zero (hms b hB x hx) (hPc x hx)
  have hve : ∀ x ∈ Ico a b,
      v x = (((b - x)⁻¹ : ℝ) : ℂ) * (1 - (P - c b) / (P - c x)) := fun x hx => by
    have h1 := hPc x ⟨hx.1, hx.2.le⟩
    simp only [hv, meanSlope_comm hc b x, hsec hx.2.ne, ofReal_inv]
    field_simp
    ring
  have hlt : ∀ x ∈ Ico a b, ‖(P - c b) / (P - c x)‖ < 1 := fun x hx => by
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hPc x ⟨hx.1, hx.2.le⟩)), norm_sub_rev,
      norm_sub_rev P]
    exact hend x hx
  have hvre : ∀ x ∈ Icc a b, 0 ≤ (v x).re := by
    rw [← closure_Ico hab.ne] at hvc ⊢
    refine le_on_closure (fun x hx => ?_) continuousOn_const
      (continuous_re.comp_continuousOn hvc)
    rw [hve x hx, re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.2 (by linarith [hx.2])) (re_one_sub_pos (hlt x hx)).le
  have e₁ : (increment (meanSlope c a) a b).im = arg (w b) - arg (w a) := by
    have h := increment_mul (a := a) (b := b) (f := w) (g := fun _ => -c a) hwc.continuousOn
      (fun x hx => hw0 x (hu ▸ hx)) continuousOn_const fun x _ => neg_ne_zero.2 hca
    rw [increment_congr (g := meanSlope c a) fun x _ => div_mul_cancel₀ _ (neg_ne_zero.2 hca),
      increment_eq (f := fun _ => -c a) (L := fun _ => log (-c a)) continuousOn_const
        fun x _ => exp_log (neg_ne_zero.2 hca), sub_self, add_zero] at h
    rw [h, im_increment_eq_arg (hwc.continuousOn) (fun x hx => hwre x (hu ▸ hx))
      fun x hx => hw0 x (hu ▸ hx)]
  have e₂ : (increment (meanSlope c b) a b).im =
      (increment (fun x => P - c x) a b).im + (arg (v b) - arg (v a)) := by
    have h := increment_mul (a := a) (b := b) (f := v) (g := fun x => P - c x) (hu ▸ hvc)
      (fun x hx => hv0 x (hu ▸ hx)) (continuous_const.sub hc.continuous).continuousOn
      fun x hx => hPc x (hu ▸ hx)
    rw [increment_congr (g := meanSlope c b) fun x hx => div_mul_cancel₀ _ (hPc x (hu ▸ hx))] at h
    rw [h, add_im, im_increment_eq_arg (hu ▸ hvc) (fun x hx => hvre x (hu ▸ hx))
      fun x hx => hv0 x (hu ▸ hx)]
    ring
  -- the principal arguments at the far ends
  have e₃ : arg (w b) - arg (v a) = arg (1 - P / c a) := by
    rw [hwe b ⟨hab, le_rfl⟩, hve a ⟨le_rfl, hab⟩, arg_real_mul _ (inv_pos.2 (sub_pos.2 hab)),
      arg_real_mul _ (inv_pos.2 (sub_pos.2 hab))]
    set X := 1 - c b / c a
    set Y := 1 - (P - c b) / (P - c a)
    set Z := 1 - P / c a
    have hY : 0 < Y.re := re_one_sub_pos (hlt a ⟨le_rfl, hab⟩)
    have hZ : 0 < Z.re := re_one_sub_pos (by rwa [norm_div, div_lt_one (norm_pos_iff.2 hca)])
    have hXYZ : X = Y * Z := by
      have h1 := hPc a hA
      simp only [X, Y, Z]
      field_simp
      ring
    have hmem : arg Y + arg Z ∈ Ioc (-Real.pi) Real.pi := by
      obtain ⟨y₁, y₂⟩ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hY))
      obtain ⟨z₁, z₂⟩ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hZ))
      constructor <;> linarith
    rw [hXYZ, arg_mul (fun e => hY.ne' (by rw [e, zero_re])) (fun e => hZ.ne' (by rw [e, zero_re]))
      hmem]
    ring
  have e₄ : w a = -deriv c a / c a := by simp only [hw, meanSlope_self, div_neg, neg_div]
  have e₅ : v b = deriv c b / (P - c b) := by simp only [hv, meanSlope_self]
  rw [increment_deriv_eq_secants hc (fun t ht => hreg t (hu ▸ ht)) (hu ▸ hinj), add_im, e₁, e₂,
    ← e₃, e₄, e₅]
  ring

end FloerTheory.AbsoluteGrading
