/-
The Cauchy-Riemann equation for functions on a cylinder.
-/
import Canon.Lemmas.FloerApplications.Taubes.CylinderEquation
import Canon.Lemmas.FloerAnalysis.CR.ModelSection
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Division

/-!
# The equation `∂h/∂x + i ∂h/∂y = b` on a cylinder

On `ℝ × ℝ/ℤ` there are solutions as small as the right-hand side on the left end and others as
small on the right end.  Their difference is holomorphic and grows slowly, so it is a constant, and
the mean over the circles shows that this is the integral of the right-hand side.

## Main result

* `FurtherProofs.PropertyP.exists_dbar_eq_cylinder`: a solution on the plane modulo `2 i` with
  limits at both ends.
-/

open scoped ContDiff Topology Real
open Set Filter MeasureTheory
open FarFloer.Taubes

noncomputable section

namespace FurtherProofs.PropertyP

/-- A smooth function on the cylinder `ℝ × ℝ/ℤ` bounded by `exp (a s)`, for `a` outside `2π ℤ`, is
the right-hand side of a solution with such a bound. -/
theorem exists_solution_le {a C : ℝ} (ha : ∀ n : ℤ, a ≠ 2 * π * n) {f : ℝ → ℝ → ℂ}
    (hf : IsPeriodicField f) (hC : ∀ s t, ‖f s t‖ ≤ C * Real.exp (a * s)) :
    ∃ u : ℝ → ℝ → ℂ, IsPeriodicField u ∧ (∃ B : ℝ, ∀ s t, ‖u s t‖ ≤ B * Real.exp (a * s)) ∧
      ∀ s t, timeDerivative u s t + Complex.I * circleDerivative u s t = f s t := by
  obtain ⟨v, hv, ⟨B, hB⟩, h⟩ := exists_bounded_solution (M := C) ha
    (operator_exp_mul hf (-a) 0 0 0).1 fun s t => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_mul_of_nonneg_left (hC s t) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  refine ⟨_, (operator_exp_mul hv a 0 0 0).1, ⟨B, fun s t => ?_⟩, fun s t => ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB s t) (Real.exp_pos _).le
  · have h1 := (operator_exp_mul hv a 0 s t).2
    rw [Complex.ofReal_zero, zero_mul, add_zero, zero_add, h, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul] at h1
    exact h1

/-- The modes of a solution satisfy ordinary equations. -/
theorem hasDerivAt_mode_of_eq {u f : ℝ → ℝ → ℂ} (hu : IsPeriodicField u)
    (h : ∀ s t, timeDerivative u s t + Complex.I * circleDerivative u s t = f s t) (n : ℤ) (s : ℝ) :
    HasDerivAt (mode u n) (((2 * π * n : ℝ) : ℂ) * mode u n s + mode f n s) s := by
  refine (hasDerivAt_mode hu n s).congr_deriv ?_
  have hi : ∀ g : ℝ → ℝ → ℂ, IsPeriodicField g →
      IntervalIntegrable (fun t => character (-n) t * g s t) volume 0 1 := fun g hg =>
    ((continuous_character _).mul (hg.continuous_right s)).intervalIntegrable _ _
  have h1 : mode f n s = mode (timeDerivative u) n s +
      Complex.I * mode (circleDerivative u) n s := by
    simp only [mode]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hi _ hu.timeDerivative) ((hi _ hu.circleDerivative).const_mul _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [← h]
    ring
  rw [h1, mode_circleDerivative hu]
  linear_combination (-((2 * π * n : ℝ) : ℂ) * mode u n s) * Complex.I_mul_I

/-- A holomorphic function on the cylinder growing slower than `exp (2π |s|)` is constant. -/
theorem eq_of_timeDerivative_add_eq_zero {w : ℝ → ℝ → ℂ} (hw : IsPeriodicField w)
    (h : ∀ s t, timeDerivative w s t + Complex.I * circleDerivative w s t = 0) {a C : ℝ}
    (ha : a < 2 * π) (hC : ∀ s t, ‖w s t‖ ≤ C * Real.exp (a * |s|)) (s t : ℝ) :
    w s t = mode w 0 0 := by
  have hd : ∀ n s, HasDerivAt (mode w n) (((2 * π * n : ℝ) : ℂ) * mode w n s) s := fun n s => by
    simpa [mode] using hasDerivAt_mode_of_eq hw h n s
  have hconst : ∀ (n : ℤ) (s : ℝ),
      (Real.exp (-(2 * π * n) * s) : ℂ) * mode w n s = mode w n 0 := fun n s => by
    have h1 : ∀ r : ℝ,
        HasDerivAt (fun r : ℝ => (Real.exp (-(2 * π * n) * r) : ℂ) * mode w n r) 0 r :=
      fun r => by
        have hx := ((hasDerivAt_id r).const_mul (-(2 * π * n))).exp.ofReal_comp.fun_mul (hd n r)
        refine hx.congr_deriv ?_
        simp only [id]
        push_cast
        ring
    simpa using is_const_of_deriv_eq_zero (fun r => (h1 r).differentiableAt)
      (fun r => (h1 r).deriv) s 0
  have h0 : ∀ n : ℤ, n ≠ 0 → mode w n 0 = 0 := fun n hn => by
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 0)
    have hlim : Tendsto (fun x : ℝ => C * Real.exp (-((2 * π - a) * x))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (sub_pos.2 ha))).const_mul C
    refine norm_eq_zero.1 (le_antisymm (ge_of_tendsto hlim (eventually_atTop.2
      ⟨0, fun x hx => ?_⟩)) (norm_nonneg _))
    rw [← hconst n (SignType.sign (n : ℝ) * x), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (norm_mode_le (hC _) n) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
    have hs : |(SignType.sign (n : ℝ) : ℝ) * x| = x := by
      rw [abs_mul, abs_of_nonneg hx]
      rcases lt_or_gt_of_ne (Int.cast_ne_zero.2 hn : (n : ℝ) ≠ 0) with h1 | h1 <;> simp [h1]
    have hs' : (n : ℝ) * (SignType.sign (n : ℝ) * x) = |(n : ℝ)| * x := by
      rw [← mul_assoc, self_mul_sign]
    rw [hs]
    nlinarith [mul_le_mul_of_nonneg_right hn1 hx, Real.two_pi_pos]
  have hs := hasSum_series_mode hw s t
  have h1 : ∀ n : ℤ, n ≠ 0 → mode w n s * character n t = 0 := fun n hn => by
    have h2 := hconst n s
    rw [h0 n hn, mul_eq_zero] at h2
    rw [h2.resolve_left (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'), zero_mul]
  rw [(hasSum_single 0 h1).unique hs |>.symm, ← hconst 0 s]
  simp [character]

/-- The equation on the cylinder `ℝ × ℝ/ℤ` with an exponentially small right-hand side has a
solution that tends to zero on the left and to the integral on the right. -/
theorem exists_solution_tendsto {C δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ → ℂ} (hf : IsPeriodicField f)
    (hC : ∀ s t, ‖f s t‖ ≤ C * Real.exp (-(δ * |s|))) :
    ∃ u : ℝ → ℝ → ℂ, IsPeriodicField u ∧
      (∀ s t, timeDerivative u s t + Complex.I * circleDerivative u s t = f s t) ∧
      ∃ a > 0, ∃ B : ℝ, (∀ s t, ‖u s t‖ ≤ B * Real.exp (a * s)) ∧
        ∀ s t, ‖u s t - ∫ r, mode f 0 r‖ ≤ B * Real.exp (-a * s) := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 0)
  set a := min δ 1 with ha
  have ha0 : 0 < a := lt_min hδ one_pos
  have ha1 : a < 2 * π := (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi])
  have hne : ∀ b : ℝ, |b| = a → ∀ n : ℤ, b ≠ 2 * π * n := fun b hb n h => by
    have h1 : a = 2 * π * |(n : ℝ)| := by
      rw [← hb, h, abs_mul, abs_of_pos Real.two_pi_pos]
    rcases eq_or_ne n 0 with rfl | hn
    · simp at h1
      linarith
    · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      nlinarith [Real.two_pi_pos]
  have hle : ∀ b : ℝ, |b| = a → ∀ s t, ‖f s t‖ ≤ C * Real.exp (b * s) := fun b hb s t => by
    refine (hC s t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0)
    have h1 := neg_abs_le (b * s)
    rw [abs_mul, hb] at h1
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left δ 1) (abs_nonneg s)]
  obtain ⟨u, hu, ⟨B, hB⟩, hu'⟩ := exists_solution_le (hne a (abs_of_pos ha0)) hf
    (hle a (abs_of_pos ha0))
  obtain ⟨v, hv, ⟨D, hD⟩, hv'⟩ := exists_solution_le
    (hne (-a) (by rw [abs_neg, abs_of_pos ha0])) hf (hle (-a) (by rw [abs_neg, abs_of_pos ha0]))
  have hB0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0 0)
  have hD0 : 0 ≤ D := by simpa using (norm_nonneg _).trans (hD 0 0)
  have hw : ∀ s t, u s t - v s t = mode (u - v) 0 0 := by
    refine eq_of_timeDerivative_add_eq_zero (w := u - v) (C := B + D) ⟨hu.smooth.sub hv.smooth,
      fun s t => by simp only [Pi.sub_apply, hu.periodic s t, hv.periodic s t]⟩ (fun s t => ?_) ha1
      fun s t => ?_
    · have e1 : timeDerivative (u - v) s t = timeDerivative u s t - timeDerivative v s t :=
        ((hu.hasDerivAt_fst s t).differentiableAt.hasDerivAt.sub
          (hv.hasDerivAt_fst s t).differentiableAt.hasDerivAt).deriv
      have e2 : circleDerivative (u - v) s t = circleDerivative u s t - circleDerivative v s t :=
        ((hu.hasDerivAt_snd s t).differentiableAt.hasDerivAt.sub
          (hv.hasDerivAt_snd s t).differentiableAt.hasDerivAt).deriv
      rw [e1, e2]
      linear_combination hu' s t - hv' s t
    · rw [add_mul]
      refine (norm_sub_le _ _).trans (add_le_add ((hB s t).trans ?_) ((hD s t).trans ?_))
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (le_abs_self s) ha0.le)) hB0
      · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD0
        nlinarith [neg_abs_le s]
  set c := mode (u - v) 0 0 with hc
  have hR : ∀ s t, ‖u s t - c‖ ≤ D * Real.exp (-a * s) := fun s t => by
    rw [← hw s t, sub_sub_cancel]
    exact hD s t
  have hexp : Tendsto (fun s : ℝ => Real.exp (-a * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha0))
  have hm : ∀ s, HasDerivAt (mode u 0) (mode f 0 s) s := fun s => by
    simpa using hasDerivAt_mode_of_eq hu hu' 0 s
  have hI : ∫ r, mode f 0 r = c := by
    have h1 : Tendsto (mode u 0) atBot (𝓝 0) := by
      refine squeeze_zero_norm (fun s => norm_mode_le (hB s) 0) ?_
      have h2 := (hexp.comp tendsto_neg_atBot_atTop).const_mul B
      simpa [Function.comp_def] using h2
    have h2 : Tendsto (mode u 0) atTop (𝓝 c) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun s => ?_) ((hexp.const_mul D).trans (by rw [mul_zero])))
      have h3 : mode u 0 s - c = mode (fun s t => u s t - c) 0 s := by
        have h4 : ∀ t, character (-0) t = 1 := fun t => by simp [character]
        simp only [mode, h4, one_mul]
        rw [intervalIntegral.integral_sub ((hu.continuous_right s).intervalIntegrable _ _)
          intervalIntegrable_const]
        simp
      rw [h3]
      exact norm_mode_le (hR s) 0
    have h3 : Integrable (mode f 0) :=
      ((FloerAnalysis.integrable_exp_neg_const_mul_abs hδ).const_mul C).mono'
        (contDiff_mode hf 0).continuous.aestronglyMeasurable
        (Eventually.of_forall fun s => by simpa using norm_mode_le (hC s) 0)
    rw [integral_of_hasDerivAt_of_tendsto hm h3 h1 h2, sub_zero]
  refine ⟨u, hu, hu', a, ha0, max B D, fun s t => (hB s t).trans ?_, fun s t => ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · rw [hI]
    exact (hR s t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- The equation on the plane modulo `2 i` with an exponentially small right-hand side has a
solution that tends to zero on the left and to half the integral on the right. -/
theorem exists_dbar_eq_cylinder {b : ℂ → ℂ} (hb : ContDiff ℝ ∞ b)
    (hp : ∀ z, b (z + 2 * Complex.I) = b z) {C δ : ℝ} (hδ : 0 < δ)
    (hC : ∀ z, ‖b z‖ ≤ C * Real.exp (-(δ * |z.re|))) :
    ∃ h : ℂ → ℂ, ContDiff ℝ ∞ h ∧ (∀ z, h (z + 2 * Complex.I) = h z) ∧
      (∀ z, HolomorphicCurve.dbar h z = b z) ∧
      Tendsto h (comap Complex.re atBot) (𝓝 0) ∧ Tendsto h (comap Complex.re atTop)
        (𝓝 (∫ z in {z : ℂ | z.im ∈ Ioc (-1 : ℝ) 1}, b z / 2)) := by
  let j : ℝ × ℝ → ℂ := fun q => ⟨2 * q.1, 2 * q.2⟩
  have hj : ContDiff ℝ ∞ j := by
    have h1 : j = fun q => ((2 * q.1 : ℝ) : ℂ) + ((2 * q.2 : ℝ) : ℂ) * Complex.I :=
      funext fun q => (Complex.mk_eq_add_mul_I _ _)
    rw [h1]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul contDiff_const)
  set f : ℝ → ℝ → ℂ := fun s t => 2 * b (j (s, t)) with hf
  have hf' : IsPeriodicField f := by
    refine ⟨contDiff_const.mul (hb.comp hj), fun s t => ?_⟩
    simp only [hf]
    rw [← hp (j (s, t))]
    congr 2
    apply Complex.ext <;> simp [j]
    ring
  obtain ⟨u, hu, hu', a, ha, B, hB, hB'⟩ := exists_solution_tendsto (C := 2 * C) (δ := 2 * δ)
    (by positivity) hf' fun s t => by
      simp only [hf, norm_mul, Complex.norm_ofNat]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hC _).trans_eq ?_) zero_le_two
      simp only [j, abs_mul, abs_two]
      ring_nf
  let k : ℂ →L[ℝ] ℝ × ℝ := ((1 / 2 : ℝ) • Complex.reCLM).prod ((1 / 2 : ℝ) • Complex.imCLM)
  have hk : ∀ z, k z = (z.re / 2, z.im / 2) := fun z => by
    simp [k]
    constructor <;> ring
  refine ⟨fun z => u (k z).1 (k z).2, hu.smooth.comp k.contDiff, fun z => ?_, fun z => ?_, ?_, ?_⟩
  · have h1 : k (z + 2 * Complex.I) = ((k z).1, (k z).2 + 1) := by
      simp only [hk]
      simp
      ring
    simp only [h1]
    exact hu.periodic _ _
  · have h1 := (hu.smooth.differentiable (by simp) (k z)).hasFDerivAt.comp z k.hasFDerivAt
    have h2 : HasFDerivAt (fun z => u (k z).1 (k z).2) _ z := h1
    have h3 := hu' (k z).1 (k z).2
    rw [timeDerivative, circleDerivative, (hu.hasDerivAt_fst _ _).deriv,
      (hu.hasDerivAt_snd _ _).deriv] at h3
    have h4 : k 1 = (1 / 2 : ℝ) • (1, 0) := by simp [k]
    have h5 : k Complex.I = (1 / 2 : ℝ) • (0, 1) := by simp [k]
    have h6 : j (k z) = z := by
      apply Complex.ext <;> simp [j, hk] <;> ring
    rw [HolomorphicCurve.dbar, h2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, h4, h5, map_smul, Prod.mk.eta] at h3 ⊢
    simp only [hf, Prod.mk.eta, h6] at h3
    simp only [Complex.real_smul, smul_eq_mul]
    push_cast
    linear_combination (1 / 2 : ℂ) * h3
  · refine squeeze_zero_norm (fun z => hB _ _) ?_
    have h1 : Tendsto (fun x : ℝ => B * Real.exp (a * (x / 2))) atBot (𝓝 (B * 0)) :=
      (Real.tendsto_exp_atBot.comp
        ((tendsto_id.atBot_div_const two_pos).const_mul_atBot ha)).const_mul B
    rw [mul_zero] at h1
    simpa only [hk, Function.comp_def] using h1.comp tendsto_comap
  · have h2 : ∫ z in {z : ℂ | z.im ∈ Ioc (-1 : ℝ) 1}, b z / 2 = ∫ r, mode f 0 r := by
      have h3 : MeasurePreserving Complex.measurableEquivRealProd.symm :=
        Complex.volume_preserving_equiv_real_prod.symm _
      have h4 : IntegrableOn (fun q : ℝ × ℝ => b ⟨q.1, q.2⟩ / 2) (univ ×ˢ Ioc (-1 : ℝ) 1)
          (volume.prod volume) := by
        have h5 := ((FloerAnalysis.integrable_exp_neg_const_mul_abs hδ).const_mul C).restrict
          (s := univ) |>.mul_prod (integrable_const (μ := volume.restrict (Ioc (-1 : ℝ) 1)) (1 : ℝ))
        rw [Measure.prod_restrict] at h5
        refine h5.mono' ((hb.continuous.comp Complex.equivRealProdCLM.symm.continuous).div_const
          2).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
        rw [norm_div, Complex.norm_ofNat, mul_one, neg_mul]
        exact (half_le_self (norm_nonneg _)).trans (hC _)
      have h5 : ∀ x : ℝ, ∫ y in Ioc (-1 : ℝ) 1, b ⟨x, y⟩ / 2 = mode f 0 (x / 2) / 2 := fun x => by
        have h6 : Function.Periodic (fun y : ℝ => b ⟨x, y⟩) 2 := fun y =>
          (congrArg b (Complex.ext (by simp) (by simp))).trans (hp ⟨x, y⟩)
        have h7 := h6.intervalIntegral_add_eq (-1) 0
        have h8 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
          (fun y : ℝ => b ⟨x, y⟩) 2
        have h9 : mode f 0 (x / 2) = 2 * ∫ t in (0 : ℝ)..1, b ⟨x, 2 * t⟩ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => ?_
          simp [hf, j, character, mul_div_cancel₀]
        norm_num at h7 h8
        rw [← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_div, h7, h9,
          ← h8]
      have h6 : Complex.measurableEquivRealProd.symm ⁻¹' {z : ℂ | z.im ∈ Ioc (-1 : ℝ) 1} =
          univ ×ˢ Ioc (-1 : ℝ) 1 := by
        ext q
        simp [Complex.measurableEquivRealProd_symm_apply]
      rw [← h3.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _), h6]
      refine (setIntegral_prod (s := univ) (t := Ioc (-1 : ℝ) 1)
        (fun q : ℝ × ℝ => b ⟨q.1, q.2⟩ / 2) h4).trans ?_
      simp only [Measure.restrict_univ, h5]
      rw [integral_div, Measure.integral_comp_div]
      simp
    rw [h2]
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun z => hB' _ _) ?_)
    have h1 : Tendsto (fun x : ℝ => B * Real.exp (-a * (x / 2))) atTop (𝓝 (B * 0)) :=
      (Real.tendsto_exp_atBot.comp ((tendsto_id.atTop_div_const two_pos).const_mul_atTop_of_neg
        (neg_neg_of_pos ha))).const_mul B
    rw [mul_zero] at h1
    simpa only [hk, Function.comp_def] using h1.comp tendsto_comap

end FurtherProofs.PropertyP

end
