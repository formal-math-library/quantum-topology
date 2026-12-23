/-
Averages over circles of the real parts of almost holomorphic maps of the disc.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.MeanValue

/-!
# Circle averages of almost holomorphic maps

Let a map of the unit disc have complex linear derivative for structures that differ from the
standard one by at most `ε`.  As the imaginary part returns to its value round a circle, the
average of the real part changes between circles by at most `ε` times the integral of the
derivative; over an arc the imaginary parts at its two ends are added.  So if two maps, the second
holomorphic, have bounded real parts with the same limits at all but finitely many points of the
unit circle, their averages are as close as that.

## Main results

* `FloerTheory.BorderedNice.abs_integral_arc_sub_le`: two arcs.
* `FloerTheory.BorderedNice.abs_integral_re_sub_le`: two circles.
* `FloerTheory.BorderedNice.abs_integral_re_sub_two_pi_mul_le`: two maps with the same boundary
  values.
-/

open Complex Metric Filter Set MeasureTheory
open scoped Topology Real Interval ContDiff

noncomputable section

namespace FloerTheory.BorderedNice

variable {F : ℂ → ℂ} {T : ℂ → ℂ →L[ℝ] ℂ} {ε : ℝ}

/-- A circle of radius below one lies in the unit disc. -/
theorem circleMap_mem_ball_one {ρ : ℝ} (h : |ρ| < 1) (t : ℝ) :
    circleMap 0 ρ t ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  simpa using h

/-- The derivative along an arc and along the radius. -/
theorem abs_integral_re_fderiv_le (hF : ContDiffOn ℝ 1 F (ball 0 1))
    (hT : ∀ z ∈ ball (0 : ℂ) 1, ∀ a : ℂ, ‖T z a - I * a‖ ≤ ε * ‖a‖)
    (heq : ∀ z ∈ ball (0 : ℂ) 1, ∀ a : ℂ, fderiv ℝ F z (T z a) = I * fderiv ℝ F z a)
    {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {a b : ℝ} (hab : a ≤ b) :
    |(∫ t in a..b, (fderiv ℝ F (circleMap 0 ρ t) (circleMap 0 1 t)).re) -
        ρ⁻¹ * ((F (circleMap 0 ρ b)).im - (F (circleMap 0 ρ a)).im)| ≤
      ε * ∫ t in a..b, ‖fderiv ℝ F (circleMap 0 ρ t)‖ := by
  have hρ : |ρ| < 1 := by rwa [abs_of_pos h0]
  have hmem : ∀ t, circleMap 0 ρ t ∈ ball (0 : ℂ) 1 := circleMap_mem_ball_one hρ
  have hc : Continuous fun t => fderiv ℝ F (circleMap 0 ρ t) :=
    (hF.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp_continuous (continuous_circleMap 0 ρ)
      hmem
  set g : ℝ → ℝ := fun t => (fderiv ℝ F (circleMap 0 ρ t) (circleMap 0 ρ t * I)).im
  set f : ℝ → ℝ := fun t => (fderiv ℝ F (circleMap 0 ρ t) (circleMap 0 1 t)).re
  have hfc : Continuous f := continuous_re.comp (hc.clm_apply (continuous_circleMap 0 1))
  have hgc : Continuous g :=
    continuous_im.comp (hc.clm_apply ((continuous_circleMap 0 ρ).mul continuous_const))
  have hder : ∀ t, HasDerivAt (fun t => (F (circleMap 0 ρ t)).im) (g t) t := fun t =>
    (imCLM.hasFDerivAt.comp_hasDerivAt t
      (((hF.differentiableOn (by simp)).differentiableAt
        (isOpen_ball.mem_nhds (hmem t))).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_circleMap 0 ρ t)) :)
  have hends : ∫ t in a..b, g t = (F (circleMap 0 ρ b)).im - (F (circleMap 0 ρ a)).im :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      (hgc.intervalIntegrable _ _)
  have hbound : ∀ t, |ρ * f t - g t| ≤ ε * ρ * ‖fderiv ℝ F (circleMap 0 ρ t)‖ := by
    intro t
    set z := circleMap 0 ρ t with hz
    have he := hT z (hmem t) (z * I)
    set e := T z (z * I) - I * (z * I) with he'
    have hIz : I * (z * I) = -z := by rw [mul_left_comm, I_mul_I, mul_neg_one]
    have hTa : T z (z * I) = e + -z := by
      rw [he', hIz]
      abel
    have h := heq z (hmem t) (z * I)
    rw [hTa, map_add, map_neg] at h
    have hre := congrArg Complex.re h
    simp only [add_re, neg_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub] at hre
    have hzu : z = ρ • circleMap 0 1 t := by simp [hz, circleMap, Complex.real_smul]
    have hfe : ρ * f t = (fderiv ℝ F z z).re := by
      conv_rhs => rw [show fderiv ℝ F z z = fderiv ℝ F z (ρ • circleMap 0 1 t) from
        congrArg _ hzu, map_smul, real_smul, re_ofReal_mul]
    rw [hfe, show (fderiv ℝ F z z).re - g t = (fderiv ℝ F z e).re by
      show _ - (fderiv ℝ F z (z * I)).im = _; linarith]
    refine (abs_re_le_norm _).trans (((fderiv ℝ F z).le_opNorm e).trans ?_)
    rw [mul_comm (ε * ρ)]
    refine mul_le_mul_of_nonneg_left (he.trans_eq ?_) (norm_nonneg _)
    rw [norm_mul, norm_I, mul_one, hz]
    simp [abs_of_pos h0]
  have h2 : ∫ t in a..b, (ρ * f t - g t) = ρ * ((∫ t in a..b, f t) -
      ρ⁻¹ * ((F (circleMap 0 ρ b)).im - (F (circleMap 0 ρ a)).im)) := by
    rw [intervalIntegral.integral_sub ((hfc.intervalIntegrable _ _).const_mul ρ)
      (hgc.intervalIntegrable _ _), intervalIntegral.integral_const_mul, hends, mul_sub,
      mul_inv_cancel_left₀ h0.ne']
  refine le_of_mul_le_mul_left ?_ h0
  rw [← abs_of_pos h0, ← abs_mul, abs_of_pos h0, ← h2]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  rw [← mul_assoc, mul_comm ρ ε, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab
    (((continuous_const.mul hfc).sub hgc).abs.intervalIntegrable _ _)
    ((hc.norm.intervalIntegrable _ _).const_mul _) fun t _ => hbound t

/-- **The averages over two arcs** with the imaginary parts along the two radii between their
ends differ by at most `ε` times the integral of the derivative, divided by the smaller radius. -/
theorem abs_integral_arc_sub_le (hε : 0 ≤ ε) (hF : ContDiffOn ℝ 1 F (ball 0 1))
    (hT : ∀ z ∈ ball (0 : ℂ) 1, ∀ a : ℂ, ‖T z a - I * a‖ ≤ ε * ‖a‖)
    (heq : ∀ z ∈ ball (0 : ℂ) 1, ∀ a : ℂ, fderiv ℝ F z (T z a) = I * fderiv ℝ F z a)
    (hint : IntegrableOn (fun z => ‖fderiv ℝ F z‖) (ball 0 1))
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : R < 1) {a b : ℝ} (ha : -π ≤ a) (hab : a ≤ b)
    (hb : b ≤ π) :
    |(∫ t in a..b, ((F (circleMap 0 R t)).re - (F (circleMap 0 r t)).re)) -
        ∫ ρ in r..R, ρ⁻¹ * ((F (circleMap 0 ρ b)).im - (F (circleMap 0 ρ a)).im)| ≤
      ε / r * ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ F z‖ := by
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  set B := Icc r R ×ˢ Icc (-π) π with hB
  set g : ℝ → ℝ → ℝ := fun ρ t => (fderiv ℝ F (circleMap 0 ρ t) (circleMap 0 1 t)).re
  set N : ℝ → ℝ → ℝ := fun ρ t => ‖fderiv ℝ F (circleMap 0 ρ t)‖
  have hmem : ∀ {ρ}, ρ ∈ Icc r R → ∀ t, circleMap 0 ρ t ∈ ball (0 : ℂ) 1 := fun hρ t =>
    circleMap_mem_ball_one (by rw [abs_of_pos (hr.trans_le hρ.1)]; exact hρ.2.trans_lt hR) t
  have hDc : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ F (circleMap 0 q.1 q.2)) B :=
    (hF.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp
      (by unfold circleMap; fun_prop) fun q hq => hmem hq.1 q.2
  have hgc : ContinuousOn (Function.uncurry g) B :=
    continuous_re.comp_continuousOn (hDc.clm_apply (by unfold circleMap; fun_prop))
  have hNc : ContinuousOn (Function.uncurry N) B := hDc.norm
  have hBc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hsub : Ioc r R ×ˢ Ioc (-π) π ⊆ B := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hprod : (volume.restrict (Ioc r R)).prod (volume.restrict (Ioc (-π) π)) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioc r R ×ˢ Ioc (-π) π) := by
    rw [Measure.prod_restrict]
    rfl
  -- along the radii
  have hray : ∀ t, (F (circleMap 0 R t)).re - (F (circleMap 0 r t)).re = ∫ ρ in r..R, g ρ t := by
    intro t
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun ρ => (F (circleMap 0 ρ t)).re) (fun ρ hρ => ?_) ?_).symm
    · rw [uIcc_of_le hrR] at hρ
      have h1 : HasDerivAt (fun ρ : ℝ => circleMap 0 ρ t) (circleMap 0 1 t) ρ := by
        simpa [circleMap] using (hasDerivAt_id ρ).ofReal_comp.mul_const (exp (t * I))
      exact (reCLM.hasFDerivAt.comp_hasDerivAt ρ
        (((hF.differentiableOn (by simp)).differentiableAt
          (isOpen_ball.mem_nhds (hmem hρ t))).hasFDerivAt.comp_hasDerivAt ρ h1) :)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hrR]
      refine continuous_re.comp_continuousOn (((hF.continuousOn_fderiv_of_isOpen isOpen_ball
        le_rfl).comp (by unfold circleMap; fun_prop) fun ρ hρ => hmem hρ t).clm_apply
          continuousOn_const)
  have hgi : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc r R)).prod (volume.restrict (Ioc (-π) π))) := by
    rw [hprod]
    exact (hgc.integrableOn_compact hBc).mono_set hsub
  have hab' : Ioc a b ⊆ Ioc (-π) π := Ioc_subset_Ioc ha hb
  have hgi' : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc r R)).prod (volume.restrict (Ioc a b))) :=
    hgi.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hab' le_rfl))
  have hswap : (∫ t in a..b, ((F (circleMap 0 R t)).re - (F (circleMap 0 r t)).re)) =
      ∫ ρ in Ioc r R, ∫ t in Ioc a b, g ρ t := by
    simp only [hray, intervalIntegral.integral_of_le hrR, intervalIntegral.integral_of_le hab]
    exact (integral_integral_swap (f := g) hgi').symm
  -- against the integral over the disc
  have hNi : Integrable (Function.uncurry N)
      ((volume.restrict (Ioc r R)).prod (volume.restrict (Ioc (-π) π))) := by
    rw [hprod]
    exact (hNc.integrableOn_compact hBc).mono_set hsub
  have hdisc : r * (∫ ρ in Ioc r R, ∫ t in Ioc (-π) π, N ρ t) ≤
      ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ F z‖ := by
    set A : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ ≤ R}
    have hA : A ⊆ ball 0 1 := fun z hz => mem_ball_zero_iff.2 (hz.2.trans_lt hR)
    have hAm : MeasurableSet A :=
      (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_le measurable_norm measurable_const)
    have e : ∫ z in A, ‖fderiv ℝ F z‖ = ∫ p, p.1 * N p.1 p.2
        ∂((volume.restrict (Ioc r R)).prod (volume.restrict (Ioc (-π) π))) := by
      rw [← restrict_Ioo_eq_restrict_Ioc (a := -π), Measure.prod_restrict,
        ← Measure.volume_eq_prod, ← integral_indicator hAm,
        ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
      rw [setIntegral_congr_fun (g := (Ioc r R ×ˢ univ).indicator fun p => p.1 * N p.1 p.2)
        (measurableSet_Ioi.prod measurableSet_Ioo) ?_,
        setIntegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ), prod_inter_prod,
        inter_univ, inter_eq_right.2 (show Ioc r R ⊆ Ioi 0 from fun ρ hρ => hr.trans hρ.1)]
      intro p hp
      have hp' : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
        simp [circleMap, Complex.exp_mul_I]
      have hiff : circleMap 0 p.1 p.2 ∈ A ↔ p ∈ Ioc r R ×ˢ univ := by
        simp [A, abs_of_pos (mem_Ioi.1 hp.1), and_comm]
      simp only [hp', indicator, hiff, smul_eq_mul, mul_ite, mul_zero]
      rfl
    calc r * (∫ ρ in Ioc r R, ∫ t in Ioc (-π) π, N ρ t)
        = ∫ p, r * N p.1 p.2
            ∂((volume.restrict (Ioc r R)).prod (volume.restrict (Ioc (-π) π))) := by
          rw [integral_const_mul, integral_integral hNi]
      _ ≤ ∫ z in A, ‖fderiv ℝ F z‖ := by
          rw [e]
          have hi : Integrable (fun p : ℝ × ℝ => p.1 * N p.1 p.2)
              ((volume.restrict (Ioc r R)).prod (volume.restrict (Ioc (-π) π))) := by
            rw [hprod]
            exact ((continuousOn_fst.mul hNc).integrableOn_compact hBc).mono_set hsub
          refine integral_mono_ae (hNi.const_mul r) hi ?_
          rw [hprod]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
          exact mul_le_mul_of_nonneg_right hp.1.1.le (norm_nonneg _)
      _ ≤ ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ F z‖ :=
          setIntegral_mono_set hint (Eventually.of_forall fun z => norm_nonneg _)
            (Eventually.of_forall hA)
  set K : ℝ → ℝ := fun ρ => ρ⁻¹ * ((F (circleMap 0 ρ b)).im - (F (circleMap 0 ρ a)).im)
  have hKi : IntegrableOn K (Ioc r R) := by
    refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Ioc_subset_Icc_self
    have hc : ∀ t, ContinuousOn (fun ρ => (F (circleMap 0 ρ t)).im) (Icc r R) := fun t =>
      continuous_im.comp_continuousOn
        (hF.continuousOn.comp (by unfold circleMap; fun_prop) fun ρ hρ => hmem hρ t)
    exact (continuousOn_id.inv₀ fun ρ hρ => (hr.trans_le hρ.1).ne').mul ((hc b).sub (hc a))
  have hsplit := integral_sub hgi'.integral_prod_left hKi
  simp only [Function.uncurry_apply_pair] at hsplit
  rw [hswap, intervalIntegral.integral_of_le hrR, ← hsplit]
  calc |∫ ρ in Ioc r R, ((∫ t in Ioc a b, g ρ t) - K ρ)|
      ≤ ∫ ρ in Ioc r R, ε * ∫ t in Ioc (-π) π, N ρ t := by
        refine abs_integral_le_integral_abs.trans (setIntegral_mono_on ?_ ?_ measurableSet_Ioc
          fun ρ hρ => ?_)
        · exact (hgi'.integral_prod_left.sub hKi).abs
        · exact hNi.integral_prod_left.const_mul ε
        · have h1 := abs_integral_re_fderiv_le hF hT heq (hr.trans hρ.1) (hρ.2.trans_lt hR) hab
          simp only [intervalIntegral.integral_of_le hab] at h1
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ hε)
          have hρ' : ρ ∈ Icc r R := Ioc_subset_Icc_self hρ
          refine setIntegral_mono_set ?_ (Eventually.of_forall fun t => norm_nonneg _)
            (Eventually.of_forall hab')
          exact (((hF.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp_continuous
            (continuous_circleMap 0 ρ) (hmem hρ')).norm.integrableOn_Ioc)
    _ ≤ ε / r * ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ F z‖ := by
        rw [integral_const_mul, div_mul_eq_mul_div, le_div_iff₀ hr, mul_assoc, mul_comm _ r]
        exact mul_le_mul_of_nonneg_left hdisc hε

/-- **The averages over two circles** differ by at most `ε` times the integral of the derivative
between them, divided by the smaller radius. -/
theorem abs_integral_re_sub_le (hε : 0 ≤ ε) (hF : ContDiffOn ℝ 1 F (ball 0 1))
    (hT : ∀ z ∈ ball (0 : ℂ) 1, ∀ a : ℂ, ‖T z a - I * a‖ ≤ ε * ‖a‖)
    (heq : ∀ z ∈ ball (0 : ℂ) 1, ∀ a : ℂ, fderiv ℝ F z (T z a) = I * fderiv ℝ F z a)
    (hint : IntegrableOn (fun z => ‖fderiv ℝ F z‖) (ball 0 1))
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : R < 1) :
    |(∫ t in -π..π, (F (circleMap 0 R t)).re) - ∫ t in -π..π, (F (circleMap 0 r t)).re| ≤
      ε / r * ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ F z‖ := by
  have hper : ∀ ρ, circleMap (0 : ℂ) ρ π = circleMap 0 ρ (-π) := fun ρ => by
    rw [← periodic_circleMap 0 ρ (-π)]; ring_nf
  have hcR : ∀ ρ ∈ Icc r R, IntervalIntegrable (fun t => (F (circleMap 0 ρ t)).re) volume (-π) π :=
    fun ρ hρ => (continuous_re.comp (hF.continuousOn.comp_continuous (continuous_circleMap 0 ρ)
      (circleMap_mem_ball_one (by
        rw [abs_of_pos (hr.trans_le hρ.1)]; exact hρ.2.trans_lt hR)))).intervalIntegrable _ _
  have h := abs_integral_arc_sub_le hε hF hT heq hint hr hrR hR (a := -π) le_rfl
    (by linarith [Real.pi_pos]) le_rfl
  simp only [hper, sub_self, mul_zero, intervalIntegral.integral_zero, sub_zero] at h
  rwa [intervalIntegral.integral_sub (hcR R (right_mem_Icc.2 hrR))
    (hcR r (left_mem_Icc.2 hrR))] at h

/-- The real part of a holomorphic map has as average over a circle its value at the centre. -/
theorem integral_re_circleMap (hF : DifferentiableOn ℂ F (ball 0 1)) {r : ℝ} (h : |r| < 1) :
    ∫ t in -π..π, (F (circleMap 0 r t)).re = 2 * π * (F 0).re := by
  have hav : Real.circleAverage F 0 r = F 0 := DiffContOnCl.circleAverage
    (hF.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball h))).diffContOnCl
  have hc : Continuous fun t => F (circleMap 0 r t) :=
    hF.continuousOn.comp_continuous (continuous_circleMap 0 r) (circleMap_mem_ball_one h)
  have hper : Function.Periodic (fun t => (F (circleMap 0 r t)).re) (2 * π) :=
    (periodic_circleMap 0 r).comp fun z => (F z).re
  have hre : ∫ t in (0 : ℝ)..2 * π, (F (circleMap 0 r t)).re =
      (∫ t in (0 : ℝ)..2 * π, F (circleMap 0 r t)).re :=
    reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)
  have hshift : ∫ t in -π..π, (F (circleMap 0 r t)).re =
      ∫ t in (0 : ℝ)..2 * π, (F (circleMap 0 r t)).re := by
    have := hper.intervalIntegral_add_eq (-π) 0
    rwa [zero_add, show -π + 2 * π = π by ring] at this
  rw [hshift, hre, ← hav, Real.circleAverage_def, Complex.real_smul, re_ofReal_mul]
  field_simp

/-- A bounded continuous function on the open disc with limit zero at all but finitely many points
of the circle has integrals over circles tending to zero. -/
theorem tendsto_integral_circleMap_zero {g : ℂ → ℝ} (hg : ContinuousOn g (ball 0 1)) {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, |g z| ≤ M) {S : Finset ℂ}
    (hlim : ∀ c : ℂ, ‖c‖ = 1 → c ∉ S → Tendsto g (𝓝[ball 0 1] c) (𝓝 0)) :
    Tendsto (fun R : ℝ => ∫ t in -π..π, g (circleMap 0 R t)) (𝓝[<] 1) (𝓝 0) := by
  have hlt : ∀ᶠ R : ℝ in 𝓝[<] 1, |R| < 1 := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num))] with R h1 h0
    rw [abs_of_pos h0]
    exact h1
  rw [show (0 : ℝ) = ∫ _ in -π..π, (0 : ℝ) by simp]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hlt] with R hR
    exact (hg.comp_continuous (continuous_circleMap 0 R)
      (circleMap_mem_ball_one hR)).aestronglyMeasurable
  · filter_upwards [hlt] with R hR
    exact Eventually.of_forall fun t _ => hM _ (circleMap_mem_ball_one hR t)
  · filter_upwards [(S.countable_toSet.preimage_circleMap 0 one_ne_zero).ae_notMem volume]
      with t ht _
    refine (hlim (circleMap 0 1 t) (by simp) ht).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((show Continuous fun R : ℝ => circleMap 0 R t by unfold circleMap; fun_prop).tendsto
        1).mono_left nhdsWithin_le_nhds
    · filter_upwards [hlt] with R hR
      exact circleMap_mem_ball_one hR t

/-- **Two maps with the same boundary values**, the second holomorphic: over a circle the real
part of the first has as average the value of the second at the centre, up to `ε` times the
integral of the derivative divided by the radius. -/
theorem abs_integral_re_sub_two_pi_mul_le (hε : 0 ≤ ε) (hF : ContDiffOn ℝ 1 F (ball 0 1))
    (hT : ∀ z ∈ ball (0 : ℂ) 1, ∀ a : ℂ, ‖T z a - I * a‖ ≤ ε * ‖a‖)
    (heq : ∀ z ∈ ball (0 : ℂ) 1, ∀ a : ℂ, fderiv ℝ F z (T z a) = I * fderiv ℝ F z a)
    (hint : IntegrableOn (fun z => ‖fderiv ℝ F z‖) (ball 0 1))
    {F₀ : ℂ → ℂ} (hF₀ : DifferentiableOn ℂ F₀ (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, (F z).re ∈ Icc (0 : ℝ) 1)
    (hb₀ : ∀ z ∈ ball (0 : ℂ) 1, (F₀ z).re ∈ Icc (0 : ℝ) 1) {S : Finset ℂ}
    (hlim : ∀ c : ℂ, ‖c‖ = 1 → c ∉ S →
      Tendsto (fun z => (F z).re - (F₀ z).re) (𝓝[ball 0 1] c) (𝓝 0))
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    |(∫ t in -π..π, (F (circleMap 0 r t)).re) - 2 * π * (F₀ 0).re| ≤
      ε / r * ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ F z‖ := by
  have hd := tendsto_integral_circleMap_zero
    ((continuous_re.comp_continuousOn hF.continuousOn).sub
      (continuous_re.comp_continuousOn hF₀.continuousOn)) (M := 1)
    (fun z hz => abs_le.2 ⟨by dsimp; linarith [(hb z hz).1, (hb₀ z hz).2],
      by dsimp; linarith [(hb z hz).2, (hb₀ z hz).1]⟩) (S := S) hlim
  refine ge_of_tendsto (f := fun R : ℝ => ε / r * (∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ F z‖) +
      |∫ t in -π..π, ((F (circleMap 0 R t)).re - (F₀ (circleMap 0 R t)).re)|) (x := 𝓝[<] 1) ?_ ?_
  · simpa using hd.abs.const_add (ε / r * ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ F z‖)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_gt_nhds hr1)] with R h1 h0
  have hR : |R| < 1 := by rwa [abs_of_pos (hr.trans h0)]
  have hsub := abs_integral_re_sub_le hε hF hT heq hint hr h0.le h1
  have hi : ∀ G : ℂ → ℂ, ContinuousOn G (ball 0 1) →
      IntervalIntegrable (fun t => (G (circleMap 0 R t)).re) volume (-π) π := fun G hG =>
    (continuous_re.comp (hG.comp_continuous (continuous_circleMap 0 R)
      (circleMap_mem_ball_one hR))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hi F hF.continuousOn) (hi F₀ hF₀.continuousOn),
    integral_re_circleMap hF₀ hR]
  set a := ∫ t in -π..π, (F (circleMap 0 R t)).re
  set b := ∫ t in -π..π, (F (circleMap 0 r t)).re
  refine (abs_sub_le b a (2 * π * (F₀ 0).re)).trans ?_
  rw [abs_sub_comm b a]
  linarith

end FloerTheory.BorderedNice
