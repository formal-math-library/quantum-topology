/-
Bumps of the logarithm of the distance to a point.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PointEnergy
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram
import Canon.Lemmas.FurtherProofs.RationalSurgery.Analysis.SmoothTransitionSlope
import Canon.Lemmas.FurtherProofs.RationalSurgery.MeasureTheory.FubiniStudyArea
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bumps of the logarithm

A smooth function of `log ‖ζ - m‖` that falls from one at radius `a` to zero before radius `b`
has Dirichlet integral of the order of `1 / log (b / a)`.  Two of them give a bump on an annulus,
and a chart carries a bump to a surface.

## Main results

* `FloerAnalysis.exists_disc_logBump`: the cut-off of a disc.
* `FloerAnalysis.exists_annulus_logBump`: the bump of an annulus.
* `FloerAnalysis.exists_bump_of_chart`: a bump read in a chart of a surface.
-/

open MeasureTheory Set Metric Filter
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis

/-- The integral of `1 / ‖ζ‖²` over the annulus between the radii `a` and `b`. -/
theorem lintegral_annulus_inv_sq {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) (hC : 0 ≤ C) :
    ∫⁻ z : ℂ in {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}, ENNReal.ofReal (C / ‖z‖ ^ 2) ≤
      ENNReal.ofReal (2 * π * (C * Real.log (b / a))) := by
  set g : ℝ → ℝ := (Icc a b).indicator fun r => C / r ^ 2 with hgdef
  have hg : Measurable g := (measurable_const.div (measurable_id.pow_const 2)).indicator
    measurableSet_Icc
  have hms : MeasurableSet {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} :=
    measurable_norm measurableSet_Icc
  rw [← lintegral_indicator hms]
  have heq : ({z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}.indicator fun z => ENNReal.ofReal (C / ‖z‖ ^ 2)) =
      fun z => ENNReal.ofReal (g ‖z‖) := by
    funext z
    by_cases h : a ≤ ‖z‖ ∧ ‖z‖ ≤ b
    · rw [indicator_of_mem (s := {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}) h, hgdef, indicator_of_mem]
      exact h
    · rw [indicator_of_notMem (s := {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}) h, hgdef,
        indicator_of_notMem (s := Icc a b) h, ENNReal.ofReal_zero]
  rw [heq, Complex.lintegral_ofReal_comp_norm hg,
    ENNReal.ofReal_mul (p := 2 * π) (by positivity)]
  refine mul_le_mul' le_rfl ?_
  have hind : (fun r => ENNReal.ofReal (r * g r)) =
      (Icc a b).indicator fun r => ENNReal.ofReal (C * r⁻¹) := by
    funext r
    by_cases h : r ∈ Icc a b
    · rw [hgdef, indicator_of_mem h, indicator_of_mem h]
      have : r ≠ 0 := (ha.trans_le h.1).ne'
      congr 1
      field_simp
    · rw [hgdef, indicator_of_notMem h, indicator_of_notMem h, mul_zero, ENNReal.ofReal_zero]
  rw [hind]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_indicator measurableSet_Icc]
  have hint : IntegrableOn (fun r : ℝ => C * r⁻¹) (Icc a b) :=
    (continuousOn_const.mul (continuousOn_id.inv₀ fun r hr =>
      (ha.trans_le hr.1).ne')).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Icc).2
    (Eventually.of_forall fun r hr => mul_nonneg hC (inv_nonneg.2 (ha.le.trans hr.1))))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le hab)]

/-- **The cut-off of a disc.**  A smooth function with values in `[0, 1]` is one for
`‖ζ - m‖ ≤ a`, zero for `√(a b) ≤ ‖ζ - m‖` and has Dirichlet integral at most `C / log (b / a)`. -/
theorem exists_disc_logBump : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℂ) (a b : ℝ), 0 < a → a < b →
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ (∀ ζ, g ζ ∈ Icc (0 : ℝ) 1) ∧
      (∀ ζ, ‖ζ - m‖ ≤ a → g ζ = 1) ∧ (∀ ζ, √(a * b) ≤ ‖ζ - m‖ → g ζ = 0) ∧
      ∫⁻ ζ, ENNReal.ofReal (sqGrad g ζ) ≤ ENNReal.ofReal (C / Real.log (b / a)) := by
  set B : ℝ := 2 with hB2
  have hB : ∀ x, |deriv Real.smoothTransition x| ≤ B := fun x => by
    rw [abs_of_nonneg (Real.smoothTransition.monotone.deriv_nonneg (x := x))]
    exact Real.deriv_smoothTransition_le_two x
  refine ⟨2 * π * (4 * B ^ 2), by positivity, fun m a b ha hab => ?_⟩
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  set c := √(a * b) with hc
  set L := Real.log (c / a) with hL
  have hac : a < c := by rw [hc, Real.lt_sqrt ha.le]; nlinarith
  have hL0 : 0 < L := Real.log_pos ((one_lt_div ha).2 hac)
  have h2L : Real.log (b / a) = 2 * L := by
    rw [hL, Real.log_div (ne_of_gt (ha.trans hac)) ha.ne', hc, Real.log_sqrt
      (mul_nonneg ha.le (ha.trans hab).le),
      Real.log_mul ha.ne' (ha.trans hab).ne', Real.log_div (ha.trans hab).ne' ha.ne']
    ring
  set g₀ : ℂ → ℝ := fun w => 1 - Real.smoothTransition (Real.log (‖w‖ / a) / L) with hg₀
  set K : Set ℂ := {w | a ≤ ‖w‖ ∧ ‖w‖ ≤ c} with hK
  have hone : ∀ w : ℂ, ‖w‖ ≤ a → g₀ w = 1 := fun w hw => by
    have : Real.log (‖w‖ / a) / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (by positivity) ((div_le_one ha).2 hw)) hL0.le
    simp [hg₀, Real.smoothTransition.zero_of_nonpos this]
  have hzero : ∀ w : ℂ, c ≤ ‖w‖ → g₀ w = 0 := fun w hw => by
    have : 1 ≤ Real.log (‖w‖ / a) / L := (one_le_div hL0).2
      (Real.log_le_log (div_pos (ha.trans hac) ha) (div_le_div_of_nonneg_right hw ha.le))
    simp [hg₀, Real.smoothTransition.one_of_one_le this]
  have hinner : ∀ w : ℂ, w ≠ 0 → ContDiffAt ℝ ∞ (fun y : ℂ => Real.log (‖y‖ / a) / L) w :=
    fun w hw => (((contDiffAt_norm ℝ hw).div_const a).log (div_ne_zero (norm_ne_zero_iff.2 hw)
      ha.ne')).div_const L
  have hsmooth : ContDiff ℝ ∞ g₀ := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w = 0
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const
        (show ‖w‖ < a by simpa [hw] using ha)] with y hy using hone y hy.le
    · exact contDiffAt_const.sub (hsm.contDiffAt.comp w (hinner w hw))
  have hflat : ∀ w ∉ K, fderiv ℝ g₀ w = 0 := by
    intro w hw
    simp only [hK, mem_ofPred_eq, not_and_or, not_le] at hw
    rcases hw with hw | hw
    · rw [(show g₀ =ᶠ[𝓝 w] fun _ => (1 : ℝ) by
        filter_upwards [continuous_norm.continuousAt.eventually_lt_const hw]
          with y hy using hone y hy.le).fderiv_eq]
      simp
    · rw [(show g₀ =ᶠ[𝓝 w] fun _ => (0 : ℝ) by
        filter_upwards [continuous_norm.continuousAt.eventually_const_lt hw]
          with y hy using hzero y hy.le).fderiv_eq]
      simp
  have hpt : ∀ w, ENNReal.ofReal (sqGrad g₀ w) ≤
      K.indicator (fun w => ENNReal.ofReal (2 * B ^ 2 / L ^ 2 / ‖w‖ ^ 2)) w := by
    intro w
    by_cases hw : w ∈ K
    · rw [indicator_of_mem hw]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos : 0 < ‖w‖ := ha.trans_le hw.1
      have hne : w ≠ 0 := norm_pos_iff.1 hpos
      have hN := ((contDiffAt_norm ℝ hne).differentiableAt (n := (∞ : ℕ∞ω)) (by simp)).hasFDerivAt
      have hin := ((hN.mul_const a⁻¹).log (by positivity)).mul_const L⁻¹
      have hcomp := (((hsm.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt w hin).const_sub
        (1 : ℝ)
      have hkey : ∀ v : ℂ, ‖v‖ = 1 → fderiv ℝ g₀ w v ^ 2 ≤ B ^ 2 / L ^ 2 / ‖w‖ ^ 2 := by
        intro v hv
        rw [show fderiv ℝ g₀ w = _ from hcomp.fderiv]
        have h1 : |fderiv ℝ (fun y : ℂ => ‖y‖) w v| ≤ 1 := by
          have := (fderiv ℝ (fun y : ℂ => ‖y‖) w).le_of_opNorm_le
            (norm_fderiv_le_of_lipschitz ℝ lipschitzWith_one_norm) v
          simpa [hv] using this
        simp only [neg_apply, smul_apply, smul_eq_mul, neg_sq, ← mul_assoc, mul_pow]
        rw [← sq_abs (deriv _ _), ← sq_abs (fderiv ℝ (fun y : ℂ => ‖y‖) w v)]
        have h2 := pow_le_pow_left₀ (abs_nonneg _)
          (hB (Real.log (‖w‖ * a⁻¹) * L⁻¹)) 2
        have h3 : |fderiv ℝ (fun y : ℂ => ‖y‖) w v| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
        calc _ ≤ B ^ 2 * L⁻¹ ^ 2 * ((‖w‖ * a⁻¹)⁻¹) ^ 2 * a⁻¹ ^ 2 * 1 := by gcongr
          _ = B ^ 2 / L ^ 2 / ‖w‖ ^ 2 := by field_simp
      have h10 := hkey 1 norm_one
      have h01 := hkey Complex.I Complex.norm_I
      rw [sqGrad, show 2 * B ^ 2 / L ^ 2 / ‖w‖ ^ 2 = 2 * (B ^ 2 / L ^ 2 / ‖w‖ ^ 2) by ring]
      linarith
    · rw [indicator_of_notMem hw]
      simp [sqGrad, hflat w hw]
  refine ⟨fun ζ => g₀ (ζ - m), hsmooth.comp (contDiff_id.sub contDiff_const), fun ζ =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩,
    fun ζ => hone _, fun ζ => hzero _, ?_⟩
  have hshift : ∀ ζ, sqGrad (fun ζ => g₀ (ζ - m)) ζ = sqGrad g₀ (ζ - m) := fun ζ => by
    simp [sqGrad, fderiv_comp_sub]
  simp only [hshift]
  rw [lintegral_sub_right_eq_self (fun w => ENNReal.ofReal (sqGrad g₀ w)) m]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_indicator (s := K) (measurable_norm measurableSet_Icc)]
  refine (lintegral_annulus_inv_sq ha hac.le (by positivity)).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [← hL, h2L]
  field_simp
  ring

/-- **The bump of an annulus.**  A smooth function with values in `[0, 1]` is one for
`a' ≤ ‖ζ - m‖ ≤ b'`, zero off `√(a a') < ‖ζ - m‖ < √(b' b)` and has Dirichlet integral at most
`C / log (a' / a) + C / log (b / b')`. -/
theorem exists_annulus_logBump : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℂ) (a a' b' b : ℝ),
    0 < a → a < a' → a' ≤ b' → b' < b →
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ (∀ ζ, g ζ ∈ Icc (0 : ℝ) 1) ∧
      (∀ ζ, a' ≤ ‖ζ - m‖ → ‖ζ - m‖ ≤ b' → g ζ = 1) ∧
      tsupport g ⊆ {ζ | √(a * a') ≤ ‖ζ - m‖ ∧ ‖ζ - m‖ ≤ √(b' * b)} ∧ HasCompactSupport g ∧
      ∫⁻ ζ, ENNReal.ofReal (sqGrad g ζ) ≤
        ENNReal.ofReal (C / Real.log (a' / a) + C / Real.log (b / b')) := by
  obtain ⟨C, hC, hdisc⟩ := exists_disc_logBump
  refine ⟨4 * C, by positivity, fun m a a' b' b ha ha' hab hb => ?_⟩
  have hb' : 0 < b' := ha.trans (ha'.trans_le hab)
  -- the inner cut-off is one near the centre, so it is turned over
  obtain ⟨p, hps, hp01, hp1, hp0, hpI⟩ := hdisc m b' b hb' hb
  set c := √(a * a') with hc
  have hca : a < c := by rw [hc, Real.lt_sqrt ha.le]; nlinarith
  have hca' : c < a' := by rw [hc, Real.sqrt_lt' (ha.trans ha')]; nlinarith
  obtain ⟨q, hqs, hq01, hq1, hq0, hqI⟩ := hdisc m c a' (ha.trans hca) hca'
  have hq0' : ∀ ζ, a' ≤ ‖ζ - m‖ → q ζ = 0 := fun ζ hζ => hq0 ζ
    ((Real.sqrt_le_left (ha.trans ha').le).2 (by nlinarith) |>.trans hζ)
  set g : ℂ → ℝ := fun ζ => p ζ * (1 - q ζ) with hg
  set K : Set ℂ := {ζ | c ≤ ‖ζ - m‖ ∧ ‖ζ - m‖ ≤ √(b' * b)} with hK
  have hn : Continuous fun ζ : ℂ => ‖ζ - m‖ := by fun_prop
  have hKcl : IsClosed K := (isClosed_le continuous_const hn).inter
    (isClosed_le hn continuous_const)
  have hsupp : tsupport g ⊆ K := closure_minimal (fun ζ hζ => by
    simp only [hg, Function.mem_support, mul_ne_zero_iff, sub_ne_zero] at hζ
    exact ⟨le_of_not_ge fun h => hζ.2 (hq1 ζ h).symm, le_of_not_ge fun h => hζ.1 (hp0 ζ h)⟩) hKcl
  refine ⟨g, hps.mul (contDiff_const.sub hqs), fun ζ => ?_, fun ζ h1 h2 => ?_, hsupp, ?_, ?_⟩
  · have := hp01 ζ; have := hq01 ζ
    exact ⟨mul_nonneg (hp01 ζ).1 (sub_nonneg.2 (hq01 ζ).2),
      mul_le_one₀ (hp01 ζ).2 (sub_nonneg.2 (hq01 ζ).2) (sub_le_self _ (hq01 ζ).1)⟩
  · simp [hg, hp1 ζ h2, hq0' ζ h1]
  · refine (isCompact_closedBall m √(b' * b)).of_isClosed_subset (isClosed_tsupport g) fun ζ hζ =>
      ?_
    exact mem_closedBall_iff_norm.2 (hsupp hζ).2
  have hpt : ∀ ζ, sqGrad g ζ ≤ 2 * sqGrad p ζ + 2 * sqGrad q ζ := by
    intro ζ
    have hfd : HasFDerivAt g _ ζ := ((hps.differentiable (by simp)) ζ).hasFDerivAt.mul
      (((hqs.differentiable (by simp)) ζ).hasFDerivAt.const_sub 1)
    have hv : ∀ v, fderiv ℝ g ζ v ^ 2 ≤ 2 * fderiv ℝ p ζ v ^ 2 + 2 * fderiv ℝ q ζ v ^ 2 := by
      intro v
      rw [hfd.fderiv]
      simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
      have h1 := hp01 ζ
      have h2 := hq01 ζ
      nlinarith [sq_nonneg (p ζ * fderiv ℝ q ζ v + (1 - q ζ) * fderiv ℝ p ζ v),
        mul_nonneg (sub_nonneg.2 (pow_le_one₀ h1.1 h1.2 : p ζ ^ 2 ≤ 1))
          (sq_nonneg (fderiv ℝ q ζ v)),
        mul_nonneg (sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 h2.2) (sub_le_self _ h2.1) :
          (1 - q ζ) ^ 2 ≤ 1)) (sq_nonneg (fderiv ℝ p ζ v))]
    simp only [sqGrad]
    linarith [hv 1, hv Complex.I]
  have hlog : Real.log (a' / c) = Real.log (a' / a) / 2 := by
    rw [Real.log_div (ha.trans ha').ne' (ha.trans hca).ne', hc, Real.log_sqrt
      (mul_nonneg ha.le (ha.trans ha').le), Real.log_mul ha.ne' (ha.trans ha').ne',
      Real.log_div (ha.trans ha').ne' ha.ne']
    ring
  calc ∫⁻ ζ, ENNReal.ofReal (sqGrad g ζ)
      ≤ ∫⁻ ζ, 2 * ENNReal.ofReal (sqGrad p ζ) + 2 * ENNReal.ofReal (sqGrad q ζ) := by
        refine lintegral_mono fun ζ => (ENNReal.ofReal_le_ofReal (hpt ζ)).trans ?_
        rw [ENNReal.ofReal_add (mul_nonneg two_pos.le (sqGrad_nonneg _ _))
          (mul_nonneg two_pos.le (sqGrad_nonneg _ _)), ENNReal.ofReal_mul two_pos.le,
          ENNReal.ofReal_mul two_pos.le]
        simp
    _ ≤ 2 * ENNReal.ofReal (C / Real.log (b / b')) + 2 * ENNReal.ofReal
      (C / Real.log (a' / c)) := by
        rw [lintegral_add_left' (by
          refine (Measurable.const_mul (ENNReal.measurable_ofReal.comp ?_) _).aemeasurable
          exact ((measurable_fderiv_apply_const ℝ p 1).pow_const 2).add
            ((measurable_fderiv_apply_const ℝ p Complex.I).pow_const 2)),
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        gcongr
    _ ≤ _ := by
        have h1 : 0 < Real.log (b / b') := Real.log_pos ((one_lt_div hb').2 hb)
        have h2 : 0 < Real.log (a' / a) := Real.log_pos ((one_lt_div ha).2 ha')
        rw [hlog, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul two_pos.le,
          ← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : 0 ≤ C / Real.log (b / b') := by positivity
        rw [show C / (Real.log (a' / a) / 2) = 2 * (C / Real.log (a' / a)) by field_simp,
          show (4 * C) / Real.log (a' / a) = 4 * (C / Real.log (a' / a)) by ring,
          show (4 * C) / Real.log (b / b') = 4 * (C / Real.log (b / b')) by ring]
        linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **A bump read in a chart.**  A smooth function of compact support in the image of an open set
`U` of a chart is the reading of one on the surface with support in `U` and, over `U`, no larger
Dirichlet integral. -/
theorem exists_bump_of_chart {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {U : Set S} (hU : IsOpen U) (hUc : U ⊆ φ.source)
    {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hg0 : ∀ ζ, 0 ≤ g ζ) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ φ '' U) :
    ∃ ψ : S → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ p, 0 ≤ ψ p) ∧ tsupport ψ ⊆ U ∧
      (∀ p ∈ φ.source, ψ p = g (φ p)) ∧
      ∫⁻ y in φ '' U, ENNReal.ofReal (sqGrad (ψ ∘ φ.symm) y) ≤
        ∫⁻ y, ENNReal.ofReal (sqGrad g y) := by
  set ψ : S → ℝ := φ.source.indicator (g ∘ φ) with hψ
  have hKt : tsupport g ⊆ φ.target := hgU.trans (by
    rintro _ ⟨p, hp, rfl⟩
    exact φ.map_source (hUc hp))
  have hsupp : tsupport ψ ⊆ φ.symm '' tsupport g := by
    refine closure_minimal (fun p hp => ?_)
      (hgc.image_of_continuousOn (φ.continuousOn_symm.mono hKt)).isClosed
    have hps : p ∈ φ.source := mem_of_indicator_ne_zero hp
    rw [Function.mem_support, hψ, indicator_of_mem hps] at hp
    exact ⟨φ p, subset_tsupport g hp, φ.left_inv hps⟩
  have hsU : tsupport ψ ⊆ U := hsupp.trans (by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hgU hy
    rwa [φ.left_inv (hUc hp)])
  refine ⟨ψ, contMDiff_of_tsupport fun p hp => ?_,
    indicator_nonneg fun q _ => hg0 _, hsU, fun p hp => indicator_of_mem hp _, ?_⟩
  · have hps := hUc (hsU hp)
    refine (hg.contMDiff.contMDiffAt.comp p
      ((Stab.contMDiffOn_real (contMDiffOn_of_mem_maximalAtlas hφ)).contMDiffAt
        (φ.open_source.mem_nhds hps))).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hps] with q hq
    rw [hψ, indicator_of_mem hq]
  · have hopen : IsOpen (φ '' U) := φ.isOpen_image_of_subset_source hU hUc
    refine le_trans (le_of_eq (setLIntegral_congr_fun hopen.measurableSet fun y hy => ?_))
      (setLIntegral_le_lintegral _ _)
    have hev : ψ ∘ φ.symm =ᶠ[𝓝 y] g := by
      filter_upwards [hopen.mem_nhds hy] with w hw
      obtain ⟨q, hq, rfl⟩ := hw
      rw [Function.comp_apply, φ.left_inv (hUc hq), hψ, indicator_of_mem (hUc hq)]
      rfl
    simp only [sqGrad, hev.fderiv_eq]

end FurtherProofs.RationalSurgery.FloerAnalysis

end
