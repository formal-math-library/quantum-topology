/-
Balls whose boundaries cross every ray from the origin once are carried radially from the round
ball.
-/
import Canon.Lemmas.Analysis.ImplicitSmooth
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Push.Orientation
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Star.Flow
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Star.Levels
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial motions

If the origin is inside a ball and the boundary crosses every ray from it outwards, the ball is
the image of the round one by a motion along the rays, through balls of the same kind. Those
balls are star-like from height `0`. Along a path of such balls the motion is smooth in both
parameters, it depends on the ball alone, and the functions of the balls along it grow along all
the rays.

## Main results

* `HandleCalculus.Gamma4.exists_radialMotion`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm contDiff_sqNorm roundSphere)

/-- The logarithm of the Euclidean norm. -/
def logNorm (p : ℂ × ℝ) : ℝ := Real.log (sqNorm p) / 2

/-- The square norm is positive away from the origin. -/
theorem sqNorm_pos {p : ℂ × ℝ} (hp : p ≠ 0) : 0 < sqNorm p := by
  obtain ⟨x, z⟩ := p
  rcases eq_or_ne x 0 with rfl | hx
  · have hz : z ≠ 0 := fun h => hp (by rw [h]; rfl)
    simpa [sqNorm] using pow_two_pos_of_ne_zero hz
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 hx) 2) (sq_nonneg z)

/-- The square norm of a multiple. -/
theorem sqNorm_smul (c : ℝ) (p : ℂ × ℝ) : sqNorm (c • p) = c ^ 2 * sqNorm p := by
  simp only [sqNorm, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, smul_eq_mul,
    mul_pow, sq_abs]
  ring

/-- The square norm of a point, by the logarithm of its norm. -/
theorem sqNorm_eq_exp {p : ℂ × ℝ} (hp : p ≠ 0) : sqNorm p = Real.exp (2 * logNorm p) := by
  rw [logNorm, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (sqNorm_pos hp)]

/-- Moving along a ray adds to the logarithm of the norm. -/
theorem logNorm_exp_smul (s : ℝ) {p : ℂ × ℝ} (hp : p ≠ 0) :
    logNorm (Real.exp s • p) = s + logNorm p := by
  rw [logNorm, sqNorm_smul, Real.log_mul (pow_ne_zero 2 (Real.exp_ne_zero s)) (sqNorm_pos hp).ne',
    Real.log_pow, Real.log_exp, logNorm]
  push_cast
  ring

variable {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- The derivative of the function of a ball along a ray. -/
theorem hasDerivAt_ballFun_exp_smul (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (p : ℂ × ℝ) (c : ℝ) :
    HasDerivAt (fun u : ℝ => ballFun φ (Real.exp u • p))
      (fderiv ℝ (ballFun φ) (Real.exp c • p) (Real.exp c • p)) c :=
  ((contDiff_ballFun φ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt c
    ((Real.hasDerivAt_exp c).smul_const p)

/-- A ray meets the boundary at most once if it can only cross outwards. -/
theorem exp_smul_zero_unique {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hrad : ∀ p, ballFun φ p = 0 → 0 < fderiv ℝ (ballFun φ) p p) {p : ℂ × ℝ} {c c' : ℝ}
    (h : ballFun φ (Real.exp c • p) = 0) (h' : ballFun φ (Real.exp c' • p) = 0) : c = c' := by
  set g : ℝ → ℝ := fun u => ballFun φ (Real.exp u • p) with hgdef
  have hd := hasDerivAt_ballFun_exp_smul φ p
  suffices ∀ c c', c < c' → g c = 0 → g c' = 0 → False by
    rcases lt_trichotomy c c' with hl | he | hl
    · exact (this c c' hl h h').elim
    · exact he
    · exact (this c' c hl h' h).elim
  clear h h' c c'
  intro c c' hlt h h'
  have hle : ∀ u ∈ Icc c c', -g u ≤ 0 :=
    image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => (0 : ℝ)) (B' := fun _ => 0)
      (fun u _ => (hd u).neg.continuousAt.continuousWithinAt)
      (fun u _ => (hd u).neg.hasDerivWithinAt) (neg_nonpos.2 h.ge)
      (fun u => hasDerivAt_const u 0) fun u _ hu => by
        simpa using hrad _ (neg_eq_zero.1 hu)
  have hs := (hd c').tendsto_slope.eventually_const_lt (hrad _ h')
  have hs' : ∀ᶠ u in 𝓝[<] c', 0 < slope g c' u :=
    hs.filter_mono (nhdsWithin_mono _ fun u hu => ne_of_lt hu)
  obtain ⟨u, hu, hu'⟩ := (hs'.and (Ioo_mem_nhdsLT hlt)).exists
  rw [slope_def_field, h', sub_zero] at hu
  rcases div_pos_iff.1 hu with ⟨-, h2⟩ | ⟨h1, -⟩
  · linarith [hu'.2]
  · linarith [hle u ⟨hu'.1.le, hu'.2.le⟩]

/-- Every ray from an inner origin meets the boundary. -/
theorem exists_exp_smul_zero {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (h0 : ballFun φ 0 < 0) {p : ℂ × ℝ}
    (hp : p ≠ 0) : ∃ c : ℝ, ballFun φ (Real.exp c • p) = 0 := by
  have hg : Continuous fun c : ℝ => ballFun φ (Real.exp c • p) :=
    (contDiff_ballFun φ).continuous.comp (Real.continuous_exp.smul continuous_const)
  have hbot : Tendsto (fun c : ℝ => ballFun φ (Real.exp c • p)) atBot (𝓝 (ballFun φ 0)) := by
    have h := Real.tendsto_exp_atBot.smul_const p
    rw [zero_smul] at h
    exact ((contDiff_ballFun φ).continuous.tendsto 0).comp h
  obtain ⟨c₁, hc₁⟩ := (hbot.eventually_lt_const h0).exists
  obtain ⟨C, hC⟩ := (isCompact_unitBall.image φ.continuous).isBounded.exists_norm_le
  set c₂ := Real.log ((|C| + 1) / ‖p‖) with hc₂d
  have hc₂ : 0 < ballFun φ (Real.exp c₂ • p) := lt_of_not_ge fun hle => by
    have h := hC _ ((image_unitBall_eq φ).symm.subset hle)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hc₂d,
      Real.exp_log (div_pos (by positivity) (norm_pos_iff.2 hp)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hp)] at h
    linarith [le_abs_self C]
  obtain ⟨c, -, hc⟩ := intermediate_value_uIcc hg.continuousOn (mem_uIcc_of_le hc₁.le hc₂.le)
  exact ⟨c, hc⟩

/-- Each ray meets the boundary once, at a point depending smoothly on time and direction. -/
theorem exists_radialCoordinate (hΦ : IsDiffeoPath Φ) (h0 : ∀ t, ballFun (Φ t) 0 < 0)
    (hrad : ∀ t p, ballFun (Φ t) p = 0 → 0 < fderiv ℝ (ballFun (Φ t)) p p) :
    ∃ a : ℝ × (ℂ × ℝ) → ℝ,
      (∀ q : ℝ × (ℂ × ℝ), q.2 ≠ 0 → ContDiffAt ℝ ∞ a q) ∧
      (∀ t p, p ≠ 0 → ballFun (Φ t) (Real.exp (a (t, p) - logNorm p) • p) = 0) ∧
      ∀ t p c, p ≠ 0 → ballFun (Φ t) (Real.exp c • p) = 0 → c = a (t, p) - logNorm p := by
  have hex : ∀ q : ℝ × (ℂ × ℝ), ∃ c : ℝ,
      q.2 ≠ 0 → ballFun (Φ q.1) (Real.exp c • q.2) = 0 := fun q => by
    by_cases hq : q.2 = 0
    · exact ⟨0, fun h => absurd hq h⟩
    · obtain ⟨c, hc⟩ := exists_exp_smul_zero (h0 q.1) hq
      exact ⟨c, fun _ => hc⟩
  choose σ hσ using hex
  have heq : ∀ t p c, p ≠ 0 → ballFun (Φ t) (Real.exp c • p) = 0 → c = σ (t, p) :=
    fun t p c hp hc => exp_smul_zero_unique (hrad t) hc (hσ (t, p) hp)
  refine ⟨fun q => σ q + logNorm q.2, fun q hq => ?_, fun t p hp => ?_, fun t p c hp hc => ?_⟩
  · set F : (ℝ × (ℂ × ℝ)) × ℝ → ℝ := fun w => ballFun (Φ w.1.1) (Real.exp w.2 • w.1.2)
    have hF : ContDiff ℝ ∞ F := ContDiff.comp (g := fun w : ℝ × (ℂ × ℝ) => ballFun (Φ w.1) w.2)
      (f := fun w : (ℝ × (ℂ × ℝ)) × ℝ => (w.1.1, Real.exp w.2 • w.1.2)) hΦ.contDiff_ballFun
      ((contDiff_fst.comp contDiff_fst).prodMk
        ((Real.contDiff_exp.comp contDiff_snd).smul (contDiff_snd.comp contDiff_fst)))
    have hne : deriv (fun c => F (q, c)) (σ q) ≠ 0 := by
      rw [(hasDerivAt_ballFun_exp_smul (Φ q.1) q.2 (σ q)).deriv]
      exact (hrad _ _ (hσ q hq)).ne'
    obtain ⟨f, ε, δ, hε, -, -, hf, -, hsol⟩ :=
      ParametricMorse.exists_contDiff_implicit hF (hσ q hq) hne one_pos
    have hsq : ContDiffAt ℝ ∞ (fun q : ℝ × (ℂ × ℝ) => logNorm q.2) q :=
      (((contDiff_sqNorm.comp contDiff_snd).contDiffAt).log (sqNorm_pos hq).ne').div_const 2
    refine (hf.contDiffAt.add hsq).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds q hε,
      (isOpen_ne.preimage continuous_snd).mem_nhds hq] with w hw hw0
    exact congrArg (· + logNorm w.2) (heq w.1 w.2 (f w) hw0 (hsol w hw).2.1).symm
  · simpa using hσ (t, p) hp
  · simpa using heq t p c hp hc

/-- A radial field on a shell which holds all the motions bounded by `M`, with compact
support. -/
theorem exists_radialField {a : ℝ × (ℂ × ℝ) → ℝ}
    (ha : ∀ q : ℝ × (ℂ × ℝ), q.2 ≠ 0 → ContDiffAt ℝ ∞ a q) (M : ℝ) :
    ∃ v : ℝ × (ℂ × ℝ) → ℂ × ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      (∀ t p, ∃ c : ℝ, v (t, p) = c • p) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ p, p ≠ 0 → |logNorm p| ≤ 4 * M → v (t, p) = a (t, p) • p) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (∀ p, p ≠ 0 → a (s, p) = a (t, p)) →
        ∀ p, v (s, p) = v (t, p) := by
  set T := Real.smoothTransition
  set A := Real.exp (-(8 * M)) / 2 with hAd
  set B := Real.exp (8 * M) with hBd
  have hA : 0 < A := by positivity
  have hB : 0 < B := Real.exp_pos _
  set η : ℂ × ℝ → ℝ := fun p => T ((sqNorm p - A) / A) * T ((2 * B - sqNorm p) / B) with hηd
  have hη : ContDiff ℝ ∞ η :=
    (Real.smoothTransition.contDiff.comp ((contDiff_sqNorm.sub contDiff_const).div_const A)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_sqNorm).div_const B))
  set b : ℝ → ℝ := fun t => T (t + 1) * T (2 - t) with hbd
  have hb : ContDiff ℝ ∞ b :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hb1 : ∀ t ∈ Icc (0 : ℝ) 1, b t = 1 := fun t ht => by
    simp [hbd, T, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ t + 1 by linarith [ht.1]),
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - t by linarith [ht.2])]
  refine ⟨fun q => (b q.1 * η q.2 * a q) • q.2, contDiff_iff_contDiffAt.2 fun q => ?_, ?_,
    fun t p => ⟨_, rfl⟩, fun t ht p hp h => ?_, fun s hs t ht hst p => ?_⟩
  · by_cases hq : q.2 = 0
    · refine (contDiffAt_const (c := (0 : ℂ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (contDiff_sqNorm.continuous.comp continuous_snd)
        continuous_const).mem_nhds (show sqNorm q.2 < A by simpa [hq, sqNorm] using hA)] with w hw
      have hw' : (sqNorm w.2 - A) / A ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (le_of_lt hw)) hA.le
      simp [hηd, T, hw']
    · exact ((((hb.comp contDiff_fst).mul (hη.comp contDiff_snd)).contDiffAt).mul
        (ha q hq)).smul contDiffAt_snd
  · refine HasCompactSupport.intro ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).prod
      (isCompact_closedBall (0 : ℂ × ℝ) (2 * B + 1))) fun q hq => ?_
    rw [mem_prod, not_and_or] at hq
    rcases hq with hq | hq
    · rw [mem_Icc, not_and_or, not_le, not_le] at hq
      have : b q.1 = 0 := by
        rcases hq with h | h
        · simp [hbd, T, Real.smoothTransition.zero_of_nonpos (show q.1 + 1 ≤ 0 by linarith)]
        · simp [hbd, T, Real.smoothTransition.zero_of_nonpos (show 2 - q.1 ≤ 0 by linarith)]
      simp [this]
    · rw [Metric.mem_closedBall, dist_zero_right, not_le, Prod.norm_def] at hq
      have h2 : 2 * B ≤ ‖q.2.1‖ ^ 2 + q.2.2 ^ 2 := by
        rcases lt_max_iff.1 hq with h | h
        · nlinarith [sq_nonneg q.2.2]
        · rw [Real.norm_eq_abs] at h
          nlinarith [sq_abs q.2.2, sq_nonneg ‖q.2.1‖]
      have : η q.2 = 0 := by
        simp [hηd, T, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (show 2 * B ≤ sqNorm q.2 from h2)) hB.le)]
      simp [this]
  · have h1 : 2 * A ≤ sqNorm p := by
      rw [hAd, sqNorm_eq_exp hp, mul_div_cancel₀ _ two_ne_zero]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h).1])
    have h2 : sqNorm p ≤ B := by
      rw [hBd, sqNorm_eq_exp hp]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h).2])
    simp [hηd, hb1 t ht, T, Real.smoothTransition.one_of_one_le
        (show 1 ≤ (sqNorm p - A) / A by rw [le_div_iff₀ hA]; linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ (2 * B - sqNorm p) / B by
        rw [le_div_iff₀ hB]; linarith)]
  · by_cases hp : p = 0
    · simp [hp]
    · simp [hb1 s hs, hb1 t ht, hst p hp]

/-- The derivative of the logarithm of the norm along the ray is one. -/
theorem hasFDerivAt_logNorm {r : ℂ × ℝ} (hr : r ≠ 0) :
    HasFDerivAt logNorm (fderiv ℝ logNorm r) r ∧ fderiv ℝ logNorm r r = 1 := by
  have hd : HasFDerivAt logNorm (fderiv ℝ logNorm r) r :=
    (((contDiff_sqNorm.contDiffAt.log (sqNorm_pos hr).ne').div_const 2).differentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivAt
  refine ⟨hd, ?_⟩
  have h1 : HasDerivAt (fun s : ℝ => logNorm (Real.exp s • r)) (fderiv ℝ logNorm r r) 0 :=
    hd.comp_hasDerivAt_of_eq 0
      ((Real.hasDerivAt_exp 0).smul_const r |>.congr_deriv (by simp)) (by simp)
  refine h1.unique ?_
  rw [funext fun s => logNorm_exp_smul s hr]
  exact (hasDerivAt_id 0).add_const _

section RayFlow

variable {v : ℝ × (ℂ × ℝ) → ℂ × ℝ} {ψ : ℝ → ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- The flow of a field along the rays moves only points other than the origin. -/
theorem IsFlowFamily.ne_zero (hψ : IsFlowFamily v ψ) (hv : ∀ t p, ∃ c : ℝ, v (t, p) = c • p)
    (w t : ℝ) {p : ℂ × ℝ} (hp : p ≠ 0) : ψ w t p ≠ 0 := by
  intro h
  have h0 : ψ w t 0 = 0 :=
    (hψ.eq_of_hasDerivAt (t := t) (γ := fun _ => (0 : ℂ × ℝ))
      (show (0 : ℝ) ∈ Ioo (-|w| - 1) (|w| + 1) from
        ⟨by linarith [abs_nonneg w], by linarith [abs_nonneg w]⟩)
      (fun x _ => by
        obtain ⟨c, hc⟩ := hv t 0
        simpa [hc] using hasDerivAt_const x (0 : ℂ × ℝ))
      ⟨by linarith [neg_abs_le w], by linarith [le_abs_self w]⟩).symm
  exact hp ((ψ w t).injective (h.trans h0.symm))

/-- The flow of a field along the rays keeps every ray. -/
theorem IsFlowFamily.exists_exp_smul (hψ : IsFlowFamily v ψ)
    (hv : ∀ t p, ∃ c : ℝ, v (t, p) = c • p) (w t : ℝ) {p : ℂ × ℝ} (hp : p ≠ 0) :
    ∃ g : ℝ, ψ w t p = Real.exp g • p := by
  set r : ℝ → ℂ × ℝ := fun x => ψ x t p
  set f : ℝ → ℝ := fun x => fderiv ℝ logNorm (r x) (v (t, r x))
  have hr : Continuous r :=
    continuous_iff_continuousAt.2 fun x => (hψ.hasDerivAt x t p).continuousAt
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => by
    have hl : ContDiffAt ℝ ∞ logNorm (r x) :=
      (contDiff_sqNorm.contDiffAt.log (sqNorm_pos (hψ.ne_zero hv x t hp)).ne').div_const 2
    have hd : ContinuousAt (fun y => fderiv ℝ logNorm (r y)) x :=
      (hl.fderiv_right (m := ∞) (by simp)).continuousAt.comp hr.continuousAt
    exact hd.clm_apply
      (hψ.contDiff_field.continuous.comp (continuous_const.prodMk hr)).continuousAt
  have hfr : ∀ x, v (t, r x) = f x • r x := fun x => by
    obtain ⟨c, hc⟩ := hv t (r x)
    simp only [f, hc, map_smul, smul_eq_mul]
    rw [(hasFDerivAt_logNorm (r := r x) (hψ.ne_zero hv x t hp)).2, mul_one]
  have hd : ∀ x, HasDerivAt (fun x => Real.exp (-(∫ y in (0 : ℝ)..x, f y)) • r x) 0 x :=
    fun x => ((hf.integral_hasStrictDerivAt 0 x).hasDerivAt.neg.exp.smul
      (hψ.hasDerivAt x t p)).congr_deriv (by
        rw [show v (t, ψ x t p) = f x • ψ x t p from hfr x, smul_smul, ← add_smul]
        simp)
  have h := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv)
    w 0
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_smul, r,
    hψ.zero_apply] at h
  refine ⟨∫ y in (0 : ℝ)..w, f y, ?_⟩
  conv_rhs => rw [← h, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

/-- The function of a ball carried along the rays has no critical point along a ray. -/
theorem IsFlowFamily.fderiv_ballFun_self_ne_zero (hψ : IsFlowFamily v ψ)
    (hv : ∀ t p, ∃ c : ℝ, v (t, p) = c • p) (w t : ℝ) {q : ℂ × ℝ} (hq : q ≠ 0) :
    fderiv ℝ (ballFun (ψ w t)) q q ≠ 0 := by
  set T := fun y => ψ (-w) t y with hT
  set p := T q with hpd
  have hp : p ≠ 0 := hψ.ne_zero hv (-w) t hq
  have hTd : HasDerivAt (fun s : ℝ => T (Real.exp s • q)) (fderiv ℝ T q q) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((ψ (-w) t).contDiff.differentiable (by simp) q).hasFDerivAt
      ((Real.hasDerivAt_exp 0).smul_const q |>.congr_deriv (by simp)) (by simp)
  set e := fderiv ℝ logNorm p (fderiv ℝ T q q)
  set g : ℝ → ℝ := fun s => logNorm (T (Real.exp s • q)) - logNorm p
  have hg : HasDerivAt g e 0 :=
    ((hasFDerivAt_logNorm hp).1.comp_hasDerivAt_of_eq 0 hTd (by simp [hpd])).sub_const _
  have hTs : ∀ s, T (Real.exp s • q) = Real.exp (g s) • p := fun s => by
    obtain ⟨g₀, hg₀⟩ := hψ.exists_exp_smul hv (-w) t
      (smul_ne_zero (Real.exp_ne_zero s) hq)
    obtain ⟨g₁, hg₁⟩ := hψ.exists_exp_smul hv (-w) t hq
    have e1 : T (Real.exp s • q) = Real.exp (g₀ + s - g₁) • p := by
      rw [hpd, hT]
      simp only [hg₀, hg₁, smul_smul, ← Real.exp_add]
      congr 2
      ring
    simp only [g]
    rw [e1, logNorm_exp_smul _ hp, add_sub_cancel_right]
  have hF : HasDerivAt (fun s : ℝ => ballFun (ψ w t) (Real.exp s • q))
      (2 * e * sqNorm p) 0 := by
    have h1 : HasDerivAt (fun s => Real.exp (2 * g s) * sqNorm p - 1) (2 * e * sqNorm p) 0 :=
      ((((hg.const_mul 2).exp).mul_const _).sub_const 1).congr_deriv (by simp [g, hpd])
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    show sqNorm ((ψ w t).symm (Real.exp s • q)) - 1 = _
    rw [hψ.symm_apply, show ψ (-w) t (Real.exp s • q) = _ from hTs s, sqNorm_smul,
      ← Real.exp_nat_mul]
    norm_num
  intro hzero
  have h1 := hasDerivAt_ballFun_exp_smul (ψ w t) q 0
  rw [Real.exp_zero, one_smul, hzero] at h1
  have he : e = 0 := by
    have := h1.unique hF
    rcases mul_eq_zero.1 this.symm with h | h
    · linarith
    · exact absurd h (sqNorm_pos hp).ne'
  -- otherwise the differential of the flow kills `q`
  have hD : fderiv ℝ T q q = 0 := by
    refine (hTd.unique ((hg.exp.smul_const p).congr_of_eventuallyEq
      (Eventually.of_forall hTs))).trans ?_
    simp [he]
  have hinv : HasFDerivAt (fun y => (ψ (-w) t).symm (T y))
      ((fderiv ℝ (ψ (-w) t).symm p).comp (fderiv ℝ T q)) q :=
    ((ψ (-w) t).symm.contDiff.differentiable (by simp) _).hasFDerivAt.comp q
      ((ψ (-w) t).contDiff.differentiable (by simp) q).hasFDerivAt
  rw [show (fun y => (ψ (-w) t).symm (T y)) = id from funext (ψ (-w) t).symm_apply_apply]
    at hinv
  have := congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℂ × ℝ => L q) ((hasFDerivAt_id q).unique hinv)
  simp [hD, hq] at this

/-- The functions of the balls carried along the rays grow along every ray. -/
theorem IsFlowFamily.fderiv_ballFun_self_pos (hψ : IsFlowFamily v ψ)
    (hv : ∀ t p, ∃ c : ℝ, v (t, p) = c • p) (u t : ℝ) {q : ℂ × ℝ} (hq : q ≠ 0) :
    0 < fderiv ℝ (ballFun (ψ u t)) q q := by
  have hP : IsDiffeoPath fun w => ψ w t :=
    hψ.isDiffeoPath (s := fun w => w) (t := fun _ => t) contDiff_id contDiff_const
  have hc : Continuous fun w => fderiv ℝ (ballFun (ψ w t)) q q :=
    Continuous.comp (g := fun z : ℝ × (ℂ × ℝ) => fderiv ℝ (ballFun (ψ z.1 t)) z.2 q)
      (f := fun w : ℝ => (w, q)) (hP.continuous_fderiv_ballFun q)
      (continuous_id.prodMk continuous_const)
  have hstart : 0 < fderiv ℝ (ballFun (ψ 0 t)) q q := by
    have h1 := hasDerivAt_ballFun_exp_smul (ψ 0 t) q 0
    rw [Real.exp_zero, one_smul] at h1
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (2 * s) * sqNorm q - 1) (2 * sqNorm q) 0 := by
      simpa using (((((hasDerivAt_id (0 : ℝ)).const_mul 2).exp).mul_const (sqNorm q)).sub_const 1)
    rw [h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      show sqNorm ((ψ 0 t).symm (Real.exp s • q)) - 1 = _
      rw [hψ.symm_apply, neg_zero, hψ.zero_apply, sqNorm_smul, ← Real.exp_nat_mul]
      norm_num))]
    exact mul_pos two_pos (sqNorm_pos hq)
  by_contra! hle
  obtain ⟨w, -, hw⟩ := isPreconnected_univ.intermediate_value (mem_univ u) (mem_univ 0)
    hc.continuousOn ⟨hle, hstart.le⟩
  exact hψ.fderiv_ballFun_self_ne_zero hv w t hq hw

end RayFlow

/-- A ball whose boundary crosses the rays outwards, and is reached along them from the round
sphere, is star-like from height `0`. -/
theorem isStarAt_of_radial {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hsph : ∀ p, sqNorm p = 1 → ∃ c : ℝ, 0 < c ∧ φ p = c • p)
    (hrad : ∀ q, ballFun φ q = 0 → 0 < fderiv ℝ (ballFun φ) q q) :
    IsStarAt (φ '' unitBall) 0 := by
  refine isStarAt_image_iff.2 ⟨?_, fun q hq hh => ?_⟩
  · have e : frontier (φ '' unitBall) ∩ Prod.snd ⁻¹' {0} =
        φ '' ((fun w : ℂ => (w, (0 : ℝ))) '' Metric.sphere 0 1) := by
      rw [frontier_image]
      ext q
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hz⟩
        obtain ⟨c, hc, hcp⟩ := hsph p hp
        have hz' : p.2 = 0 := by simpa [hcp, hc.ne'] using hz
        refine ⟨p, ⟨p.1, ?_, Prod.ext rfl hz'.symm⟩, rfl⟩
        have hp' : ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 := hp
        rw [hz'] at hp'
        simpa using (pow_eq_one_iff_of_nonneg (norm_nonneg p.1) two_ne_zero).1 (by linarith)
      · rintro ⟨p, ⟨w, hw, rfl⟩, rfl⟩
        have hp : sqNorm (w, (0 : ℝ)) = 1 := by simp_all [sqNorm]
        obtain ⟨c, hc, hcp⟩ := hsph _ hp
        exact ⟨mem_image_of_mem _ hp, by simp [hcp]⟩
    rw [e]
    exact ((isConnected_sphere (by simp [Complex.rank_real_complex]) 0 zero_le_one).image _
      (continuous_id.prodMk continuous_const).continuousOn).image _ φ.continuous.continuousOn
  · have h := hrad q hq
    rw [show fderiv ℝ (ballFun φ) q q =
        fderiv ℝ (ballFun φ) q ((q.1, 0) + q.2 • ((0 : ℂ), (1 : ℝ))) by simp,
      map_add, map_smul, hh, zero_add] at h
    simpa using h

/-- **Radial motions.** A path of balls whose boundaries cross the rays from the origin outwards
is reached from the round ball along the rays, through balls star-like from height `0`. -/
theorem exists_radialMotion (hΦ : IsDiffeoPath Φ) (hball : ∀ t, IsBall (Φ t '' unitBall))
    (h0 : ∀ t, ballFun (Φ t) 0 < 0)
    (hrad : ∀ t p, ballFun (Φ t) p = 0 → 0 < fderiv ℝ (ballFun (Φ t)) p p) :
    ∃ R : ℝ → ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ),
      (∀ t, IsDiffeoPath fun u => R u t) ∧ (∀ u, IsDiffeoPath fun t => R u t) ∧
      (∀ t p, R 0 t p = p) ∧ (∀ t ∈ Icc (0 : ℝ) 1, R 1 t '' unitBall = Φ t '' unitBall) ∧
      (∀ u t, IsPositive (R u t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, IsStarAt (R u t '' unitBall) 0) ∧
      (∀ u t q, q ≠ 0 → 0 < fderiv ℝ (ballFun (R u t)) q q) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        Φ s '' unitBall = Φ t '' unitBall → R 1 s = R 1 t := by
  obtain ⟨a, ha, ha0, hauniq⟩ := exists_radialCoordinate hΦ h0 hrad
  have hhom : ∀ t p s, p ≠ 0 → a (t, Real.exp s • p) = a (t, p) := fun t p s hp => by
    have h := hauniq t (Real.exp s • p) (a (t, p) - logNorm p - s)
      (smul_ne_zero (Real.exp_ne_zero s) hp) (by
        rw [smul_smul, ← Real.exp_add, sub_add_cancel]
        exact ha0 t p hp)
    rw [logNorm_exp_smul s hp] at h
    linarith
  have hon : ∀ t q, ballFun (Φ t) q = 0 → q ≠ 0 ∧ a (t, q) = logNorm q := fun t q hq => by
    have hq0 : q ≠ 0 := fun h => (h0 t).ne (h ▸ hq)
    exact ⟨hq0, by linarith [hauniq t q 0 hq0 (by rwa [Real.exp_zero, one_smul])]⟩
  have hne : ∀ p : ℂ × ℝ, sqNorm p = 1 → p ≠ 0 := fun p hp h => by simp [h, sqNorm] at hp
  have hl0 : ∀ p : ℂ × ℝ, sqNorm p = 1 → logNorm p = 0 := fun p hp => by simp [logNorm, hp]
  -- a bound for the motion
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, p ≠ 0 → |a (t, p)| ≤ M := by
    obtain ⟨K, hK, hKm⟩ := hΦ.exists_compact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    set Z := Icc (0 : ℝ) 1 ×ˢ K ∩ {q : ℝ × (ℂ × ℝ) | ballFun (Φ q.1) q.2 = 0}
    have hZ : IsCompact Z :=
      (isCompact_Icc.prod hK).inter_right (isClosed_eq hΦ.contDiff_ballFun.continuous
        continuous_const)
    have hlog : ContinuousOn (fun q : ℝ × (ℂ × ℝ) => logNorm q.2) Z :=
      ((contDiff_sqNorm.continuous.comp continuous_snd).continuousOn.log fun q hq =>
        (sqNorm_pos (hon q.1 q.2 hq.2).1).ne').div_const 2
    obtain ⟨C, hC⟩ := hZ.exists_bound_of_continuousOn hlog
    refine ⟨|C| + 1, by linarith [abs_nonneg C], fun t ht p hp => ?_⟩
    have h := ha0 t p hp
    have h' := hC (t, Real.exp (a (t, p) - logNorm p) • p) ⟨⟨ht, hKm t ht _ h.le⟩, h⟩
    rw [Real.norm_eq_abs] at h'
    simp only [logNorm_exp_smul _ hp, sub_add_cancel] at h'
    linarith [le_abs_self C]
  obtain ⟨v, hv, hvc, hvr, hv1, hveq⟩ := exists_radialField ha M
  obtain ⟨ψ, hψ⟩ := exists_flowFamily hv hvc
  -- the flow near the round sphere
  have hflow : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, q ≠ 0 → |logNorm q| ≤ 2 * M → ∀ u ∈ Ioo (-2 : ℝ) 2,
      ψ u t q = Real.exp (u * a (t, q)) • q := by
    intro t ht q hq hl u hu
    have h := hψ.eq_of_hasDerivAt (t := t) (γ := fun w => Real.exp (w * a (t, q)) • q)
      (show (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num) (fun w hw => ?_) hu
    · simpa using h.symm
    have hl' : |w * a (t, q) + logNorm q| ≤ 4 * M := by
      have h1 : |w * a (t, q)| ≤ 2 * M := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ⟨hw.1.le, hw.2.le⟩) (hM t ht q hq) (abs_nonneg _) two_pos.le
      linarith [abs_add_le (w * a (t, q)) (logNorm q)]
    rw [hv1 t ht _ (smul_ne_zero (Real.exp_ne_zero _) hq) (by rwa [logNorm_exp_smul _ hq]),
      hhom t q _ hq, smul_smul, mul_comm]
    simpa using ((hasDerivAt_id w).mul_const (a (t, q))).exp.smul_const q
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p, sqNorm p = 1 →
      ψ u t p = Real.exp (u * a (t, p)) • p := fun t ht u hu p hp =>
    hflow t ht p (hne p hp) (by rw [hl0 p hp, abs_zero]; linarith) u
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hradial := hψ.fderiv_ballFun_self_pos hvr
  have hpos : ∀ u t, IsPositive (ψ u t) := fun u t => by
    have h : IsPositive (ψ 0 t) := by
      rw [show ψ 0 t = Diffeomorph.refl _ _ _ from Diffeomorph.ext (hψ.zero_apply t)]
      exact IsPositive.refl
    exact IsPositive.of_path (hψ.isDiffeoPath contDiff_id contDiff_const) h u
  have hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q, ballFun (ψ u t) q = 0 → q ≠ 0 := by
    intro t ht u hu q hq
    have hp : sqNorm ((ψ u t).symm q) = 1 := sub_eq_zero.1 hq
    rw [← (ψ u t).apply_symm_apply q, hbound t ht u hu _ hp]
    exact smul_ne_zero (Real.exp_ne_zero _) (hne _ hp)
  refine ⟨ψ, fun t => hψ.isDiffeoPath contDiff_id contDiff_const,
    fun u => hψ.isDiffeoPath contDiff_const contDiff_id, hψ.zero_apply, fun t ht => ?_, hpos,
    fun t ht u hu => isStarAt_of_radial
      (fun p hp => ⟨_, Real.exp_pos _, hbound t ht u hu p hp⟩)
      (fun q hq => hradial u t (hfix t ht u hu q hq)),
    fun u t q hq => hradial u t hq,
    fun s hs t ht hst => hψ.congr (hveq s hs t ht fun p hp => ?_) 1⟩
  · refine IsBall.eq_of_frontier_eq ⟨ψ 1 t, hpos 1 t, rfl⟩ (hball t) ?_
    rw [frontier_image, frontier_image_unitBall]
    ext q
    refine ⟨?_, fun (hq : ballFun (Φ t) q = 0) => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      rw [hbound t ht 1 (right_mem_Icc.2 zero_le_one) p hp, one_mul]
      simpa [hl0 p hp] using ha0 t p (hne p hp)
    · obtain ⟨hq0, hqa⟩ := hon t q hq
      have hp : sqNorm (Real.exp (-a (t, q)) • q) = 1 := by
        rw [sqNorm_smul, sqNorm_eq_exp hq0, hqa, ← Real.exp_nat_mul, ← Real.exp_add]
        simp
      refine ⟨_, hp, ?_⟩
      rw [hbound t ht 1 (right_mem_Icc.2 zero_le_one) _ hp, hhom _ _ _ hq0, smul_smul,
        ← Real.exp_add]
      simp
  · have hz : {x | ballFun (Φ s) x = 0} = {x | ballFun (Φ t) x = 0} := by
      rw [← frontier_image_unitBall, hst, frontier_image_unitBall]
    have h : ballFun (Φ s) (Real.exp (a (t, p) - logNorm p) • p) = 0 := by
      exact hz.superset (ha0 t p hp)
    linarith [hauniq s p _ hp h]

end HandleCalculus.Gamma4

end
