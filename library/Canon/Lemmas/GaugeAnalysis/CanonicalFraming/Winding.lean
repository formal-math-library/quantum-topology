/-
The winding of nearly holomorphic fields on the circles of a cylinder does not decrease from a
disc.
-/
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.CircleIntegral
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.LeftMode
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The regularised winding

With `φ = 1 / (|v|² + ε)`, `N = Im (v_t conj v)` and `M = Im (v_s conj v)` one has
`∂ₛ (N φ) - ∂ₜ (M φ) = 2 J ε φ²`, where `J = Im (v_t conj v_s) ≥ -|v_s + i v_t|² / 4`.  So the
regularised winding of a field with `|v_s + i v_t| ≤ C |v|` increases up to a term that tends to
zero with `ε`, and it is not negative on a disc.

## Main results

* `GaugeAnalysis.regularWinding_disc_nonneg`, `winding_nonneg_of_nearlyHolomorphic`.
* `GaugeAnalysis.winding_div`, `tendsto_winding_leftMode_mul`.
-/

open scoped ContDiff Topology RealInnerProductSpace ComplexConjugate
open Set Filter MeasureTheory FarFloer.Taubes

noncomputable section

namespace GaugeAnalysis

variable {v : CylinderField} {I : Set ℝ} {ε C : ℝ}

/-- The density of the growth of the regularised winding. -/
def windingDensity (v : CylinderField) (ε s t : ℝ) : ℝ :=
  2 * (circleDerivative v s t * conj (timeDerivative v s t)).im * ε / (‖v s t‖ ^ 2 + ε) ^ 2

/-- The regularised winding grows with `windingDensity`. -/
theorem hasDerivAt_regularWinding (hI : IsOpen I)
    (hv : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => v q.1 q.2) (I ×ˢ univ))
    (hp : ∀ s ∈ I, Function.Periodic (v s) 1) (hε : 0 < ε) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (regularWinding v ε) (∫ t in (0 : ℝ)..1, windingDensity v ε s t) s := by
  let W : ℝ × ℝ → ℂ := fun q => v q.1 q.2
  let A : ℝ × ℝ → ℂ := fun q => fderiv ℝ W q (1, 0)
  let B : ℝ × ℝ → ℂ := fun q => fderiv ℝ W q (0, 1)
  have hO : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hW1 : ContDiffOn ℝ 1 W (I ×ˢ univ) := hv.of_le (by exact_mod_cast le_top)
  have hW2 : ContDiffOn ℝ 2 W (I ×ˢ univ) := hv.of_le (WithTop.coe_le_coe.2 le_top)
  have hA : ContDiffOn ℝ 1 A (I ×ˢ univ) :=
    (hW2.fderiv_of_isOpen hO (by norm_num)).clm_apply contDiffOn_const
  have hB : ContDiffOn ℝ 1 B (I ×ˢ univ) :=
    (hW2.fderiv_of_isOpen hO (by norm_num)).clm_apply contDiffOn_const
  have eA : ∀ x ∈ I, ∀ t, timeDerivative v x t = A (x, t) := fun x hx t =>
    (hasDerivAt_band_fst hI hW1 hx t).deriv
  have eB : ∀ x ∈ I, ∀ t, circleDerivative v x t = B (x, t) := fun x hx t =>
    (hasDerivAt_band_snd hI hW1 hx t).deriv
  let K : ℝ × ℝ → ℝ := fun q => ‖W q‖ ^ 2 + ε
  have hK0 : ∀ q, 0 < K q := fun q => by positivity
  have hK : ContDiffOn ℝ 1 K (I ×ˢ univ) := (hW1.norm_sq ℝ).add contDiffOn_const
  let G : ℝ × ℝ → ℝ := fun q => (B q * conj (W q)).im / K q
  let H : ℝ × ℝ → ℝ := fun q => (A q * conj (W q)).im / K q
  have hconj : ContDiffOn ℝ 1 (fun q => conj (W q)) (I ×ˢ univ) :=
    Complex.conjCLE.contDiff.comp_contDiffOn hW1
  have hG : ContDiffOn ℝ 1 G (I ×ˢ univ) :=
    (Complex.imCLM.contDiff.comp_contDiffOn (hB.mul hconj)).div hK fun q _ => (hK0 q).ne'
  have hH : ContDiffOn ℝ 1 H (I ×ˢ univ) :=
    (Complex.imCLM.contDiff.comp_contDiffOn (hA.mul hconj)).div hK fun q _ => (hK0 q).ne'
  have heq : regularWinding v ε =ᶠ[𝓝 s] fun x => ∫ t in (0 : ℝ)..1, G (x, t) := by
    filter_upwards [hI.mem_nhds hs] with x hx
    simp only [regularWinding, G, K, W, eB x hx]
  refine ((hasDerivAt_circleIntegral hI hG hs).congr_of_eventuallyEq heq).congr_deriv ?_
  have key : ∀ t, fderiv ℝ G (s, t) (1, 0) =
      fderiv ℝ H (s, t) (0, 1) + windingDensity v ε s t := fun t => by
    have hat : (s, t) ∈ I ×ˢ (univ : Set ℝ) := mk_mem_prod hs (mem_univ t)
    have hsym : fderiv ℝ A (s, t) (0, 1) = fderiv ℝ B (s, t) (1, 0) := by
      have hd : DifferentiableAt ℝ (fderiv ℝ W) (s, t) :=
        ((hW2.fderiv_of_isOpen hO (m := 1) (by norm_num)).contDiffAt
          (hO.mem_nhds hat)).differentiableAt one_ne_zero
      simp only [A, B]
      rw [fderiv_clm_apply hd (differentiableAt_const _),
        fderiv_clm_apply hd (differentiableAt_const _)]
      simpa using (hW2.contDiffAt (hO.mem_nhds hat)).isSymmSndFDerivAt (by simp) (0, 1) (1, 0)
    have hWs : HasDerivAt (fun x => W (x, t)) (A (s, t)) s := hasDerivAt_band_fst hI hW1 hs t
    have hWt : HasDerivAt (fun x => W (s, x)) (B (s, t)) t := hasDerivAt_band_snd hI hW1 hs t
    have hBs := hasDerivAt_band_fst hI hB hs t
    have hAt := hasDerivAt_band_snd hI hA hs t
    rw [hsym] at hAt
    have hGs := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
      (hBs.fun_mul (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s hWs))).fun_div
      (hWs.norm_sq.add_const ε) (hK0 (s, t)).ne'
    have hHt := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      (hAt.fun_mul (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hWt))).fun_div
      (hWt.norm_sq.add_const ε) (hK0 (s, t)).ne'
    have e1 := (hasDerivAt_band_fst hI hG hs t).unique hGs
    have e2 := (hasDerivAt_band_snd hI hH hs t).unique hHt
    rw [e1, e2, windingDensity, eA s hs t, eB s hs t, show ‖v s t‖ = ‖W (s, t)‖ from rfl, ← add_div]
    have hsq : ‖W (s, t)‖ ^ 2 = (W (s, t)).re * (W (s, t)).re + (W (s, t)).im * (W (s, t)).im :=
      by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    refine congrArg₂ (· / ·) ?_ rfl
    simp only [Function.comp_apply, Complex.imCLM_apply, Complex.conjCLE_apply,
      ContinuousLinearEquiv.coe_coe, Complex.inner, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.conj_re, Complex.conj_im, hsq]
    ring
  have hzero : ∫ t in (0 : ℝ)..1, fderiv ℝ H (s, t) (0, 1) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_band_snd hI hH hs t)
      ((continuous_band_right (continuousOn_band_fderiv hI hH _) hs).intervalIntegrable _ _)]
    have e : timeDerivative v s 1 = timeDerivative v s 0 := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [hI.mem_nhds hs] with x hx
      simpa using hp x hx 0
    have e' : v s 1 = v s 0 := by simpa using hp s hs 0
    simp only [H, K, W, ← eA s hs, e, e', sub_self]
  have hint1 := (continuous_band_right (continuousOn_band_fderiv hI hG (1, 0)) hs).intervalIntegrable
    (μ := volume) 0 1
  have hint2 := (continuous_band_right (continuousOn_band_fderiv hI hH (0, 1)) hs).intervalIntegrable
    (μ := volume) 0 1
  have hdens : ∀ t, windingDensity v ε s t =
      fderiv ℝ G (s, t) (1, 0) - fderiv ℝ H (s, t) (0, 1) := fun t => by rw [key t]; ring
  simp only [hdens]
  rw [intervalIntegral.integral_sub hint1 hint2, hzero, sub_zero]

/-- The density is at least minus the part that tends to zero with `ε`. -/
theorem neg_le_windingDensity (hε : 0 < ε) {s t : ℝ} (h : ‖dbarField v s t‖ ≤ C * ‖v s t‖) :
    -(C ^ 2 / 2) * (ε * ‖v s t‖ ^ 2 / (‖v s t‖ ^ 2 + ε) ^ 2) ≤ windingDensity v ε s t := by
  have hC : Complex.normSq (dbarField v s t) ≤ C ^ 2 * ‖v s t‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hJ : -(Complex.normSq (dbarField v s t)) / 4 ≤
      (circleDerivative v s t * conj (timeDerivative v s t)).im := by
    simp only [dbarField, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg ((timeDerivative v s t).re + (circleDerivative v s t).im),
      sq_nonneg ((timeDerivative v s t).im - (circleDerivative v s t).re)]
  rw [windingDensity, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hC hε.le]

/-- On a disc the regularised winding is not negative. -/
theorem regularWinding_disc_nonneg {h : ℂ → ℂ} {ρ s : ℝ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 ρ)) (hε : 0 < ε)
    (hs : Real.exp (2 * Real.pi * s) < ρ) :
    0 ≤ regularWinding (fun s t => h (discPoint s t)) ε s := by
  set v : CylinderField := fun s t => h (discPoint s t)
  set I : Set ℝ := {x | Real.exp (2 * Real.pi * x) < ρ}
  have hI : IsOpen I := isOpen_lt (by fun_prop) continuous_const
  have hmem : ∀ x ∈ I, ∀ t, discPoint x t ∈ Metric.ball (0 : ℂ) ρ := fun x hx t => by
    rw [mem_ball_zero_iff, norm_discPoint]; exact hx
  have hv : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => v q.1 q.2) (I ×ˢ univ) :=
    ((hh.contDiffOn Metric.isOpen_ball).restrict_scalars ℝ).comp contDiff_discPoint.contDiffOn
      fun q hq => hmem q.1 hq.1 q.2
  have hp : ∀ x ∈ I, Function.Periodic (v x) 1 := fun x _ => (periodic_discPoint x).comp h
  have hda : ∀ x ∈ I, ∀ t, DifferentiableAt ℂ h (discPoint x t) := fun x hx t =>
    hh.differentiableAt (Metric.isOpen_ball.mem_nhds (hmem x hx t))
  have hle : ∀ x ≤ s, x ∈ I := fun x hx => lt_of_le_of_lt
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx Real.two_pi_pos.le)) hs
  have hmono : ∀ x ≤ s, regularWinding v ε x ≤ regularWinding v ε s := fun x hx => by
    have hsub : Icc x s ⊆ I := fun y hy => hle y hy.2
    refine monotoneOn_of_deriv_nonneg (convex_Icc x s)
      (fun y hy => (hasDerivAt_regularWinding hI hv hp hε (hsub hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hasDerivAt_regularWinding hI hv hp hε
        (hsub (interior_subset hy))).differentiableAt.differentiableWithinAt)
      (fun y hy => ?_) (left_mem_Icc.2 hx) (right_mem_Icc.2 hx) hx
    rw [(hasDerivAt_regularWinding hI hv hp hε (hsub (interior_subset hy))).deriv]
    refine intervalIntegral.integral_nonneg zero_le_one fun t _ => ?_
    have hz : ‖dbarField v y t‖ ≤ 0 * ‖v y t‖ := by
      rw [zero_mul, (dbarField_comp_discPoint (hda y (hsub (interior_subset hy)) t)).2.2, norm_zero]
    simpa using neg_le_windingDensity hε hz
  have hsub : Metric.closedBall (0 : ℂ) (Real.exp (2 * Real.pi * s)) ⊆ Metric.ball 0 ρ :=
    Metric.closedBall_subset_ball hs
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) _).exists_bound_of_continuousOn
    (((hh.deriv Metric.isOpen_ball).continuousOn.mono hsub).mul (hh.continuousOn.mono hsub).star)
  have hbound : ∀ x ≤ s, |regularWinding v ε x| ≤
      K * (2 * Real.pi) / ε * Real.exp (2 * Real.pi * x) := fun x hx => by
    have hb : ∀ t ∈ uIoc (0 : ℝ) 1,
        ‖(circleDerivative v x t * conj (v x t)).im / (‖v x t‖ ^ 2 + ε)‖ ≤
          K * (2 * Real.pi) / ε * Real.exp (2 * Real.pi * x) := fun t _ => by
      have hmemc : discPoint x t ∈ Metric.closedBall (0 : ℂ) (Real.exp (2 * Real.pi * s)) := by
        rw [mem_closedBall_zero_iff, norm_discPoint]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx Real.two_pi_pos.le)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ‖v x t‖ ^ 2 + ε)]
      refine (div_le_div₀ (by positivity) (Complex.abs_im_le_norm _) hε
        (le_add_of_nonneg_left (by positivity))).trans ?_
      rw [circleDerivative, (dbarField_comp_discPoint (hda x (hle x hx) t)).2.1.deriv]
      have e := hK _ hmemc
      simp only [norm_mul, RCLike.norm_conj, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.two_pi_pos.le, norm_discPoint] at e ⊢
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hε.le
      calc ‖deriv h (discPoint x t)‖ * (2 * Real.pi * Real.exp (2 * Real.pi * x)) * ‖v x t‖
          = ‖deriv h (discPoint x t)‖ * ‖v x t‖ * (2 * Real.pi * Real.exp (2 * Real.pi * x)) := by
            ring
        _ ≤ K * (2 * Real.pi * Real.exp (2 * Real.pi * x)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            simpa [v, norm_mul] using e
        _ = K * (2 * Real.pi) * Real.exp (2 * Real.pi * x) := by ring
    simpa [regularWinding] using intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hlim : Tendsto (fun x : ℝ => -(K * (2 * Real.pi) / ε * Real.exp (2 * Real.pi * x)))
      atBot (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot Real.two_pi_pos)).const_mul (K * (2 * Real.pi) / ε)).neg
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_le_atBot s] with x hx
  exact (neg_le.1 (neg_le.1 (abs_le.1 (hbound x hx)).1)).trans (hmono x hx)

/-- The integrand of the error is at most one quarter. -/
theorem error_le (hε : 0 < ε) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    0 ≤ ε * ρ / (ρ + ε) ^ 2 ∧ ε * ρ / (ρ + ε) ^ 2 ≤ 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (ρ - ε)]

/-- The integrand of the error tends to zero with `ε`. -/
theorem tendsto_error {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto (fun ε => ε * ρ / (ρ + ε) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  rcases hρ.eq_or_lt with rfl | h
  · simp
  · have : ContinuousAt (fun ε => ε * ρ / (ρ + ε) ^ 2) 0 :=
      (continuousAt_id.mul continuousAt_const).div ((continuousAt_const.add continuousAt_id).pow 2)
        (by simp [h.ne'])
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds

/-- A nearly holomorphic field whose winding starts non-negative winds non-negatively. -/
theorem winding_nonneg_of_nearlyHolomorphic {c s₀ s₁ : ℝ}
    (hv : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => v q.1 q.2) (Ioi c ×ˢ univ))
    (hp : ∀ s > c, Function.Periodic (v s) 1)
    (hC : ∀ s ∈ Icc s₀ s₁, ∀ t, ‖dbarField v s t‖ ≤ C * ‖v s t‖)
    (hc : c < s₀) (hs : s₀ ≤ s₁) (h₀ : ∀ ε > 0, 0 ≤ regularWinding v ε s₀)
    (h₁ : ∀ t, v s₁ t ≠ 0) : 0 ≤ winding (v s₁) := by
  have hsub : Icc s₀ s₁ ⊆ Ioi c := fun x hx => lt_of_lt_of_le hc hx.1
  have hv1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => v q.1 q.2) (Ioi c ×ˢ univ) :=
    hv.of_le (by exact_mod_cast le_top)
  let err : ℝ → ℝ × ℝ → ℝ := fun ε q => ε * ‖v q.1 q.2‖ ^ 2 / (‖v q.1 q.2‖ ^ 2 + ε) ^ 2
  have herr : ∀ ε > 0, ContDiffOn ℝ 1 (err ε) (Ioi c ×ˢ univ) := fun ε hε =>
    (contDiffOn_const.mul (hv1.norm_sq ℝ)).div (((hv1.norm_sq ℝ).add contDiffOn_const).pow 2)
      fun q _ => by positivity
  let e : ℝ → ℝ → ℝ := fun ε x => ∫ t in (0 : ℝ)..1, err ε (x, t)
  have hecont : ∀ ε > 0, ContinuousOn (e ε) (Icc s₀ s₁) := fun ε hε =>
    (continuousOn_circleIntegral isOpen_Ioi (herr ε hε)).mono hsub
  have hW : ∀ ε > 0, -(C ^ 2 / 2) * ∫ x in s₀..s₁, e ε x ≤ regularWinding v ε s₁ := fun ε hε => by
    have hd : ∀ x ∈ Icc s₀ s₁, HasDerivAt (regularWinding v ε)
        (∫ t in (0 : ℝ)..1, windingDensity v ε x t) x := fun x hx =>
      hasDerivAt_regularWinding isOpen_Ioi hv hp hε (hsub hx)
    let F : ℝ → ℝ := fun x => regularWinding v ε x + C ^ 2 / 2 * ∫ y in s₀..x, e ε y
    have hF : ∀ x ∈ Ioo s₀ s₁, HasDerivAt F
        ((∫ t in (0 : ℝ)..1, windingDensity v ε x t) + C ^ 2 / 2 * e ε x) x := fun x hx =>
      (hd x (Ioo_subset_Icc_self hx)).add ((intervalIntegral.integral_hasDerivAt_right
        ((hecont ε hε).mono (by
          rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le)).intervalIntegrable
        ((hecont ε hε).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x |>.filter_mono (by
          rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hx.1 hx.2)]))
        ((hecont ε hε).continuousAt (Icc_mem_nhds hx.1 hx.2))).const_mul _)
    have hFc : ContinuousOn F (Icc s₀ s₁) :=
      ContinuousOn.add (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval (by
          rw [uIcc_of_le hs]; exact (hecont ε hε).integrableOn_Icc) |>.mono (by rw [uIcc_of_le hs])))
    have hmono : F s₀ ≤ F s₁ := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ s₁) hFc
        (fun x hx => (hF x (by rwa [interior_Icc] at hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_) (left_mem_Icc.2 hs) (right_mem_Icc.2 hs) hs
      rw [interior_Icc] at hx
      rw [(hF x hx).deriv]
      have hxI := hsub (Ioo_subset_Icc_self hx)
      have i1 : IntervalIntegrable (fun t => windingDensity v ε x t) volume 0 1 := by
        have hA := continuousOn_band_fderiv isOpen_Ioi hv1 (1, 0)
        have hB := continuousOn_band_fderiv isOpen_Ioi hv1 (0, 1)
        have h1 := continuous_band_right hA hxI
        have h2 := continuous_band_right hB hxI
        have h3 := continuous_band_right hv1.continuousOn hxI
        have e1 : ∀ t, windingDensity v ε x t =
            2 * (fderiv ℝ (fun q : ℝ × ℝ => v q.1 q.2) (x, t) (0, 1) *
              conj (fderiv ℝ (fun q : ℝ × ℝ => v q.1 q.2) (x, t) (1, 0))).im * ε /
                (‖v x t‖ ^ 2 + ε) ^ 2 := fun t => by
          rw [windingDensity, timeDerivative, circleDerivative,
            (hasDerivAt_band_fst isOpen_Ioi hv1 hxI t).deriv,
            (hasDerivAt_band_snd isOpen_Ioi hv1 hxI t).deriv]
        simp only [e1]
        exact ((((Complex.continuous_im.comp (h2.mul (Complex.continuous_conj.comp h1))).const_mul
          2).mul continuous_const).div (((h3.norm.pow 2).add continuous_const).pow 2)
          fun t => (pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hε) 2).ne').intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun t => err ε (x, t)) volume 0 1 :=
        (continuous_band_right (herr ε hε).continuousOn hxI).intervalIntegrable _ _
      rw [show C ^ 2 / 2 * e ε x = ∫ t in (0 : ℝ)..1, C ^ 2 / 2 * err ε (x, t) from
        (intervalIntegral.integral_const_mul _ _).symm,
        ← intervalIntegral.integral_add i1 (i2.const_mul _)]
      refine intervalIntegral.integral_nonneg zero_le_one fun t _ => ?_
      linarith [neg_le_windingDensity hε (hC x (Ioo_subset_Icc_self hx) t)]
    simp only [F, intervalIntegral.integral_same, mul_zero, add_zero] at hmono
    linarith [h₀ ε hε]
  have he : Tendsto (fun ε => ∫ x in s₀..s₁, e ε x) (𝓝[>] 0) (𝓝 0) := by
    suffices h : Tendsto (fun ε => ∫ x in s₀..s₁, e ε x) (𝓝[>] 0) (𝓝 (∫ _x in s₀..s₁, (0 : ℝ))) by
      simpa using h
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1 / 4)
      ?_ ?_ intervalIntegrable_const (Eventually.of_forall fun x hx => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine ((hecont ε hε).mono ?_).aestronglyMeasurable measurableSet_uIoc
      rw [uIoc_of_le hs]; exact Ioc_subset_Icc_self
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun x _ => ?_
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := 1 / 4) (f := fun t => err ε (x, t)) fun t _ => by
          obtain ⟨h1, h2⟩ := error_le hε (‖v x t‖ ^ 2) (by positivity)
          simp only [err]
          rwa [Real.norm_of_nonneg h1]
      simpa [e] using h
    · suffices h : Tendsto (fun ε => e ε x) (𝓝[>] 0) (𝓝 (∫ _t in (0 : ℝ)..1, (0 : ℝ))) by
        simpa using h
      have hxI : x ∈ Ioi c := by
        rw [uIoc_of_le hs] at hx; exact hsub (Ioc_subset_Icc_self hx)
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1 / 4)
        ?_ ?_ intervalIntegrable_const
        (Eventually.of_forall fun t _ => tendsto_error (by positivity))
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact (continuous_band_right (herr ε hε).continuousOn hxI).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        refine Eventually.of_forall fun t _ => ?_
        obtain ⟨h1, h2⟩ := error_le hε (‖v x t‖ ^ 2) (by positivity)
        simp only [err]
        rwa [Real.norm_of_nonneg h1]
  have hxI : s₁ ∈ Ioi c := hsub (right_mem_Icc.2 hs)
  have hlim : Tendsto (fun ε => regularWinding v ε s₁) (𝓝[>] 0) (𝓝 (winding (v s₁))) := by
    have hN : Continuous fun t => (circleDerivative v s₁ t * conj (v s₁ t)).im := by
      simp only [circleDerivative, (hasDerivAt_band_snd isOpen_Ioi hv1 hxI _).deriv]
      exact Complex.continuous_im.comp ((continuous_band_right
        (continuousOn_band_fderiv isOpen_Ioi hv1 _) hxI).mul
        (Complex.continuous_conj.comp (continuous_band_right hv1.continuousOn hxI)))
    have hn : Continuous fun t => ‖v s₁ t‖ ^ 2 :=
      (continuous_band_right hv1.continuousOn hxI).norm.pow 2
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t => |(circleDerivative v s₁ t * conj (v s₁ t)).im| / ‖v s₁ t‖ ^ 2) ?_ ?_
      ((hN.abs.div hn fun t => pow_ne_zero 2 (norm_ne_zero_iff.2 (h₁ t))).intervalIntegrable _ _)
      (Eventually.of_forall fun t _ => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hN.div (hn.add continuous_const) fun t =>
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (mem_Ioi.1 hε)).ne').aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun t _ => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mem_Ioi.1 hε))]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos (norm_pos_iff.2 (h₁ t)) 2)
        (le_add_of_nonneg_right (le_of_lt hε))
    · have : ContinuousAt (fun ε : ℝ => (circleDerivative v s₁ t * conj (v s₁ t)).im /
          (‖v s₁ t‖ ^ 2 + ε)) 0 :=
        continuousAt_const.div (continuousAt_const.add continuousAt_id)
          (by simpa using h₁ t)
      convert this.tendsto.mono_left nhdsWithin_le_nhds using 2
      rw [add_zero, circleDerivative, ← Complex.normSq_eq_norm_sq, Complex.div_im,
        Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
  refine le_of_tendsto_of_tendsto ?_ hlim (f := fun ε => -(C ^ 2 / 2) * ∫ x in s₀..s₁, e ε x) ?_
  · simpa using he.const_mul (-(C ^ 2 / 2))
  · filter_upwards [self_mem_nhdsWithin] with ε hε using hW ε hε

/-- The winding of a quotient. -/
theorem winding_div {η p : ℝ → ℂ} (hη : ContDiff ℝ 1 η) (hp : ContDiff ℝ 1 p)
    (h : ∀ t, η t ≠ 0) (h' : ∀ t, p t ≠ 0) :
    winding (fun t => η t / p t) = winding η - winding p := by
  have key : ∀ t, deriv (fun t => η t / p t) t / (η t / p t) = deriv η t / η t - deriv p t / p t :=
    fun t => by
    rw [deriv_fun_div (hη.differentiable one_ne_zero t) (hp.differentiable one_ne_zero t) (h' t)]
    field_simp [h t, h' t]
  have hc : ∀ {f : ℝ → ℂ}, ContDiff ℝ 1 f → (∀ t, f t ≠ 0) →
      IntervalIntegrable (fun t => (deriv f t / f t).im) volume 0 1 := fun hf hne =>
    (Complex.continuous_im.comp ((hf.continuous_deriv le_rfl).div hf.continuous
      hne)).intervalIntegrable _ _
  simp only [winding, key, Complex.sub_im]
  exact intervalIntegral.integral_sub (hc hη h) (hc hp h')

/-- Far to the right a solution of degree `m` times `N` linear factors winds like degree
`m + N`. -/
theorem tendsto_winding_leftMode_mul {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (m : ℤ) {N : ℕ}
    (z : Fin N → ℂ) :
    Tendsto (fun s => winding fun t => leftMode σ m s t * ∏ j, (discPoint s t - z j)) atTop
      (𝓝 (2 * Real.pi * (m + N))) := by
  have hex : ∀ᶠ s in atTop, ∀ j, 2 * ‖z j‖ + 1 ≤ Real.exp (2 * Real.pi * s) :=
    eventually_all.2 fun j => (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop Real.two_pi_pos)).eventually_ge_atTop _
  have hsub : ∀ {s : ℝ}, (∀ j, 2 * ‖z j‖ + 1 ≤ Real.exp (2 * Real.pi * s)) → ∀ j t,
      discPoint s t - z j ≠ 0 ∧ ‖discPoint s t / (discPoint s t - z j)‖ ≤ 2 := by
    intro s hs j t
    have h1 : Real.exp (2 * Real.pi * s) / 2 ≤ ‖discPoint s t - z j‖ := by
      have := norm_sub_norm_le (discPoint s t) (z j)
      rw [norm_discPoint] at this
      linarith [hs j, norm_nonneg (z j)]
    have h2 : 0 < Real.exp (2 * Real.pi * s) / 2 := half_pos (Real.exp_pos _)
    refine ⟨fun h0 => by rw [h0, norm_zero] at h1; linarith, ?_⟩
    rw [norm_div, norm_discPoint, div_le_iff₀ (h2.trans_le h1)]
    linarith
  let g : ℝ → ℝ → ℝ := fun s t => (σ t + (2 * Real.pi * m - mean σ)) +
    ∑ j, 2 * Real.pi * (discPoint s t / (discPoint s t - z j)).re
  have hw : ∀ᶠ s in atTop, (winding fun t => leftMode σ m s t * ∏ j, (discPoint s t - z j)) =
      ∫ t in (0 : ℝ)..1, g s t := by
    filter_upwards [hex] with s hs
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hd : ∀ j, HasDerivAt (fun t => discPoint s t - z j)
        ((2 * Real.pi : ℝ) * Complex.I * discPoint s t) t := fun j =>
      (hasDerivAt_discPoint_snd s t).sub_const (z j)
    have hl := hasDerivAt_leftMode_snd hσ.continuous m s t
    show (deriv (fun t => leftMode σ m s t * ∏ j, (discPoint s t - z j)) t /
      (leftMode σ m s t * ∏ j, (discPoint s t - z j))).im = g s t
    rw [← logDeriv_apply, logDeriv_mul t (leftMode_ne_zero σ m s t)
      (Finset.prod_ne_zero_iff.2 fun j _ => (hsub hs j t).1) hl.differentiableAt
      (DifferentiableAt.fun_finsetProd fun j _ => (hd j).differentiableAt),
      logDeriv_apply, hl.deriv, mul_div_cancel_right₀ _ (leftMode_ne_zero σ m s t),
      logDeriv_prod (fun j _ => (hsub hs j t).1) fun j _ => (hd j).differentiableAt,
      Complex.add_im, Complex.im_sum]
    simp only [g, logDeriv_apply, (hd _).deriv]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_div_assoc, mul_assoc, Complex.im_ofReal_mul, Complex.I_mul_im]
  refine (Tendsto.congr' (hw.mono fun s hs => hs.symm)) ?_
  have hval : ∫ t in (0 : ℝ)..1, (σ t + (2 * Real.pi * m - mean σ)) + 2 * Real.pi * N =
      2 * Real.pi * (m + N) := by
    have hi : IntervalIntegrable σ volume 0 1 := hσ.continuous.intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi.add intervalIntegrable_const) intervalIntegrable_const,
      intervalIntegral.integral_add hi intervalIntegrable_const]
    simp [mean]
    ring
  rw [← hval]
  obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (hσ.continuous.add continuous_const (f := σ)
      (g := fun _ => 2 * Real.pi * m - mean σ)).continuousOn
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => S + ∑ _j : Fin N, 2 * Real.pi * 2) ?_ ?_ intervalIntegrable_const
    (Eventually.of_forall fun t _ => ?_)
  · filter_upwards [hex] with s hs
    refine ((hσ.continuous.add continuous_const).add (continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (Complex.continuous_re.comp ((contDiff_discPoint (n := 0)).continuous.comp
        (Continuous.prodMk_right s) |>.div (((contDiff_discPoint (n := 0)).continuous.comp
          (Continuous.prodMk_right s)).sub continuous_const) fun t => (hsub hs j t).1))))).aestronglyMeasurable
  · filter_upwards [hex] with s hs
    refine Eventually.of_forall fun t ht => (norm_add_le _ _).trans (add_le_add (hS t ?_)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
    · rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hsub hs j t).2)
        Real.two_pi_pos.le
  · refine tendsto_const_nhds.add ?_
    rw [show 2 * Real.pi * (N : ℝ) = ∑ _j : Fin N, 2 * Real.pi * 1 by simp; ring]
    refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
    have h0 : Tendsto (fun s => z j / discPoint s t) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun s => le_of_eq ?_) (a := fun s => ‖z j‖ *
        (Real.exp (2 * Real.pi * s))⁻¹) ?_
      · rw [norm_div, norm_discPoint, div_eq_mul_inv]
      · simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp
          (tendsto_id.const_mul_atTop Real.two_pi_pos))).const_mul ‖z j‖
    have h1 : Tendsto (fun s => (1 - z j / discPoint s t)⁻¹) atTop (𝓝 1) := by
      simpa using (h0.const_sub 1).inv₀ (by simp)
    refine ((Complex.continuous_re.tendsto 1).comp (h1.congr fun s => ?_)).trans (by simp)
    rw [← inv_div (discPoint s t - z j), sub_div, div_self (discPoint_ne_zero s t)]

end GaugeAnalysis

end
