/-
Maps to the unit circle which tend to one on cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.CylinderSections
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.FunctionLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.GaugeGroup
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.CircleProduct

/-!
# Maps to the unit circle which tend to one

A function `q` on a four-manifold with cylindrical ends which has length one far out tends to one if
its form is bounded and in `L²` and if, on the slices, so is the product of `‖q - 1‖` with functions
which are not zero on any component.  Then there are gauge transformations which are equal to `q`
far out, are near one, and have a small form in `L⁴`.

## Main results

* `FurtherProofs.MonopoleKnot.tendsto_sub_one_of_potential`: the limits.
* `FurtherProofs.MonopoleKnot.exists_boundedGaugeGroup_eq`: the gauge transformations.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (stepCutoff contDiff_stepCutoff stepCutoff_eq_one stepCutoff_eq_zero)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → T.End (𝓡 3)}
  {q : M → ℂ} {R C : ℝ}

/-- The distance of a point of the unit circle from one. -/
private theorem norm_sub_one_sq {z : ℂ} (hz : ‖z‖ = 1) : ‖z - 1‖ ^ 2 = 2 * |(z - 1).re| := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [← one_pow 2, ← hz, Complex.sq_norm, Complex.normSq_apply]
    ring
  have h2 : z.re ≤ 1 := by nlinarith
  rw [Complex.sub_re, Complex.one_re, abs_of_nonpos (by linarith), Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- The length of the derivative of a map to the unit circle. -/
private theorem norm_gradient_eq {x : M} (hq : MDifferentiableAt I 𝓘(ℝ, ℂ) q x)
    (h1 : ∀ᶠ y in 𝓝 x, ‖q y‖ = 1) :
    ‖(MetricBundle.trivial T ℂ).gradient q x‖ = ‖gaugeForm T q x‖ := by
  have h2 : (MetricBundle.trivial T ℂ).gradient q x =
      mapForm 4 ((LinearMap.lsmul ℝ ℂ).flip (Complex.I * q x)) (gaugeForm T q x) :=
    PiLp.ext fun i =>
      (MetricBundle.deriv_trivial i q x).trans (frameDeriv_eq_gaugeForm_smul hq h1 i)
  rw [h2, norm_mapForm zero_le_one fun r => ?_, mul_one]
  rw [LinearMap.flip_apply, LinearMap.lsmul_apply, norm_smul, norm_mul, Complex.norm_I,
    h1.self_of_nhds, one_mul]

/-- **Maps to the unit circle** which tend to one. -/
theorem tendsto_sub_one_of_potential (h : IsEndSystem τ Φ) {ℓ : ∀ k, (Φ k).Slice → ℝ}
    (hℓ : ∀ k, Continuous (ℓ k))
    (h0 : ∀ k, ∀ U : Set (Φ k).Slice, IsClopen U → U.Nonempty → ∃ y ∈ U, ℓ k y ≠ 0)
    (hq : ContMDiff I 𝓘(ℝ, ℂ) ∞ q) (hR : 0 ≤ R) (hq1 : ∀ x, R < τ x → ‖q x‖ = 1) {p : M → ℝ}
    (hp : MemLp p 2 T.volume) (hC : ∀ x, p x ≤ C)
    (h1 : ∀ x, R < τ x → ‖gaugeForm T q x‖ ≤ p x)
    (h2 : ∀ k t y, R < (Φ k).sign * t →
      |ℓ k y| * ‖q ((Φ k).map (t, y)) - 1‖ ≤ p ((Φ k).map (t, y))) :
    Tendsto (fun x => q x - 1) (cocompact M) (𝓝 0) ∧
      MemLp (fun x => q x - 1) 4 (T.volume.restrict {x | R < τ x}) := by
  have hq' : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => q x - 1 := hq.sub contMDiff_const
  have hf : ContMDiff I 𝓘(ℝ) ∞ fun x => (q x - 1).re :=
    Complex.reCLM.contDiff.comp_contMDiff hq'
  have hO {x : M} (hx : R < τ x) : ∀ᶠ y in 𝓝 x, ‖q y‖ = 1 := by
    filter_upwards [(isOpen_lt continuous_const h.contMDiff.continuous).mem_nhds hx] with y hy
      using hq1 y hy
  have h3 (x : M) (hx : R < τ x) :
      ‖(MetricBundle.trivial T ℝ).gradient (fun x => (q x - 1).re) x‖ ≤ p x := by
    have hL : IsParallel (MetricBundle.trivial T ℂ) (MetricBundle.trivial T ℝ) Complex.reLm :=
      ⟨fun _ _ => rfl, fun _ _ _ => Complex.zero_re⟩
    have h4 := congrFun (MetricBundle.gradient_map hL (MetricBundle.isSmooth_trivial.2 hq')) x
    rw [gradient_sub_one (hq.mdifferentiable (by simp))] at h4
    refine (congrArg norm h4).trans_le ((MetricBundle.norm_mapForm_le_mul zero_le_one (fun z => by
      rw [one_mul]
      exact Complex.abs_re_le_norm z) _).trans ?_)
    rw [one_mul, norm_gradient_eq (hq.mdifferentiableAt (by simp)) (hO hx)]
    exact h1 x hx
  have hb (x : M) (hx : R < τ x) : ‖q x - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [hq1 x hx, norm_one, one_add_one_eq_two])
  have h4 := h.memLp_of_potential hℓ h0 hf hR hp h3 fun k t y ht => by
    refine le_trans ?_ (h2 k t y ht)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
  have h5 := h.tendsto_cocompact_of_norm_gradient_le (C := max 2 C) hf h4 fun x hx =>
    ⟨((Complex.abs_re_le_norm _).trans (hb x hx)).trans (le_max_left _ _),
      (h3 x hx).trans ((hC x).trans (le_max_right _ _))⟩
  have h6 (x : M) (hx : R < τ x) : ‖q x - 1‖ ^ 2 = 2 * |(q x - 1).re| := norm_sub_one_sq (hq1 x hx)
  constructor
  · have h7 : Tendsto (fun x => √(2 * |(q x - 1).re|)) (cocompact M) (𝓝 0) := by
      have h8 := (Real.continuous_sqrt.tendsto _).comp (h5.abs.const_mul 2)
      rwa [abs_zero, mul_zero, Real.sqrt_zero] at h8
    refine tendsto_zero_iff_norm_tendsto_zero.2 (h7.congr' ?_)
    filter_upwards [(h.isCompact_le R).compl_mem_cocompact] with x hx
    rw [← h6 x (not_le.1 hx), Real.sqrt_sq (norm_nonneg _)]
  · have h7 : (4 / 2 : ℝ≥0∞) = 2 := by
      rw [eq_comm, ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top]
      norm_num
    refine (memLp_norm_rpow_iff hq'.continuous.aestronglyMeasurable two_ne_zero
      ENNReal.ofNat_ne_top).1 ?_
    rw [h7]
    refine (h4.norm.const_mul 2).ae_eq ?_
    filter_upwards [ae_restrict_mem
      (isOpen_lt continuous_const h.contMDiff.continuous).measurableSet] with x hx
    rw [ENNReal.toReal_ofNat, Real.rpow_two, h6 x hx]
    rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- **Functions near one** as gauge transformations times positive functions. -/
private theorem exists_boundedGaugeGroup_of_near {P : M → ℂ} (hP : ContMDiff I 𝓘(ℝ, ℂ) ∞ P)
    (h1 : ∀ x, ‖P x - 1‖ ≤ 1 / 2) (hC : ∀ x, ‖(MetricBundle.trivial T ℂ).gradient P x‖ ≤ C) :
    ∃ g : boundedGaugeGroup T, ∀ x, (g.1 x : ℂ) = ‖P x‖⁻¹ • P x ∧
      ‖gaugeForm T (fun y => (g.1 y : ℂ)) x‖ ≤ 2 * ‖(MetricBundle.trivial T ℂ).gradient P x‖ := by
  have h2 (x : M) : 1 / 2 ≤ ‖P x‖ := by
    have h3 := norm_sub_norm_le (1 : ℂ) (P x)
    rw [norm_one, norm_sub_rev] at h3
    linarith [h1 x]
  have h0 (x : M) : P x ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le (h2 x))
  set ρ : M → ℝ := fun x => ‖P x‖⁻¹
  have hρ : ContMDiff I 𝓘(ℝ) ∞ ρ := fun x =>
    ((contDiffAt_norm ℝ (h0 x)).inv (norm_ne_zero_iff.2 (h0 x))).comp_contMDiffAt (hP x)
  have hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => ρ x • P x := hρ.smul hP
  have hg1 (x : M) : ‖ρ x • P x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 x))]
  have hA (x : M) : ‖gaugeForm T (fun y => ρ y • P y) x‖ ≤
      2 * ‖(MetricBundle.trivial T ℂ).gradient P x‖ := by
    have h3 : gaugeForm T (fun y => ρ y • P y) x =
        mapForm 4 (Complex.imLm ∘ₗ LinearMap.mulLeft ℝ (P x)⁻¹)
          ((MetricBundle.trivial T ℂ).gradient P x) := by
      refine PiLp.ext fun i => ?_
      have h4 := MetricBundle.deriv_smul (F := MetricBundle.trivial T ℂ) (i := i)
        (hρ.mdifferentiableAt (x := x) (by simp))
        (MetricBundle.isDiffAt_trivial.2 (hP.mdifferentiableAt (by simp)))
      rw [MetricBundle.deriv_trivial, MetricBundle.deriv_trivial] at h4
      show ((ρ x • P x)⁻¹ * frameDeriv T.frame i (fun y => ρ y • P y) x).im =
        ((P x)⁻¹ * (MetricBundle.trivial T ℂ).deriv i P x).im
      have h5 : (ρ x : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 (h0 x)))
      have h6 : (ρ x • P x)⁻¹ * frameDeriv T.frame i (fun y => ρ y • P y) x =
          ((ρ x)⁻¹ * frameDeriv T.frame i ρ x : ℝ) + (P x)⁻¹ * frameDeriv T.frame i P x := by
        rw [h4, Complex.real_smul, Complex.real_smul, Complex.real_smul]
        push_cast
        field_simp [h0 x]
      rw [h6, Complex.add_im, Complex.ofReal_im, zero_add, MetricBundle.deriv_trivial]
    rw [h3]
    refine MetricBundle.norm_mapForm_le_mul zero_le_two (fun z => ?_) _
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [LinearMap.mulLeft_apply, norm_mul, norm_inv]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
    exact inv_le_of_inv_le₀ two_pos ((one_div 2).symm.trans_le (h2 x))
  exact ⟨⟨fun x => ⟨ρ x • P x, mem_sphere_zero_iff_norm.2 (hg1 x)⟩, hg, 2 * C, fun x =>
    (hA x).trans (mul_le_mul_of_nonneg_left (hC x) zero_le_two)⟩, fun x => ⟨rfl, hA x⟩⟩

omit [Finite κ] in
/-- **Cutting off** a map to the unit circle which tends to one. -/
theorem exists_boundedGaugeGroup_eq (h : IsEndSystem τ Φ) (hq : ContMDiff I 𝓘(ℝ, ℂ) ∞ q)
    (hq1 : ∀ x, R < τ x → ‖q x‖ = 1) (hlim : Tendsto (fun x => q x - 1) (cocompact M) (𝓝 0))
    (h4 : MemLp (fun x => q x - 1) 4 (T.volume.restrict {x | R < τ x})) {p : M → ℝ}
    (hp : MemLp p 4 T.volume) (hC : ∀ x, p x ≤ C) (h1 : ∀ x, R < τ x → ‖gaugeForm T q x‖ ≤ p x)
    {δ : ℝ≥0} (hδ : 0 < δ) : ∃ g : boundedGaugeGroup T,
      (∃ r, ∀ x, r < τ x → (g.1 x : ℂ) = q x) ∧ (∀ x, ‖(g.1 x : ℂ) - 1‖ ≤ δ) ∧
        eLpNorm (gaugeForm T fun x => (g.1 x : ℂ)) 4 T.volume ≤ δ := by
  set F := MetricBundle.trivial T ℂ
  have hq' : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => q x - 1 := hq.sub contMDiff_const
  have hm : MeasurableSet {x | R < τ x} :=
    (isOpen_lt continuous_const h.contMDiff.continuous).measurableSet
  obtain ⟨D, hD0, hD⟩ := PropertyP.exists_bound_deriv_stepCutoff
  obtain ⟨B, hB⟩ := h.isExhaustion.exists_bound
  -- the size of the map far out
  set K : ℝ := √(4 : ℕ) * (D * |B|)
  have hK : 0 ≤ K := by positivity
  set f : M → ℝ := {x | R < τ x}.indicator fun x => K * ‖q x - 1‖ + p x
  have hf : MemLp f 4 T.volume :=
    (memLp_indicator_iff_restrict hm).2 ((h4.norm.const_mul K).add (hp.restrict _))
  have hfx {x : M} (hx : R < τ x) : f x = K * ‖q x - 1‖ + p x :=
    indicator_of_mem (s := {x | R < τ x}) hx _
  have hgr {x : M} (hx : R < τ x) : ‖F.gradient q x‖ ≤ p x := by
    refine (norm_gradient_eq (hq.mdifferentiableAt (by simp)) ?_).trans_le (h1 x hx)
    filter_upwards [(isOpen_lt continuous_const h.contMDiff.continuous).mem_nhds hx] with y hy
      using hq1 y hy
  have hδ' : (0 : ℝ) < min (δ / 2 : ℝ) (1 / 2) :=
    lt_min (half_pos (NNReal.coe_pos.2 hδ)) one_half_pos
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, ∀ x, r₀ < τ x → ‖q x - 1‖ ≤ min (δ / 2 : ℝ) (1 / 2) := by
    obtain ⟨L, hL, hLq⟩ := mem_cocompact.1 (Metric.tendsto_nhds.1 hlim _ hδ')
    obtain ⟨r₀, hr₀⟩ := hL.bddAbove_image h.contMDiff.continuous.continuousOn
    refine ⟨r₀, fun x hx => ?_⟩
    have h2 : dist (q x - 1) 0 < min (δ / 2 : ℝ) (1 / 2) :=
      hLq fun hxL => hx.not_ge (hr₀ (mem_image_of_mem τ hxL))
    exact (dist_zero_right (q x - 1) ▸ h2).le
  obtain ⟨r, ⟨hr, hrR⟩, hr0⟩ := (((PropertyP.tendsto_eLpNorm_indicator_le
    h.contMDiff.continuous.measurable (by simp) (by simp) hf).eventually_le_const
      (ENNReal.coe_pos.2 (half_pos hδ))).and (eventually_gt_atTop R)).and
        (eventually_gt_atTop r₀) |>.exists
  set θ : M → ℝ := fun x => 1 - stepCutoff r (τ x)
  have hθ : ContMDiff I 𝓘(ℝ) ∞ θ :=
    contMDiff_const.sub ((contDiff_stepCutoff r).contMDiff.comp h.contMDiff)
  set P : M → ℂ := fun x => 1 + θ x • (q x - 1)
  have hP : ContMDiff I 𝓘(ℝ, ℂ) ∞ P := contMDiff_const.add (hθ.smul hq')
  have hθ1 (x : M) : ‖θ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.2 (PropertyP.stepCutoff_le_one _ _))]
    exact sub_le_self _ (PropertyP.stepCutoff_nonneg _ _)
  have hP1 (x : M) : ‖P x - 1‖ ≤ min (δ / 2 : ℝ) (1 / 2) := by
    rw [add_sub_cancel_left, norm_smul]
    rcases le_or_gt (τ x) r with hx | hx
    · have h2 : θ x = 0 := sub_eq_zero.2 (stepCutoff_eq_one hx).symm
      rw [h2, norm_zero, zero_mul]
      exact hδ'.le
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hθ1 x)).trans (hr₀ x (hr0.trans hx))
  have hPg (x : M) : ‖F.gradient P x‖ ≤ {x | r ≤ τ x}.indicator f x := by
    have h2 : F.gradient P x = θ x • F.gradient q x + T.tensorDeriv ℂ θ x (q x - 1) := by
      have h3 : (fun x => P x - 1) = fun x => θ x • (q x - 1) := funext fun x =>
        add_sub_cancel_left _ _
      rw [← gradient_sub_one (hP.mdifferentiable (by simp)), h3, MetricBundle.gradient_smul
        (hθ.mdifferentiableAt (by simp)) (MetricBundle.isDiffAt_trivial.2
          (hq'.mdifferentiableAt (by simp))), gradient_sub_one (hq.mdifferentiable (by simp))]
    have h3 {c : ℝ} (hc : 0 ≤ c) (h3 : |deriv (stepCutoff r) (τ x)| ≤ c) (i : Fin 4) :
        |frameDeriv T.frame i θ x| ≤ c * |B| := by
      have h4 := h.isExhaustion.frameDeriv_comp (ψ := fun t => 1 - stepCutoff r t)
        ((differentiable_const 1).sub ((contDiff_stepCutoff r).differentiable (by simp))) x i
      rw [deriv_const_sub, neg_mul] at h4
      rw [h4, abs_neg, abs_mul]
      exact mul_le_mul h3 ((hB x i).trans (le_abs_self B)) (abs_nonneg _) hc
    rw [h2]
    rcases lt_or_ge (τ x) r with hx | hx
    · have h5 : deriv (stepCutoff r) (τ x) = 0 :=
        PropertyP.deriv_stepCutoff_eq_zero fun h => hx.not_ge h.1
      have h6 : θ x = 0 := sub_eq_zero.2 (stepCutoff_eq_one hx.le).symm
      have h7 := T.norm_tensorDeriv_le (V := ℂ) (by simp) (h3 le_rfl (by simp [h5]))
      rw [zero_mul, mul_zero, norm_le_zero_iff] at h7
      rw [h6, h7, zero_smul, zero_apply, add_zero, norm_zero,
        indicator_of_notMem (s := {x | r ≤ τ x}) hx.not_ge]
    · have h5 := T.norm_tensorDeriv_le (V := ℂ) (by positivity) (h3 hD0 (hD r _))
      have h6 : R < τ x := hrR.trans_le hx
      rw [indicator_of_mem (s := {x | r ≤ τ x}) hx, hfx h6, add_comm]
      refine (norm_add_le _ _).trans (add_le_add ((T.tensorDeriv ℂ θ x).le_of_opNorm_le h5 _) ?_)
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hθ1 x)).trans (hgr h6)
  obtain ⟨g, hg⟩ := exists_boundedGaugeGroup_of_near (C := max 0 (K + C)) hP
    (fun x => (hP1 x).trans (min_le_right _ _)) fun x => (hPg x).trans (by
      by_cases hx : r ≤ τ x
      · rw [indicator_of_mem (s := {x | r ≤ τ x}) hx, hfx (hrR.trans_le hx)]
        exact (add_le_add (mul_le_of_le_one_right hK ((hr₀ x (hr0.trans_le hx)).trans
          ((min_le_right _ _).trans one_half_lt_one.le))) (hC x)).trans (le_max_right _ _)
      · rw [indicator_of_notMem (s := {x | r ≤ τ x}) hx]
        exact le_max_left _ _)
  refine ⟨g, ⟨r + 1, fun x hx => ?_⟩, fun x => ?_, ?_⟩
  · have h2 : P x = q x := by
      show 1 + (1 - stepCutoff r (τ x)) • (q x - 1) = q x
      rw [stepCutoff_eq_zero hx.le, sub_zero, one_smul, add_sub_cancel]
    rw [(hg x).1, h2, hq1 x (by linarith), inv_one, one_smul]
  · have h2 : ‖‖P x‖⁻¹ • P x - P x‖ ≤ ‖P x - 1‖ := by
      have h3 : ‖P x‖⁻¹ • P x - P x = (1 - ‖P x‖) • (‖P x‖⁻¹ • P x) := by
        have h4 : ‖P x‖ ≠ 0 := fun h4 => by
          have h5 := hP1 x
          rw [norm_eq_zero.1 h4, zero_sub, norm_neg, norm_one] at h5
          linarith [min_le_right (δ / 2 : ℝ) (1 / 2)]
        rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ h4, one_smul]
      rw [h3, norm_smul, ← (hg x).1, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        ← norm_one (α := ℂ), norm_sub_rev (P x)]
      exact abs_norm_sub_norm_le _ _
    rw [(hg x).1]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P x) _).trans ((add_le_add (h2.trans (hP1 x))
      (hP1 x)).trans ?_)
    linarith [min_le_left (δ / 2 : ℝ) (1 / 2)]
  · refine (eLpNorm_mono_real fun x => (hg x).2.trans
      (mul_le_mul_of_nonneg_left (hPg x) zero_le_two)).trans ?_
    refine (eLpNorm_const_smul (2 : ℝ) ({x | r ≤ τ x}.indicator f) 4 T.volume).trans_le
      ((mul_le_mul_right hr _).trans_eq ?_)
    rw [enorm_eq_nnnorm, Real.nnnorm_ofNat, ← ENNReal.coe_mul, mul_div_cancel₀ _ two_ne_zero]

end FurtherProofs.MonopoleKnot
