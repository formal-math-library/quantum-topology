/-
Gauge transformations between two forms close to a connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Coclosed
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Unique

/-!
# Uniqueness in slices of gauge transformations

Let the gauge transformation `u` carry `A + a` to `A + b`.  Up to terms with the factor `im u`, the
difference `b - a` is the covariant derivative of `re u • im u`.  If the covariant derivative
controls the imaginary sections, then `im u` is small with `a` and `b`.  So a coclosed form is
almost orthogonal to `b - a`, and if `a` and `b` are coclosed and small, they are equal.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.slice_estimates`: the difference at a point.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_abs_integral_inner_sub_le`: differences on
  one orbit are almost orthogonal to coclosed forms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.eq_of_isGaugeEquivalent`: uniqueness.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A a b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]} {x : M}

/-- The derivatives of a section which carries `A + a` to `A + b`. -/
theorem covForm_of_gaugeTransform (h0 : u x ≠ 0) (h : F.gaugeTransform u (A + a) x = A x + b x)
    (i : Fin n) : F.covForm A u x i = u x * b x i - a x i * u x := by
  have h1 : (u x)⁻¹ * ((A x i + a x i) * u x + F.deriv i u x) = A x i + b x i := by
    refine Eq.trans ?_ (congrArg (fun v => v i) h)
    rw [gaugeTransform_apply, mul_add, mul_assoc]
    rfl
  rw [inv_mul_eq_iff_eq_mul₀ h0] at h1
  rw [covForm_apply, Ring.lie_def, eq_sub_of_add_eq' h1]
  noncomm_ring

/-- The covariant derivative of the imaginary part. -/
theorem covForm_im (hu : F.IsDiffAt u x) (i : Fin n) :
    F.covForm A (fun y => (u y).im) x i = (F.covForm A u x i).im := by
  have h1 : F.deriv i (fun y => (u y).im) x = (F.deriv i u x).im := F.isParallel_im.deriv hu i
  have h2 : ⁅A x i, (u x).im⁆ = ⁅A x i, u x⁆.im := by
    ext <;> simp [Ring.lie_def] <;> ring
  rw [covForm_apply, covForm_apply, h1, h2, Quaternion.im_add]

/-- **The difference of two forms on one orbit, at a point.**  Let `u` carry `A + a` to `A + b`.  Up
to terms with the factor `im u`, the difference `b - a` is the derivative of `re u • im u`, and its
product with this derivative is the square of the derivative of `im u`. -/
theorem slice_estimates (hu : F.IsDiffAt u x) (h1 : ‖u x‖ = 1) (ha : ∀ i, (a x i).re = 0)
    (hb : ∀ i, (b x i).re = 0) (h : F.gaugeTransform u (A + a) x = A x + b x) :
    ‖b x - a x - F.covForm A (fun y => (u y).re • (u y).im) x‖ ≤
        3 * (‖(u x).im‖ * (‖a x‖ + ‖b x‖)) ∧
      ‖F.covForm A (fun y => (u y).im) x‖ ^ 2 ≤
        ⟪F.covForm A (fun y => (u y).re • (u y).im) x, b x - a x⟫ +
          (‖(u x).im‖ * (‖a x‖ + ‖b x‖)) ^ 2 +
          ‖F.covForm A (fun y => (u y).im) x‖ * (‖(u x).im‖ * (‖a x‖ + ‖b x‖)) ∧
      ‖F.covForm A (fun y => (u y).im) x‖ ≤ 2 * (‖a x‖ + ‖b x‖) := by
  have hd := covForm_of_gaugeTransform (norm_ne_zero_iff.1 (by simp [h1])) h
  refine PropertyP.orbit_estimates h1 ha hb (fun i => ?_) fun i => ?_
  · rw [← hd, covForm_im hu]
  · have h3 : MDifferentiableAt I 𝓘(ℝ) (fun y => (u y).re) x := by
      have h3 := MetricBundle.isDiffAt_trivial.1 (F.isParallel_re.isDiffAt hu)
      simpa [Quaternion.inner_def] using h3
    have h4 : F.IsDiffAt (fun y => (u y).im) x := F.isParallel_im.isDiffAt hu
    have h5 : ⁅A x i, u x⁆.re = 0 := by
      rw [Ring.lie_def, Quaternion.re_sub, PropertyP.re_mul_comm, sub_self]
    rw [← hd, covForm_fun_smul h3 h4, PiLp.add_apply, PiLp.smul_apply, T.tensorDeriv_apply,
      covForm_apply A u, Quaternion.re_add, h5, add_zero, re_deriv hu]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- The imaginary part of a gauge transformation between two forms which differ from `A` by square
integrable forms, and its product with the real part. -/
theorem isBoundedSection_im (hA : AEStronglyMeasurable A T.volume) (hu : u ∈ F.gaugeGroup)
    (ha : ∀ x i, (a x i).re = 0) (hb : ∀ x i, (b x i).re = 0) (ha2 : MemLp a 2 T.volume)
    (hb2 : MemLp b 2 T.volume) (h : F.gaugeTransform u (A + a) = A + b) :
    F.IsBoundedSection A (fun x => (u x).im) ∧
      F.IsBoundedSection A fun x => (u x).re • (u x).im := by
  have hest := fun x => slice_estimates (hu.1.isDiffAt x) (hu.2 x) (ha x) (hb x) (congrFun h x)
  have him : F.IsSmooth fun x => (u x).im := F.isParallel_im.isSmooth hu.1
  have hre : ContMDiff I 𝓘(ℝ) ∞ fun x => (u x).re := by
    have h3 := MetricBundle.isSmooth_trivial.1 (F.isParallel_re.isSmooth hu.1)
    simpa [Quaternion.inner_def] using h3
  have hn : ∀ x, ‖(u x).im‖ ≤ 1 := fun x => (PropertyP.norm_im_le _).trans (hu.2 x).le
  have hr : ∀ x, |(u x).re| ≤ 1 := fun x => (PropertyP.abs_re_le_norm _).trans (hu.2 x).le
  have hm : ∀ {f : M → ℍ[ℝ]} {c : ℝ}, F.IsSmooth f →
      (∀ x, ‖F.covForm A f x‖ ≤ c * (‖a x‖ + ‖b x‖)) → MemLp (F.covForm A f) 2 T.volume :=
    fun {f c} hf hc => memLp_piLp_iff.2 fun i => by
      have h1 := (PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hA
      have h2 := hf.stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
      refine (ha2.norm.add hb2.norm).of_le_mul (c := c)
        ((hf.stronglyMeasurable_deriv i).aestronglyMeasurable.add ((h1.mul h2).sub (h2.mul h1)))
        (ae_of_all _ fun x => ((PiLp.norm_apply_le _ i).trans (hc x)).trans_eq ?_)
      rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  refine ⟨⟨him, hn, fun x => rfl, hm him fun x => (hest x).2.2⟩, ⟨him.smul hre, fun x => ?_,
    fun x => by simp, hm (him.smul hre) (c := 4) fun x => ?_⟩⟩
  · rw [norm_smul]
    exact mul_le_one₀ (hr x) (norm_nonneg _) (hn x)
  · have h1 := (hest x).1
    have h2 := norm_sub_norm_le (F.covForm A (fun y => (u y).re • (u y).im) x) (b x - a x)
    rw [norm_sub_rev _ (b x - a x)] at h2
    have h3 := norm_sub_le (b x) (a x)
    have h4 : ‖(u x).im‖ * (‖a x‖ + ‖b x‖) ≤ ‖a x‖ + ‖b x‖ :=
      mul_le_of_le_one_left (by positivity) (hn x)
    linarith

variable [BoundarylessManifold I M] [T2Space M] {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ)
  (hA : AEStronglyMeasurable A T.volume)
include hχ hA

/-- **Differences on one orbit are almost orthogonal to coclosed forms.** -/
theorem exists_abs_integral_inner_sub_le {C : ℝ≥0} (hC : F.HasGap A C)
    {k : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hk : F.IsCoclosed A k) (hk2 : MemLp k 2 T.volume)
    {c : ℝ} (hc : 0 < c) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ a b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ],
      (∀ x i, (a x i).re = 0) → (∀ x i, (b x i).re = 0) → MemLp a 2 T.volume → MemLp b 2 T.volume →
      eLpNorm a 2 T.volume ≤ δ → eLpNorm b 2 T.volume ≤ δ →
      F.IsGaugeEquivalent (A + a) (A + b) → |∫ x, ⟪k x, b x - a x⟫ ∂T.volume| ≤
        c * ((eLpNorm a 2 T.volume).toReal + (eLpNorm b 2 T.volume).toReal) := by
  obtain ⟨δ, hδ0, hδ⟩ := PropertyP.exists_eLpNorm_norm_mul_le hk2 (ε := ENNReal.ofReal (c / 3))
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine ⟨δ / (4 * (C + 1)), by positivity, fun a b ha hb ha2 hb2 haδ hbδ ⟨u, hu, h⟩ => ?_⟩
  have hest := fun x => slice_estimates (hu.1.isDiffAt x) (hu.2 x) (ha x) (hb x) (congrFun h x)
  obtain ⟨hf, hg⟩ := isBoundedSection_im hA hu ha hb ha2 hb2 h
  have hfm := hf.isSmooth.stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
  -- the imaginary part is small
  have hf2 : eLpNorm (fun x => (u x).im) 2 T.volume ≤ δ := by
    refine (hχ.eLpNorm_le hf hC).trans ?_
    have h1 : eLpNorm (F.covForm A fun x => (u x).im) 2 T.volume ≤
        2 * (eLpNorm a 2 T.volume + eLpNorm b 2 T.volume) := by
      refine le_trans ?_ (mul_le_mul' le_rfl
        (PropertyP.eLpNorm_norm_add_norm_le one_le_two ha2.1 hb2.1))
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := fun x => ‖a x‖ + ‖b x‖) (c := 2)
        (ae_of_all _ fun x => NNReal.coe_le_coe.1 ?_) 2)
      refine (hest x).2.2.trans (le_of_eq ?_)
      simp only [NNReal.coe_mul, coe_nnnorm, NNReal.coe_ofNat]
      rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl (add_le_add haδ hbδ)))).trans ?_
    have h2 : C * (2 * (δ / (4 * (C + 1)) + δ / (4 * (C + 1)))) ≤ δ := by
      rw [← two_mul, show C * (2 * (2 * (δ / (4 * (C + 1))))) = δ * (C / (C + 1)) by
        field_simp
        ring]
      exact mul_le_of_le_one_right' (div_le_one_of_le₀ (le_add_of_nonneg_right zero_le) zero_le)
    exact_mod_cast h2
  exact PropertyP.abs_integral_inner_sub_le hk2 ha2 hb2 hg.memLp hfm
    (hχ.integral_inner_eq_zero hg hk hk2) (fun x => (hest x).1) hc (hδ _ hfm hf.norm_le_one hf2)

/-- **Uniqueness in the slice.** -/
theorem eq_of_isGaugeEquivalent {C : ℝ≥0} (hC : ∀ φ : M → ℍ[ℝ], F.IsTest φ →
      eLpNorm φ 4 T.volume ≤ C * eLpNorm (F.covForm A φ) 2 T.volume)
    (ha : ∀ x i, (a x i).re = 0) (hb : ∀ x i, (b x i).re = 0) (ha2 : MemLp a 2 T.volume)
    (hb2 : MemLp b 2 T.volume) (hak : F.IsCoclosed A a) (hbk : F.IsCoclosed A b)
    (hab : 2 * C * (eLpNorm a 4 T.volume + eLpNorm b 4 T.volume) ≤ 1)
    (h : F.IsGaugeEquivalent (A + a) (A + b)) : a = b := by
  obtain ⟨u, hu, h⟩ := h
  have hest := fun x => slice_estimates (hu.1.isDiffAt x) (hu.2 x) (ha x) (hb x) (congrFun h x)
  obtain ⟨hf, hg⟩ := isBoundedSection_im hA hu ha hb ha2 hb2 h
  have hfm := hf.isSmooth.stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
  set D := F.covForm A fun x => (u x).im
  set Z := F.covForm A fun x => (u x).re • (u x).im
  have hf4 := hχ.eLpNorm_le hf hC
  have hZ : ∫ x, ⟪Z x, b x - a x⟫ ∂T.volume = 0 := by
    simp only [real_inner_comm (_ - _), inner_sub_left]
    rw [integral_sub (PropertyP.integrable_inner_of_memLp hb2 hg.memLp)
      (PropertyP.integrable_inner_of_memLp ha2 hg.memLp), hχ.integral_inner_eq_zero hg hbk hb2,
      hχ.integral_inner_eq_zero hg hak ha2, sub_zero]
  have hD0 : eLpNorm D 2 T.volume = 0 := PropertyP.eLpNorm_eq_zero_of_orbit ha2.1 hb2.1 hfm hf.memLp
    (PropertyP.integrable_inner_of_memLp hg.memLp (hb2.sub ha2)) hZ (fun x => (hest x).2.1) hf4 hab
  have h0 : ∀ x, (u x).im = 0 := by
    have h1 : eLpNorm (fun x => (u x).im) 4 T.volume = 0 := by
      rw [hD0, mul_zero] at hf4
      exact le_antisymm hf4 zero_le
    rw [eLpNorm_eq_zero_iff hfm (by norm_num)] at h1
    have h2 := (hf.isSmooth.continuous_norm.ae_eq_iff_eq T.volume continuous_const).1
      (h1.mono fun x hx => (congrArg norm hx).trans norm_zero)
    exact fun x => norm_eq_zero.1 (congrFun h2 x)
  have hZ0 : Z = F.covForm A 0 := congrArg (F.covForm A) (funext fun x => by
    rw [h0, smul_zero]
    rfl)
  funext x
  have h1 := (hest x).1
  have h2 : Z x = 0 := by
    rw [hZ0]
    exact covForm_eq_zero_of_notMem_tsupport A (by simp)
  rw [h2, h0, norm_zero, zero_mul, mul_zero, sub_zero] at h1
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h1)).symm

end FurtherProofs.InstantonKnot.QuaternionBundle
