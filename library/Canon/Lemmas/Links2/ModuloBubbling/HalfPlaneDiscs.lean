/-
A sequence of holomorphic discs that bubbles off at a boundary point.
-/
import Canon.FloerAnalysis.Energy
import Canon.Geometry.Manifold.SmoothConvergence
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.Complex

/-!
# Discs that bubble off at the origin

The Cayley transform maps the upper half plane onto the unit disc.  Composed with `z ↦ n z` it
tends to the constant `1` outside of the origin, while all its energy `π` moves to the origin.

## Main definitions

* `Published2.ModuloBubbling.scaledCayley n`: the map `z ↦ (n z - i) / (n z + i)`.

## Main results

* `Published2.ModuloBubbling.energy_eq_volume_image`: the energy of an injective holomorphic map of
  plane domains is the area of its image.
* `Published2.ModuloBubbling.pi_le_liminf_energy`: the energy at the origin.
-/

open Filter Metric Set MeasureTheory Complex FloerAnalysis
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace Published2.ModuloBubbling

/-- The Euclidean metric of the plane. -/
theorem exists_euclideanMetric :
    ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : ℂ => TangentSpace 𝓘(ℝ, ℂ) x,
      ∀ x v : ℂ, g.inner x v v = ‖v‖ ^ 2 :=
  ⟨{ riemannianMetricVectorSpace ℂ with
      contMDiff := (riemannianMetricVectorSpace ℂ).contMDiff.of_le le_top },
    fun _ v => real_inner_self_eq_norm_sq v⟩

/-- For the Euclidean metric the energy of an injective holomorphic map is the area of its image. -/
theorem energy_eq_volume_image
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : ℂ => TangentSpace 𝓘(ℝ, ℂ) x}
    (hg : ∀ x v : ℂ, g.inner x v v = ‖v‖ ^ 2) {Ω : Set ℂ} (hΩ : MeasurableSet Ω) {f f' : ℂ → ℂ}
    (hf : ∀ z ∈ Ω, HasDerivAt f (f' z) z) (hinj : InjOn f Ω) :
    energy g Ω f = volume (f '' Ω) := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hΩ
    (fun z hz => ((hf z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hinj, energy,
    ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_congr_fun hΩ fun z hz => ?_
  have hdet : |((ContinuousLinearMap.toSpanSingleton ℂ (f' z)).restrictScalars ℝ).det| =
      ‖f' z‖ ^ 2 := by
    rw [ContinuousLinearMap.det, show
      (((ContinuousLinearMap.toSpanSingleton ℂ (f' z)).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (f' z) from LinearMap.ext fun v => mul_comm v _,
      ← Algebra.norm_apply, Algebra.norm_complex_apply, abs_of_nonneg (normSq_nonneg _),
      normSq_eq_norm_sq]
  have hv : ∀ v : ℂ, g.inner (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z v) = ‖v * f' z‖ ^ 2 := fun v => by
    rw [((hf z hz).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.mfderiv]
    exact hg (f z) (v * f' z)
  rw [hdet, hv, hv, norm_mul, norm_mul, norm_one, norm_I, one_mul, ← two_mul,
    ENNReal.ofReal_mul zero_le_two, ← mul_assoc, ENNReal.ofReal_ofNat,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- A constant sequence of smooth maps of plane domains converges. -/
theorem tendstoSmoothlyOn_const {f : ℂ → ℂ} {Ω : Set ℂ} (hf : ContDiffOn ℝ ∞ f Ω) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, ℂ) (fun _ : ℕ => f) f atTop Ω := by
  have h : ∀ x y : ℂ, y ∈ (extChartAt 𝓘(ℝ, ℂ) x).source := fun x y => by
    rw [extChartAt_model_space_eq_id]
    exact mem_univ y
  exact ⟨hf.contMDiffOn, fun z hz => ⟨Ω, self_mem_nhdsWithin, subset_rfl, fun _ _ => h _ _,
    .of_forall fun _ y hy => ⟨h _ _, hf.contMDiffOn y hy⟩,
    fun _ _ hu => .of_forall fun _ _ _ => refl_mem_uniformity hu⟩⟩

/-- Smooth convergence of maps of plane domains implies pointwise convergence. -/
theorem tendsto_apply {f : ℕ → ℂ → ℂ} {h : ℂ → ℂ} {Ω : Set ℂ}
    (hf : Manifold.TendstoSmoothlyOn 𝓘(ℝ, ℂ) f h atTop Ω) {z : ℂ} (hz : z ∈ Ω) :
    Tendsto (fun n => f n z) atTop (𝓝 (h z)) := by
  obtain ⟨K, hK, -, -, -, hu⟩ := hf.2 z hz
  have h₁ := (hu 0).tendsto_at (mem_of_mem_nhdsWithin hz hK)
  simp only [iteratedFDerivWithin_zero_eq_comp, extChartAt_model_space_eq_id] at h₁
  exact ((continuousMultilinearCurryFin0 ℝ ℂ ℂ).symm.isometry.isEmbedding.tendsto_nhds_iff).2 h₁

/-- The map `z ↦ (n z - i) / (n z + i)`. -/
def scaledCayley (n : ℕ) (z : ℂ) : ℂ := (n * z - I) / (n * z + I)

/-- The denominator has no zero in the closed upper half plane. -/
theorem denom_ne_zero {z : ℂ} (hz : 0 ≤ z.im) (n : ℕ) : (n : ℂ) * z + I ≠ 0 := fun h => by
  have := congrArg im h
  simp only [add_im, mul_im, natCast_re, natCast_im, zero_mul, add_zero, I_im, zero_im] at this
  nlinarith [mul_nonneg n.cast_nonneg hz]

/-- On every half disc about the origin there is in the limit at least the energy `π`. -/
theorem pi_le_liminf_energy
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : ℂ => TangentSpace 𝓘(ℝ, ℂ) x}
    (hg : ∀ x v : ℂ, g.inner x v v = ‖v‖ ^ 2) {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    (h : {z : ℂ | 0 < z.im} ⊆ Ω) (h' : Ω ⊆ {z : ℂ | 0 ≤ z.im}) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal Real.pi ≤
      liminf (fun n => energy g (Ω ∩ ball 0 ε) (scaledCayley n)) atTop := by
  -- the part of the disc that the `n`-th map covers
  set s : ℕ → Set ℂ := fun n => {w | ‖w‖ < 1 ∧ ‖I * (1 + w) / (1 - w)‖ < n * ε}
  have hne : ∀ w : ℂ, ‖w‖ < 1 → 1 - w ≠ 0 := fun w hw h => by
    rw [← sub_eq_zero.1 h, norm_one] at hw
    exact hw.false
  have hmono : Monotone s := fun m n hmn w hw =>
    ⟨hw.1, hw.2.trans_le (by gcongr)⟩
  have hunion : ⋃ n, s n = ball 0 1 := by
    ext w
    rw [mem_iUnion, mem_ball_zero_iff]
    refine ⟨fun ⟨n, hn⟩ => hn.1, fun hw => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (‖I * (1 + w) / (1 - w)‖ / ε)
    exact ⟨n, hw, (div_lt_iff₀ hε).1 hn⟩
  have hlim : Tendsto (volume ∘ s) atTop (𝓝 (ENNReal.ofReal Real.pi)) := by
    have := tendsto_measure_iUnion_atTop (μ := volume) hmono
    rw [hunion, Complex.volume_ball] at this
    simpa [← NNReal.coe_real_pi] using this
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [energy_eq_volume_image hg (hΩ.inter measurableSet_ball)
    (f' := fun z => 2 * n * I / (n * z + I) ^ 2)]
  · have hn₀ : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    refine measure_mono fun w hw => ⟨I * (1 + w) / (1 - w) / n, ⟨h ?_, ?_⟩, ?_⟩
    · have h₁ : (I * (1 + w) / (1 - w)).im = (1 - normSq w) / normSq (1 - w) := by
        rw [div_im, normSq_apply w]
        simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, I_re, I_im, one_re, one_im]
        ring
      have h₂ : normSq w < 1 := by
        rw [normSq_eq_norm_sq]
        exact pow_lt_one₀ (norm_nonneg w) hw.1 two_ne_zero
      rw [mem_ofPred_eq, ← ofReal_natCast, div_ofReal_im, h₁]
      exact div_pos (div_pos (sub_pos.2 h₂) (normSq_pos.2 (hne w hw.1))) hn₀
    · rw [mem_ball_zero_iff, norm_div, norm_natCast, div_lt_iff₀ hn₀, mul_comm ε]
      exact hw.2
    · have := hne w hw.1
      rw [scaledCayley, mul_div_cancel₀ _ hn']
      have h₁ : I * (1 + w) / (1 - w) + I = 2 * I / (1 - w) := by
        field_simp
        ring
      have h₂ : I * (1 + w) / (1 - w) - I = 2 * I * w / (1 - w) := by
        field_simp
        ring
      rw [h₁, h₂]
      field_simp
  · intro z hz
    have hz' := denom_ne_zero (h' hz.1) n
    have h₁ : HasDerivAt (fun z : ℂ => (n : ℂ) * z) n z := by
      simpa using (hasDerivAt_id z).const_mul (n : ℂ)
    refine ((h₁.sub_const I).div (h₁.add_const I) hz').congr_deriv ?_
    ring
  · intro z hz z' hz' e
    rw [scaledCayley, scaledCayley, div_eq_div_iff (denom_ne_zero (h' hz.1) n)
      (denom_ne_zero (h' hz'.1) n)] at e
    have : 2 * n * I * (z - z') = 0 := by linear_combination e
    simpa [hn', sub_eq_zero] using this

end Published2.ModuloBubbling

end
