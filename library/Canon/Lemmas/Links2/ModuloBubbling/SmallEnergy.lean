/-
No energy concentrates where maps converge smoothly.
-/
import Canon.FloerAnalysis.Energy
import Canon.Geometry.Manifold.SmoothConvergence
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# Energy near a point of smooth convergence

If maps of a plane domain into a Riemannian manifold converge with their derivatives near a point,
then their energies on small discs about the point are small, uniformly along the sequence.

## Main results

* `Published2.ModuloBubbling.exists_eventually_energy_lt`: the bound on the energy.
-/

open Filter Metric Set MeasureTheory Bundle FloerAnalysis
open scoped Manifold ContDiff ENNReal Topology

namespace Published2.ModuloBubbling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Near a point a Riemannian metric is bounded by the norm in the chart at that point. -/
theorem exists_inner_le (g : ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x)
    (x₀ : M) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x₀, ∀ w : TangentSpace I y, g.inner y w w ≤
      C * ‖(trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ y w‖ ^ 2 := by
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  obtain ⟨C, hC, h⟩ :=
    eventually_norm_symmL_trivializationAt_lt E (fun x : M => TangentSpace I x) x₀
  refine ⟨C ^ 2, by positivity, ?_⟩
  filter_upwards [h, chart_source_mem_nhds H x₀] with y hy hy' w
  have h₁ := (trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt (R := ℝ)
    (b := y) (by simpa using hy') w
  have h₂ : ‖w‖ ≤ C * ‖(trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ y w‖ := by
    conv_lhs => rw [← h₁]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  have h₃ : g.inner y w w = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  rw [h₃, ← mul_pow]
  gcongr

/-- Where maps converge smoothly no energy concentrates: there is a disc about the point on which
their energies are eventually small. -/
theorem exists_eventually_energy_lt
    (g : ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x) {u : ℕ → ℂ → M} {w : ℂ → M}
    {Ω : Set ℂ} {z₀ : ℂ} (h : Manifold.TendstoSmoothlyOn I u w atTop Ω) (hz₀ : Ω ∈ 𝓝 z₀) {δ : ℝ≥0∞}
    (hδ : δ ≠ 0) : ∃ ε > 0, ∀ᶠ n in atTop, energy g (ball z₀ ε) (u n) < δ := by
  obtain ⟨K, hK, -, -, hev, huK⟩ := h.2 z₀ (mem_of_mem_nhds hz₀)
  rw [nhdsWithin_eq_nhds.2 hz₀] at hK
  obtain ⟨C, hC, hg⟩ := exists_inner_le g (w z₀)
  set ψ := extChartAt I (w z₀) with hψ
  have hw : ContDiffAt ℝ ∞ (ψ ∘ w) z₀ :=
    (contMDiffAt_extChartAt.comp z₀ (h.1.contMDiffAt hz₀)).contDiffAt
  -- the derivatives are bounded near the point
  set B := ‖fderiv ℝ (ψ ∘ w) z₀‖ + 1
  have hB : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ (ψ ∘ w) z‖ < B :=
    (hw.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually_lt continuousAt_const
      (lt_add_one _)
  -- the values stay near `w z₀`
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1
    ((continuousAt_extChartAt_symm (I := I) (w z₀)).preimage_mem_nhds (by
      rw [extChartAt_to_inv]
      exact hg))
  have hr₂ : ∀ᶠ z in 𝓝 z₀, (ψ ∘ w) z ∈ ball ((ψ ∘ w) z₀) (r / 2) :=
    hw.continuousAt.eventually (ball_mem_nhds _ (half_pos hr))
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff_ball.1
    (hB.and (hr₂.and ((eventually_mem_nhds_iff.2 hz₀).and hK)))
  have key : ∀ᶠ n in atTop, ∀ z ∈ ball z₀ ρ, ∀ v : ℂ,
      g.inner (u n z) (mfderiv 𝓘(ℝ, ℂ) I (u n) z v) (mfderiv 𝓘(ℝ, ℂ) I (u n) z v) ≤
        C * ((B + 1) * ‖v‖) ^ 2 := by
    filter_upwards [hev, Metric.tendstoUniformlyOn_iff.1 (huK 0) (r / 2) (half_pos hr),
      Metric.tendstoUniformlyOn_iff.1 (huK 1) 1 one_pos] with n hn h0 h1 z hz v
    obtain ⟨hz₁, hz₂, hz₃, hz₄⟩ := hρ' z hz
    obtain ⟨hx, hd⟩ := hn z hz₄
    have hx' : u n z ∈ (chartAt H (w z₀)).source := by rwa [← extChartAt_source I]
    replace h0 := h0 z hz₄
    simp only [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
      LinearIsometryEquiv.dist_map] at h0
    rw [dist_comm] at h0
    have hb : u n z ∈ {y | ∀ v : TangentSpace I y, g.inner y v v ≤
        C * ‖(trivializationAt E (TangentSpace I) (w z₀)).continuousLinearMapAt ℝ y v‖ ^ 2} := by
      rw [← ψ.left_inv hx]
      exact hr' (mem_ball.2 ((dist_triangle _ (ψ (w z)) _).trans_lt
        ((add_lt_add h0 (mem_ball.1 hz₂)).trans_eq (add_halves r))))
    refine (hb _).trans ?_
    have hnorm : ‖fderiv ℝ (ψ ∘ u n) z‖ ≤ B + 1 := by
      have hu : UniqueDiffWithinAt ℝ Ω z := uniqueDiffWithinAt_of_mem_nhds hz₃
      rw [← fderivWithin_of_mem_nhds hz₃, ← norm_iteratedFDerivWithin_one _ hu] at hz₁ ⊢
      have h₁ := h1 z hz₄
      rw [dist_eq_norm] at h₁
      exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add hz₁.le h₁.le)
    have he : (trivializationAt E (TangentSpace I) (w z₀)).continuousLinearMapAt ℝ (u n z)
        (mfderiv 𝓘(ℝ, ℂ) I (u n) z v) = fderiv ℝ (ψ ∘ u n) z v := by
      rw [TangentBundle.continuousLinearMapAt_trivializationAt hx', ← mfderiv_eq_fderiv,
        mfderiv_comp z (mdifferentiableAt_extChartAt hx')
          ((hd.contMDiffAt hz₃).mdifferentiableAt (by simp))]
      rfl
    rw [he]
    gcongr
    exact ContinuousLinearMap.le_of_opNorm_le _ hnorm v
  -- a disc with small area
  have hlim : Tendsto (fun ε : ℝ => 2⁻¹ * (ENNReal.ofReal (2 * (C * (B + 1) ^ 2)) *
      volume (ball z₀ ε))) (𝓝[>] 0) (𝓝 0) := by
    have h₁ : Tendsto (fun ε : ℝ => volume (ball z₀ ε)) (𝓝 0) (𝓝 0) := by
      simp only [Complex.volume_ball]
      simpa using ENNReal.Tendsto.mul_const (b := (NNReal.pi : ℝ≥0∞))
        (((ENNReal.continuous_pow 2).comp ENNReal.continuous_ofReal).tendsto 0) (by simp)
    have h₂ := ENNReal.Tendsto.const_mul (a := 2⁻¹) (ENNReal.Tendsto.const_mul
      (a := ENNReal.ofReal (2 * (C * (B + 1) ^ 2)))
      (h₁.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (Or.inr ENNReal.ofReal_ne_top))
      (Or.inr (by simp))
    rwa [mul_zero, mul_zero] at h₂
  obtain ⟨ε, hεδ, hε, hερ⟩ := ((hlim.eventually_lt_const (pos_iff_ne_zero.2 hδ)).and
    (Ioc_mem_nhdsGT hρ)).exists
  refine ⟨ε, hε, ?_⟩
  filter_upwards [key] with n hn
  refine lt_of_le_of_lt ?_ hεδ
  rw [energy, ← setLIntegral_const]
  refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_ball fun z hz =>
    ENNReal.ofReal_le_ofReal ?_)
  have h₁ := hn z (ball_subset_ball hερ hz) 1
  have h₂ := hn z (ball_subset_ball hερ hz) Complex.I
  rw [norm_one, mul_one] at h₁
  rw [Complex.norm_I, mul_one] at h₂
  linarith

end Published2.ModuloBubbling
