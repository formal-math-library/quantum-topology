/-
Averages of the logarithms of functions that are holomorphic in two points, taken at equal points.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.LogarithmMean

/-!
# Averages of polarised logarithms

Let functions `φ y` on a space of finite measure depend on a point `y` with complex coordinates.
For every `x` let `φ y x` be, up to a smooth function of `y` and a function of `x`, the logarithm of
a function without zeros that is holomorphic in two points, taken at equal points.  The integral of
`φ y` is then a smooth function of `y`.

## Main result

* `FurtherNotions.HitchinFormula.contDiffAt_integral_of_polar`
-/

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- **The average of polarised logarithms**: let `φ y x + k y` be, up to a function of `x`, the
logarithm of a function that is holomorphic in two points, taken at equal points.  When the
integrals of the exponentials of `φ y` are bounded, the integral of `φ y` is smooth. -/
theorem contDiffAt_integral_of_polar {X T : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {r : ℕ} {φ : T → X → ℝ} {k : T → ℝ} {y₀ : T} {c : OpenPartialHomeomorph T (Fin r → ℂ)}
    {F : X → (Fin r → ℂ) × (Fin r → ℂ) → ℂ} {R B : ℝ} {K : ℝ≥0} (h₀ : y₀ ∈ c.source)
    (hc : ContDiffAt ℝ ∞ c y₀) (hk : ContDiffAt ℝ ∞ k y₀) (hk0 : k y₀ = 0)
    (hφ : ∀ᶠ y in 𝓝 y₀, Integrable (φ y) μ)
    (hK : ∀ᶠ y in 𝓝 y₀, ∫⁻ x, ENNReal.ofReal (Real.exp (φ y x)) ∂μ ≤ K) (hR : 0 < R)
    (hFc : ContinuousOn (uncurry F) (univ ×ˢ ball (c y₀, star (c y₀)) R))
    (hFd : ∀ x, DifferentiableOn ℂ (F x) (ball (c y₀, star (c y₀)) R))
    (hF0 : ∀ x, ∀ ξ ∈ ball (c y₀, star (c y₀)) R, F x ξ ≠ 0)
    (hF : ∀ x, ∀ w ∈ ball (c y₀) R,
      Real.log ‖F x (w, star w)‖ = φ (c.symm w) x - φ y₀ x + k (c.symm w))
    (hFB : ∀ x, ∀ w ∈ ball (c y₀) R, ∀ w' ∈ ball (c y₀) R, 2 * Real.log ‖F x (w, star w')‖ ≤
      B + Real.log ‖F x (w, star w)‖ + Real.log ‖F x (w', star w')‖) :
    ContDiffAt ℝ ∞ (fun y => ∫ x, φ y x ∂μ) y₀ := by
  have hcy := c.left_inv h₀
  have hsymm : Tendsto c.symm (𝓝 (c y₀)) (𝓝 y₀) := by
    have h2 := c.symm.continuousAt (c.map_source h₀)
    rwa [ContinuousAt, c.left_inv h₀] at h2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hsymm.eventually
    ((hk.continuousAt.eventually_lt continuousAt_const (by rw [hk0]; exact one_pos)).and
      (hK.and hφ)))
  set δ := min ε R
  have hδ : 0 < δ := lt_min hε hR
  have hsub : ball (c y₀, star (c y₀)) δ ⊆ ball (c y₀, star (c y₀)) R :=
    ball_subset_ball (min_le_right _ _)
  have hint := hφ.self_of_nhds
  -- the upper bound
  set K' : ℝ≥0∞ := ENNReal.ofReal (|B| + 2) * μ univ + K + K +
    ∫⁻ x, ENNReal.ofReal |φ y₀ x| ∂μ with hK'
  have hK'' : K' ≠ ⊤ := by
    have h1 : ∫⁻ x, ENNReal.ofReal |φ y₀ x| ∂μ ≠ ⊤ :=
      ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ => abs_nonneg _)).1 hint.abs.2).ne
    simp [hK', ENNReal.mul_eq_top, h1]
  have h1 := contDiffAt_integral_log_norm (μ := μ) (K := K'.toNNReal)
    (hFc.mono (prod_mono subset_rfl hsub)) (fun x => (hFd x).mono hsub)
    (fun x ξ hξ => hF0 x ξ (hsub hξ))
    ((integrable_const (0 : ℝ)).congr (.of_forall fun x => by
      beta_reduce
      rw [hF x _ (mem_ball_self hR), hcy, hk0]
      simp)) (fun ξ hξ => ?_) hδ
  · have h2 : ContDiffAt ℝ ∞ (fun y => (c y, star (c y))) y₀ :=
      hc.prodMk (contDiffAt_pi.2 fun i =>
        Complex.conjCLE.contDiff.contDiffAt.comp y₀ (contDiffAt_pi.1 hc i))
    refine (((h1.comp y₀ h2).add (contDiffAt_const (c := ∫ x, φ y₀ x ∂μ))).sub
      ((contDiffAt_const (c := μ.real univ)).mul hk)).congr_of_eventuallyEq ?_
    filter_upwards [hφ, c.open_source.mem_nhds h₀,
      (c.continuousAt h₀).eventually (ball_mem_nhds (c y₀) hR)] with y hy hys hyR
    have h3 : ∫ x, Real.log ‖F x (c y, star (c y))‖ ∂μ = ∫ x, (φ y x - φ y₀ x + k y) ∂μ :=
      integral_congr_ae (.of_forall fun x => by
        beta_reduce
        rw [hF x _ hyR, c.left_inv hys])
    rw [comp_apply, h3, integral_add (f := fun x => φ y x - φ y₀ x) (hy.sub hint)
      (integrable_const _), integral_sub hy hint, integral_const, smul_eq_mul]
    ring
  · obtain ⟨w, u⟩ := ξ
    obtain ⟨w', rfl⟩ : ∃ w', star w' = u := ⟨star u, star_star u⟩
    rw [← ball_prod_same] at hξ
    obtain ⟨hw, hw'⟩ := hξ
    have hw' : w' ∈ ball (c y₀) δ := by
      rwa [mem_ball, dist_eq_norm, ← star_sub, norm_star, ← dist_eq_norm] at hw'
    obtain ⟨hk1, hK1, hi1⟩ := hball w (ball_subset_ball (min_le_left _ _) hw)
    obtain ⟨hk2, hK2, hi2⟩ := hball w' (ball_subset_ball (min_le_left _ _) hw')
    rw [ENNReal.coe_toNNReal hK'']
    have h2 : ∀ x, Real.log ‖F x (w, star w')‖ ≤ |B| + 2 + Real.exp (φ (c.symm w) x) +
        Real.exp (φ (c.symm w') x) + |φ y₀ x| := fun x => by
      have h3 := hFB x w (ball_subset_ball (min_le_right _ _) hw) w'
        (ball_subset_ball (min_le_right _ _) hw')
      rw [hF x w (ball_subset_ball (min_le_right _ _) hw),
        hF x w' (ball_subset_ball (min_le_right _ _) hw')] at h3
      linarith [le_abs_self B, neg_abs_le (φ y₀ x), Real.add_one_le_exp (φ (c.symm w) x),
        Real.add_one_le_exp (φ (c.symm w') x), abs_nonneg B, Real.exp_pos (φ (c.symm w) x),
        Real.exp_pos (φ (c.symm w') x)]
    have h3 : ∀ x, ENNReal.ofReal (|B| + 2 + Real.exp (φ (c.symm w) x) +
        Real.exp (φ (c.symm w') x) + |φ y₀ x|) = ENNReal.ofReal (|B| + 2) +
          ENNReal.ofReal (Real.exp (φ (c.symm w) x)) +
            ENNReal.ofReal (Real.exp (φ (c.symm w') x)) + ENNReal.ofReal |φ y₀ x| := fun x => by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h2 x)).trans ?_
    simp only [h3]
    have h4 : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (φ (c.symm w') x))) μ :=
      (Real.measurable_exp.comp_aemeasurable hi2.aemeasurable).ennreal_ofReal
    rw [lintegral_add_right' _ hint.abs.aemeasurable.ennreal_ofReal, lintegral_add_right' _ h4,
      lintegral_add_left' aemeasurable_const, lintegral_const, hK']
    gcongr

end FurtherNotions.HitchinFormula

end
