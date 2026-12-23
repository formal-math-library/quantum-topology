/-
Gauges of connections in charts adapted to a frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChartEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.LocalGauge

/-!
# Gauges in adapted charts

The gauges of connection forms with small energy on balls in `ℝ⁴`, for connections on a framed
four-manifold in charts adapted to the frame. The constants do not depend on the chart.

## Main results

* `FurtherProofs.PropertyP.exists_chart_gauge`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

open Local

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The form of a connection in a gauge in an adapted chart is smooth. -/
theorem IsFrameChart.contDiffOn_components {he : IsLocalFrameOn I E ∞ e univ} {p : E₄ → M}
    {r : M → E₄} {R₀ R θ : ℝ} (h : IsFrameChart he p r R₀ θ) (hR : R < R₀) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) {u : E₄ → ℍ[ℝ]} (hu : ContDiff ℝ ∞ u)
    (hu1 : ∀ x, ‖u x‖ = 1) : ContDiffOn ℝ ∞
      (fun y => components (gaugeForm u (formPullback he p A) y)) (closedBall 0 R) := by
  have h1 : ContDiffOn ℝ ∞ (formPullback he p A) (closedBall 0 R) :=
    (contDiffOn_formPullback isOpen_ball h.contMDiffOn hA).mono (closedBall_subset_ball hR)
  exact components.contDiff.comp_contDiffOn (contDiffOn_gaugeForm h1 hu hu1)

/-- **Gauges in adapted charts.**  A connection with small energy on a ball in an adapted chart has
a gauge in which the form and its derivatives are bounded by the energy.  Near points where the
self-dual curvature is bounded the form satisfies the growth condition of Morrey's lemma and is in
`L⁵`. -/
theorem exists_chart_gauge (he : IsLocalFrameOn I E ∞ e univ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ θ₀ ε₀ C : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 256 ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (p : E₄ → M) (r : M → E₄) (R₀ R Λ : ℝ), IsFrameChart he p r R₀ θ₀ → 0 < R → R < R₀ →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ A : Fin 4 → M → ℍ[ℝ], (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) →
        (∀ i x, (A i x).re = 0) → ∀ ε ∈ Icc 0 ε₀,
        ∫⁻ x in p '' ball 0 R, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤
          ENNReal.ofReal ε →
        ∃ u : E₄ → ℍ[ℝ], ContDiff ℝ ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧
          ∫ x in ball 0 R, ((R ^ 2)⁻¹ * ‖components (gaugeForm u (formPullback he p A) x)‖ ^ 2 +
            gradSq (fun y => components (gaugeForm u (formPullback he p A) y)) x) ≤ C * ε ∧
          ∀ x₀ : E₄, ball x₀ (2 * θ * R) ⊆ ball 0 R →
            (∀ x ∈ ball x₀ (2 * θ * R), ∀ i, ‖selfDualCurvature he A i (p x)‖ ≤ Λ) →
            IsMorreyGauge (formPullback he p A) (ball x₀ (θ * R)) K u ∧
              ∫⁻ x in ball x₀ (θ * R / 2), ‖components (gaugeForm u (formPullback he p A) x)‖ₑ ^ 5 ≤
                ENNReal.ofReal K := by
  obtain ⟨ε₁, C, hε₁, hC, hgauge⟩ := exists_local_gauge hθ
  refine ⟨min (1 / 256) (√ε₁ / 471), ε₁ / 68, C * 68, lt_min (by norm_num) (by positivity),
    min_le_left _ _, by positivity, by positivity, fun p r R₀ R Λ hp hR hRR => ?_⟩
  have hb : closedBall (0 : E₄) R ⊆ ball 0 R₀ := closedBall_subset_ball hRR
  obtain ⟨K, hK, hK'⟩ := hgauge R (√6 * Λ) hR
  refine ⟨K, hK, fun A hA hre ε hε hE => ?_⟩
  have hEn := hp.integral_sum_norm_formCurvature_sq_le (min_le_left _ _) measurableSet_ball
    (ball_subset_closedBall.trans hb) hA hε.1 hE
  obtain ⟨u, hu, hu1, hbd, hgrow⟩ := hK' (formPullback he p A)
    ((contDiffOn_formPullback isOpen_ball hp.contMDiffOn hA).mono hb)
    (fun x _ => re_formPullback hre) (hEn.trans (by
      have := hε.2
      rw [le_div_iff₀ (by norm_num)] at this
      linarith))
  refine ⟨u, hu, hu1, hbd.trans ?_, fun x₀ hx₀ hSD => hgrow x₀ hx₀ fun x hx => ?_⟩
  · calc _ ≤ C * (68 * ε) := by gcongr
      _ = _ := by ring
  · have hxR : x ∈ ball 0 R₀ := hb (ball_subset_closedBall (hx₀ hx))
    refine (hp.sum_norm_formCurvature_sq_le (min_le_left _ _) hxR hA).2.trans (add_le_add ?_ ?_)
    · have h1 : ∑ i, ‖selfDualCurvature he A i (p x)‖ ^ 2 ≤ 3 * Λ ^ 2 :=
        (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hSD x hx i) 2).trans_eq
          (by simp)
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    · gcongr
      have h1 : 471 * min (1 / 256) (√ε₁ / 471) ≤ √ε₁ := by
        have := min_le_right (1 / 256) (√ε₁ / 471)
        rw [le_div_iff₀ (by norm_num)] at this
        linarith
      have h0 : 0 ≤ 471 * min (1 / 256) (√ε₁ / 471) := by positivity
      exact (pow_le_pow_left₀ h0 h1 2).trans_eq (Real.sq_sqrt hε₁.le)

end FurtherProofs.PropertyP
