/-
The coefficients of the equation in a chart along a disc.
-/
import Canon.Lemmas.FloerAnalysis.TR.ChartStripCoeff
import Canon.Lemmas.FloerAnalysis.TR.DiscChart

/-!
# Coefficients in a chart along a disc

A path of almost complex structures has coefficients in a chart along a disc that make the
equation of the strip smooth; no hypothesis on the tori is needed for this.

## Main results

* `FloerTheory.BorderedUniqueness.isSmoothStripCoeff_chart`: smoothness of the equation in a chart.
-/

open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis FloerAnalysis.TR
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- A path of almost complex structures makes the equation in a chart along a disc smooth. -/
theorem isSmoothStripCoeff_chart (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    IsSmoothStripCoeff (univ : Set P) ρ (R + 1) (chartLead Φ fun _ => J)
      (chartZero Φ fun _ => J) := by
  have hR := h.time_nonneg
  have hmem : ∀ q ∈ strip, ∀ w ∈ ball (0 : Fin d → ℂ) ρ, (q, w) ∈ V := fun q hq w hw =>
    h.subset_source ⟨hq, hw⟩
  obtain ⟨hlead, hzero⟩ := contDiffOn_chartLead_and_chartZero (U := (univ : Set P))
    (S := strip ×ˢ (univ : Set P) ×ˢ ball 0 ρ) h.isOpen_source h.contMDiffOn h.isInvertible
    (fun _ => J) (fun x₀ => (contDiffOn_coefficients hJ.2 x₀).comp contDiff_snd.contDiffOn
      fun _ hb => hb.2) fun q hq => ⟨hq.1.1, mem_univ _, hmem _ hq.1 _ hq.2.2⟩
  have hends : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', GLUB.clampTime (R + 1) (s, t) = (s, t') →
      ∀ z ∈ (univ : Set P) ×ˢ ball (0 : Fin d → ℂ) ρ,
        chartLead Φ (fun _ : P => J) (s, t) z = chartLead Φ (fun _ : P => J) (s, t') z ∧
          chartZero Φ (fun _ : P => J) (s, t) z = chartZero Φ (fun _ : P => J) (s, t') z := by
    intro s hs t t' hc z hz
    have := GLUB.chart_coefficients_eq_clamp_of_ends (J := J) hR h.isOpen_source h.contMDiffOn
      h.static_pos h.static_neg (hmem (s, t) ⟨hs, trivial⟩ _ hz.2)
    rwa [hc] at this
  refine ⟨isOpen_univ, h.radius_pos, hlead, hzero, fun s hs t ht => hends s hs t _ ?_,
    fun s hs t ht => hends s hs t _ ?_, fun q hq hqR c _ => ?_⟩
  · exact Prod.ext rfl (by rw [GLUB.clampTime, min_eq_left ht, max_eq_right (by linarith)])
  · exact Prod.ext rfl (by rw [GLUB.clampTime, min_eq_right (by linarith), max_eq_left ht])
  · have hV := hmem q hq 0 (mem_ball_self h.radius_pos)
    have hnear : ∀ᶠ q' in 𝓝 q, (q', (0 : Fin d → ℂ)) ∈ V :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (h.isOpen_source.mem_nhds hV)
    have hmd := (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hV)).mdifferentiableAt
      (by simp)
    rcases le_abs.1 hqR with ht | ht
    · exact GLUB.chartB_eq_zero hmd ((hnear.and ((continuous_snd.continuousAt (x := q)
        ).eventually_const_lt (show R < q.2 by linarith))).mono fun q' a => h.zero_pos q' a.1 a.2)
    · exact GLUB.chartB_eq_zero hmd ((hnear.and ((continuous_snd.continuousAt (x := q)
        ).eventually_lt_const (show q.2 < -R by linarith))).mono fun q' a => h.zero_neg q' a.1 a.2)

end FloerTheory.BorderedUniqueness

end
