/-
Regular discs and the path over the unit interval.
-/
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularRecentre

/-!
# Regular discs and the path over the unit interval

Whether a disc is regular depends on the path of almost complex structures over `[0, 1]` only.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric FloerAnalysis MeasureTheory

noncomputable section

namespace HeegaardFloer.Conjugation

/-- Regularity of a disc depends on the path for `0 ≤ s ≤ 1` only. -/
theorem isRegularDisc_congr_path {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : ∀ s ∈ Icc (0 : ℝ) 1, J s = J' s)
    {A B : Set X} {x y : X} {u : C(closedBall (0 : ℂ) 1, X)}
    (h : TR.IsRegularDisc p J A B x y u) : TR.IsRegularDisc p J' A B x y u := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, hreg⟩ := h
  refine ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, ?_⟩
  have hmap : TR.stripMap (p := p) (TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) =
      TR.stripMap (TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J')
        (TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J') := by
    funext z
    refine TR.stripMap_congr ?_
    filter_upwards [CR.ae_mem_strip] with q hq
    simp only [TR.jetExpr, TR.chartLead, TR.chartZero, GLUB.chartA, GLUB.chartB, GLUB.flatPath,
      hJ q.1 hq.1]
  unfold TR.IsRegularZero at hreg ⊢
  rwa [hmap] at hreg

end HeegaardFloer.Conjugation
