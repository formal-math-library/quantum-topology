import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.SpherePath

/-!
# Bundles of small spheres over a motion of the configuration

## Main results

* `SeidelSmith.IsCoreChart.exists_isPotentialPath`: spheres of matrices that tend to zero form paths
  of submanifolds that are exact for potentials, when two points of the configuration are close.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Filter Function Matrix Metric Polynomial
open FurtherProofs.SeidelSmith Set SymplecticKhovanov Topology
open scoped ContDiff Matrix.Norms.Frobenius

namespace SeidelSmith

variable {n : ℕ} {c : ℝ → Fin (2 * n) → ℂ}
  {Ψ : ℝ × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) → Slice (n + 1)}

/-- **Bundles of small spheres.** -/
theorem IsCoreChart.exists_isPotentialPath (h : IsCoreChart c Ψ) (hn : 1 ≤ n)
    (hc : ContDiff ℝ ∞ c) {c' : ℝ × ℝ → Fin (2 * (n + 1)) → ℂ} (hc' : Continuous c')
    (hcc : ∀ s ∈ Icc (0 : ℝ) 1, ∏ k, (X - C (c' (s, 0) k)) = X ^ 2 * ∏ k, (X - C (c s k)))
    {A : Set (Slice n)} {f : ℝ → Slice n → Slice n}
    (hf : IsExactPath (2 * n) (fun s => fibre n (c s)) A f)
    {g : ℝ × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hg : IsMetricFamily g)
    {m : ℝ → ℝ × (Slice n × EuclideanSpace ℝ (Fin 3)) → Matrix (Fin 2) (Fin 2) ℂ}
    (hm0 : ∀ δ > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ A ×ˢ sphere 0 1,
      ‖m η (s, (f s z.1, z.2))‖ < δ)
    (hm : ∀ᶠ η in 𝓝[>] (0 : ℝ), IsSpherePath (fun s => fibre n (c s)) g (m η) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ fibre n (c s) ×ˢ sphere 0 1,
        Ψ (s, (z.1, m η (s, z))) ∈ fibre (n + 1) (c' (s, η))) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ (Φ : ℝ → Slice (n + 1) → ℝ) (e : ℝ → Slice (n + 1) → Slice (n + 1)),
      IsPotentialFamily (fibreEquation (n + 1)) (fun s => c' (s, η)) (Icc 0 1) 1 Φ ∧
      IsPotentialPath (2 * (n + 1)) (fun s => fibre (n + 1) (c' (s, η))) Φ
        ((fun z => Ψ (0, (z.1, m η (0, z)))) '' A ×ˢ sphere 0 1) e ∧
      ∀ s, ∀ z ∈ A ×ˢ sphere 0 1,
        e s (Ψ (0, (z.1, m η (0, z)))) = Ψ (s, (f s z.1, m η (s, (f s z.1, z.2)))) := by
  obtain ⟨R, hR⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    hf.isCompact).exists_bound_of_continuousOn hf.contDiff.continuous.continuousOn
  obtain ⟨δ, hδ, hi, H⟩ := h.exists_isPotentialFamily hn hc hc' hcc hg R
  filter_upwards [H, hm0 δ hδ, hm] with η ⟨Φ, hΦ, hN⟩ h1 ⟨h2, h3⟩
  obtain ⟨e, he, he'⟩ := exists_isPotentialPath_sphere hf hg h2 h.toIsHolomorphicFamily hi hN
    fun s hs z hz => ⟨⟨hf.mapsTo s hs hz.1, hR (s, z.1) ⟨hs, hz.1⟩, h1 s hs z hz⟩,
      h3 s hs (f s z.1, z.2) ⟨hf.mapsTo s hs hz.1, hz.2⟩⟩
  exact ⟨Φ, e, hΦ, he, he'⟩

end SeidelSmith
