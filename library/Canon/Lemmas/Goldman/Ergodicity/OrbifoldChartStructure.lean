/-
Orbifold charts at representations with minimal infinitesimal centraliser.
-/
import Canon.Goldman.OrbifoldChart
import Canon.Lemmas.Goldman.Ergodicity.CohomologyDim
import Canon.Lemmas.Goldman.Ergodicity.OrbifoldChart
import Canon.Lemmas.Goldman.Ergodicity.Stabiliser

/-!
# Existence of orbifold charts

For a surface group and a compact connected Lie group with an invariant inner product there is
an orbifold chart (`Goldman.IsOrbifoldChart`) at every representation whose infinitesimal
centraliser is minimal, with `(2g - 2) dim G + 2 dim Z(G)` parameters.

## Main results

* `Goldman.exists_isOrbifoldChart`: the charts exist.
-/

open Set Filter Function LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ConnectedSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] {π : Type} [Group π] {g : ℕ}

/-- Orbifold charts exist at the representations of a surface group of genus at least one with
minimal infinitesimal centraliser. -/
theorem exists_isOrbifoldChart (e : π ≃* SurfaceGroup g) (hg : 1 ≤ g) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
    (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0) {φ : π →* G}
    (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) :
    ∃ (D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin ((2 * g - 2) * Module.finrank ℝ E +
          2 * Module.finrank ℝ (LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))))))
      (σ : EuclideanSpace ℝ (Fin ((2 * g - 2) * Module.finrank ℝ E +
          2 * Module.finrank ℝ (LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)))) → (π →* G))
      (a : G → EuclideanSpace ℝ (Fin ((2 * g - 2) * Module.finrank ℝ E +
          2 * Module.finrank ℝ (LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)))) →
        EuclideanSpace ℝ (Fin ((2 * g - 2) * Module.finrank ℝ E +
          2 * Module.finrank ℝ (LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))))),
      IsOrbifoldChart 𝓘(ℝ, E) (minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) φ D σ a := by
  have hchart := exists_orbifoldChart e B hB hsym hnd hφ
  rw [orbitSpaceDim_eq (E := E) (G := G) (g := g) hg] at hchart
  obtain ⟨D, σ, a, hD, h0, hσ0, hW, hsm, hact, hZ, hmul, hiff, hop, hlift, hvel⟩ := hchart
  have hv : ∀ v γ, velocity 𝓘(ℝ, E) (fun t : ℝ => σ (t • v)) γ =
      rightLogDeriv 𝓘(ℝ, E) (fun q => σ q γ) 0 v := fun v γ => by
    have h1 := (hsm γ).contMDiffAt (hD.mem_nhds h0)
    have hl : DifferentiableAt ℝ (fun t : ℝ => t • v) 0 := differentiableAt_id.smul_const v
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => σ (t • v) γ) 0 :=
      ContMDiffAt.comp (g := fun q => σ q γ) (f := fun t : ℝ => t • v) 0
        (by rw [zero_smul]; exact h1) (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt
    rw [velocity_eq_rightLogDeriv γ h2,
      rightLogDeriv_comp 𝓘(ℝ, E) (y := fun q => σ q γ) (by rw [zero_smul]; exact h1) hl,
      ContinuousLinearMap.comp_apply, zero_smul]
    simp [deriv_smul_const]
    rfl
  refine ⟨⟨D, hD⟩, σ, a, h0, hσ0, hW, hsm, hop, (mem_minimal_iff_finite_stabiliser φ).1 hφ,
    fun h hh => ⟨(hact h hh).1, (hact h hh).2.2.1, (hact h hh).2.1⟩, hZ, hmul, hiff, hlift,
    fun u => ?_, fun h hh v => ?_⟩
  · simp only [hv, adRepresentation_apply]
    exact hvel _ (cocycleValues_mul u)
  · simp only [hv]
    obtain ⟨X, hX⟩ := (hact h hh).2.2.2 v
    exact ⟨X, fun γ => ((adRepresentation_apply h _).trans (hX γ)).trans
      (congrArg (fun z : E => rightLogDeriv 𝓘(ℝ, E) (fun q => σ q γ) 0 (fderiv ℝ (a h) 0 v) +
        (z - X)) (adRepresentation_apply (φ γ) X).symm)⟩

end Goldman

end
