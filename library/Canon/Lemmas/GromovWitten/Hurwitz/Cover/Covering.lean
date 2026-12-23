/-
Coverings of the punctured plane with given permutations.
-/
import Canon.Geometry.Manifold.RiemannSurface.Basic
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Covering.FibreMonodromy
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Coverings with given permutations

A transitive action of the fundamental group of the plane less finitely many points on a set belongs
to a connected Riemann surface that covers it.

## Main results

* `GromovWitten.exists_riemannSurface_covering`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {r : ℕ} {b : Fin r → ℂ}

/-- The plane less finitely many points is connected. -/
instance : PathConnectedSpace ↥(range b)ᶜ :=
  isPathConnected_iff_pathConnectedSpace.1 (Set.Countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) (finite_range b).countable)

/-- **The Riemann surface with given permutations.** -/
theorem exists_riemannSurface_covering (z₀ : ↥(range b)ᶜ) {S : Type} [Nonempty S]
    (φ : FundamentalGroup ↥(range b)ᶜ z₀ →* Equiv.Perm S) (hφ : ∀ s t, ∃ γ, φ γ s = t) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y) (_ : RiemannSurface Y)
      (_ : PathConnectedSpace Y) (q : Y → ↥(range b)ᶜ) (cov : IsCoveringMap q)
      (ε : S ≃ q ⁻¹' {z₀}), IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (fun y => (q y : ℂ)) ∧
        ∀ γ s, cov.monodromy γ (ε s) = ε (φ γ s) := by
  have hV : IsOpen (range b)ᶜ := (finite_range b).isClosed.isOpen_compl
  have : LocallyPathConnectedSpace ↥(range b)ᶜ := hV.locallyPathConnectedSpace
  let O : TopologicalSpace.Opens ℂ := ⟨(range b)ᶜ, hV⟩
  have hO : SemilocallySimplyConnected ↥(range b)ᶜ :=
    ChartedSpace.semilocallySimplyConnected ℂ O
  obtain ⟨Y, _, q, cov, ε, hε⟩ := exists_isCoveringMap_monodromy_eq hO z₀ φ
  have : T2Space Y := cov.t2Space
  have hloc : IsLocalHomeomorph fun y => (q y : ℂ) :=
    hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp cov.isLocalHomeomorph
  let _ := hloc.pullbackChartedSpace (H := ℂ)
  have := hloc.isManifold_pullbackChartedSpace 𝓘(ℂ) ω
  have : RiemannSurface Y := { toIsManifold := ‹_›, toT2Space := ‹_› }
  obtain ⟨s₀⟩ := ‹Nonempty S›
  refine ⟨Y, _, _, this, cov.pathConnectedSpace_of_monodromy (ε s₀) fun e => ?_, q, cov, ε,
    hloc.isLocalDiffeomorph_pullbackChartedSpace 𝓘(ℂ) ω, hε⟩
  obtain ⟨γ, hγ⟩ := hφ s₀ (ε.symm e)
  exact ⟨γ, by rw [hε, hγ, ε.apply_symm_apply]⟩

end GromovWitten
