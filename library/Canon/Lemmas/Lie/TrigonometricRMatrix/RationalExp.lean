/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.SpectralYangBaxter.Equivalence
import Canon.Lemmas.Lie.SpectralYangBaxter.Translates
import Canon.Lemmas.Lie.SpectralYangBaxter.Trigonometric
import Canon.Lemmas.Lie.TrigonometricRMatrix.Reduction

/-!
# Trigonometric solutions are rational functions of an exponential

The poles of a trigonometric solution of the classical Yang–Baxter equation form an infinite cyclic
group.  If the solution is nondegenerate, then a gauge and a change of scale turn it into a rational
function of an exponential.

## Main results

* `LieAlgebra.IsTrigonometric.exists_rational_exp`.
-/

noncomputable section

open Set Filter
open scoped Topology TensorProduct

namespace LieAlgebra

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

/-- **A nondegenerate trigonometric solution is a rational function of `exp (k u)`**, up to a gauge
`c (σ exp (u ad a) ⊗ σ)` and a change of scale. -/
theorem IsTrigonometric.exists_rational_exp {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] {r : ℂ → g ⊗[ℂ] g} (ht : IsTrigonometric r)
    (hr : IsDifferenceYangBaxterSolution r univ) (hnd : IsNondegenerateOn r univ) :
    ∃ (k c lam : ℂ) (σ : g ≃ₗ⁅ℂ⁆ g) (a : g) (f : ℂ → g ⊗[ℂ] g),
      k ≠ 0 ∧ c ≠ 0 ∧ lam ≠ 0 ∧ IsRationalMap f ∧ (∀ u, IsRegularAt r u → ⁅a, r u⁆ = 0) ∧
      ∀ z, ∀ᶠ u in 𝓝[≠] z, f (Complex.exp (k * u)) = c • TensorProduct.map (σ : g →ₗ[ℂ] g)
        (σ : g →ₗ[ℂ] g) (LinearMap.rTensor g (expAdjoint a u) (r (lam * u))) := by
  obtain ⟨p, -, hp, hpole, -⟩ := ht.exists_translate hr hnd
  obtain ⟨G, hG, hN, hRG⟩ :=
    (isSolutionOn_contractCLM isOpen_univ isPreconnected_univ (mem_univ 0) hr hnd).exists_extension
      isConnected_univ
  refine exists_gauge_of_trichotomy (R := fun u => (contractCLM g).symm (G u)) hp hpole
    (fun φ u _ => ?_) (hRG.mono fun u hu => by simp only [← hu, LinearEquiv.symm_apply_apply]) ?_
  · let L : (g →L[ℂ] g) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap (φ ∘ₗ (contractCLM g).symm.toLinearMap)
    exact ((hG.meromorphic u (mem_univ u)).continuousLinearMap_apply L).congr
      (Eventually.of_forall fun z => by simp [L])
  · rcases hG.quasiPeriods_dichotomy hN with ⟨ω₁, ω₂, hω, hω₁, hω₂⟩ | ⟨ω, hω⟩
    · obtain ⟨A₁, hA₁⟩ := mem_quasiPeriods.1 hω₁
      obtain ⟨A₂, hA₂⟩ := mem_quasiPeriods.1 hω₂
      have key : ∀ {A : g ≃ₗ⁅ℂ⁆ g} {w : ℂ}, (∀ z η, G (z + w) η = A (G z η)) → ∀ u,
          (contractCLM g).symm (G (u + w)) =
            LinearMap.rTensor g (A : g →ₗ[ℂ] g) ((contractCLM g).symm (G u)) :=
        fun {A w} hA u => (contractCLM g).injective (ContinuousLinearMap.ext fun η => by
          rw [LinearEquiv.apply_symm_apply, hA, contractCLM_apply, killingContract_rTensor,
            LinearMap.comp_apply, ← contractCLM_apply, LinearEquiv.apply_symm_apply]
          rfl)
      exact Or.inl ⟨ω₁, ω₂, A₁, A₂, hω, Eventually.of_forall (key hA₁),
        Eventually.of_forall (key hA₂)⟩
    obtain ⟨k, H, a, hz, -, hHG, ha, hk₀, hk₁⟩ := hG.exists_normalForm_of_cyclic hN hω
    by_cases hk : k = 0
    · obtain ⟨P, hP⟩ := hk₀ hk
      exact Or.inr (Or.inr (hG.exists_isGaugeStep_rational hz hHG ha hk P hP))
    · obtain ⟨n, hn, P, hP⟩ := hk₁ hk
      exact Or.inr (Or.inl (hG.exists_isGaugeStep_exp hz hHG ha hk hn P hP))

end LieAlgebra

end
