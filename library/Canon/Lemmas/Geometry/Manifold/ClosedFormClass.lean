/-
The real singular class of a closed form.
-/
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.Geometry.Manifold.SmoothDomination
import Canon.Lemmas.Geometry.Manifold.SmoothHomology

/-!
# The singular class of a closed form

On a manifold, possibly of infinite dimension, that is dominated by open sets of normed spaces near
its compact sets, the integrals of a closed form over smooth cycles are the values of a real
singular cocycle.

## Main results

* `Manifold.exists_cocycle_eq_chainIntegral`: the cocycle of a closed form.
-/

open AlgebraicTopology SingularSubdivision
open scoped Manifold ContDiff

universe u

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (hM : ∀ K : Set M, IsCompact K → IsDominatedNear I K) {n : ℕ}

include hM in
/-- **The class of a closed form.** The integrals of a closed form over smooth cycles are the values
of a real singular cocycle. -/
theorem exists_cocycle_eq_chainIntegral
    {η : (x : M) → TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] ℝ} (hη : IsSmoothForm I η)
    (hd : extDeriv I η = 0) :
    ∃ α : singularCocyclesB ℝ M ℝ (n + 1), ∀ c : SmoothSimplex I M (n + 1) →₀ ℤ,
      chainBoundary n c = 0 →
        chainIntegral I η c = Finsupp.linearCombination ℤ α.1 (toSingularChain (n + 1) c) := by
  let Z := LinearMap.ker (chainBoundary (I := I) (M := M) n)
  let B : singularChain M (n + 2) →ₗ[ℤ] singularChain M (n + 1) := singularChainBoundary M (n + 2)
  obtain ⟨e, he⟩ := exists_linearMap_comp_eq_of_ker_le (Module.Baer.of_divisible ℝ)
    (((toSingularChain (n + 1)).comp Z.subtype).coprod B)
    (((chainIntegral I η).comp Z.subtype).comp (LinearMap.fst ℤ _ _)) (by
      rintro ⟨⟨c, _⟩, w⟩ hcw
      have hcw' : toSingularChain (n + 1) c + B w = 0 := hcw
      obtain ⟨v, rfl⟩ := exists_chainBoundary_eq_of_isDominatedNear hM (c := c)
        (w := chainEquiv (TopCat.of M) (n + 2) (-w)) (by
          rw [← chainEquiv_singularChainBoundary, map_neg, ← chainEquiv_toSingularChain,
            eq_neg_of_add_eq_zero_left hcw'])
      exact chainIntegral_chainBoundary_eq_zero_of_closed hη hd v)
  have he' (c : Z) (w : singularChain M (n + 2)) :
      e (toSingularChain (n + 1) c.1 + B w) = chainIntegral I η c.1 := LinearMap.congr_fun he (c, w)
  refine ⟨⟨cochainOfLinearMap e, LinearMap.mem_ker.2 (funext fun τ => ?_)⟩, fun c hc => ?_⟩
  · rw [singularCoboundary_cochainOfLinearMap_apply]
    simpa using he' 0 (Finsupp.single τ 1)
  · rw [linearCombination_cochainOfLinearMap]
    simpa using (he' ⟨c, hc⟩ 0).symm

end Manifold
