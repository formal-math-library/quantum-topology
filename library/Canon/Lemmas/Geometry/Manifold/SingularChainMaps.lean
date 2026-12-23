/-
Singular chains as chains of continuous maps.
-/
import Canon.Lemmas.Geometry.Manifold.SmoothHomology

/-!
# Singular chains as chains of continuous maps

The singular chains of a space correspond to the chains of continuous maps from simplices
(`Manifold.schainEquiv`), with their boundaries and supports; a smooth chain has the same underlying
chain either way.
-/

open scoped Manifold ContDiff Topology

open AlgebraicTopology TopologicalSpace SingularSubdivision Finsupp

universe u

noncomputable section

namespace SingularSubdivision

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The singular chains of a space as chains of continuous maps. -/
def schainEquiv (M : Type u) [TopologicalSpace M] (n : ℕ) : singularChain M n ≃ₗ[ℤ] SChain M n :=
  chainEquiv (TopCat.of M) n

/-- The boundaries correspond. -/
theorem schainEquiv_boundary {M : Type u} [TopologicalSpace M] (c : singularChain M (n + 1)) :
    schainEquiv M n (singularChainBoundary M (n + 1) c) =
      sbdry M n (schainEquiv M (n + 1) c) :=
  chainEquiv_intBoundary (TopCat.of M) n c

/-- A singular chain is carried by a set if and only if, as a chain of continuous maps, its
simplices lie in the set. -/
theorem smallSupp_schainEquiv_iff {M : Type u} [TopologicalSpace M] {S : Set M}
    {c : singularChain M n} :
    SmallSupp {S} (schainEquiv M n c) ↔ c ∈ singularChainsIn M S n := by
  rw [mem_singularChainsIn_iff]
  constructor
  · intro h σ hσ t
    obtain ⟨_, rfl, h'⟩ := h _ ((mem_support_chainEquiv (TopCat.of M) n c σ).1 hσ)
    exact h' ⟨t, rfl⟩
  · intro h τ hτ
    obtain ⟨σ, rfl⟩ := (simplexEquiv (TopCat.of M) n).surjective τ
    refine ⟨S, rfl, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact h σ ((mem_support_chainEquiv (TopCat.of M) n c σ).2 hτ) t

end SingularSubdivision

namespace Manifold

section Opens

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {O : Opens M} {k : ℕ}

/-- A simplex of a smooth chain is a simplex of its chain of continuous maps. -/
theorem mem_support_toSChain {u : SmoothSimplex I M k →₀ ℤ} {τ : SmoothSimplex I M k}
    (hτ : τ ∈ u.support) :
    (⟨τ.1, τ.continuous⟩ : C(Splx k, M)) ∈ (toSChain k u).support := by
  classical
  have hinj : Function.Injective
      fun σ : SmoothSimplex I M k => (⟨σ.1, σ.continuous⟩ : C(Splx k, M)) := fun a b hab =>
    Subtype.ext (congrArg (fun f : C(Splx k, M) => (f : Splx k → M)) hab)
  exact (Finsupp.mapDomain_support_of_injective hinj u).symm ▸ Finset.mem_image_of_mem _ hτ

/-- The singular chain underlying a smooth chain, as a chain of continuous maps. -/
theorem schainEquiv_toSingularChain (c : SmoothSimplex I M k →₀ ℤ) :
    schainEquiv M k (toSingularChain k c) = toSChain k c :=
  chainEquiv_toSingularChain c

end Opens

end Manifold
