import Canon.Lemmas.Links2.Proofs.SingularHomology.ChainsOver
import Canon.Lemmas.Port.Topology.SingularHomology.LocalChains
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalChains
import Canon.Published2.SingularHomology.RelativeCycles

/-!
# Cycles and boundaries away from a subset

For a subset `A` of a space `X` the proofs call an integral chain a cycle away from `A` if its
boundary misses `A`, and null away from `A` if it is a boundary up to a chain that misses `A`. These
are the official relative cycles and relative boundaries of the pair `(X, X ∖ A)` with integral
coefficients, for every subset and in every degree.

## Main results

* `Published2.Links.SingularHomology.isCycleAway_iff`: the relative cycles.
* `Published2.Links.SingularHomology.isNullAway_iff`: the relative boundaries.
* `Published2.Links.SingularHomology.port_isCycleAway_iff`,
  `Published2.Links.SingularHomology.port_isNullAway_iff`: the same for the second copy of the two
  notions in the proofs.
-/

open CategoryTheory Published2.SingularHomology

namespace Published2.Links.SingularHomology

variable {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}

/-- The chains that lie in a subset are the official chains of the subspace. -/
theorem intEquiv_mem_subspaceChains_iff {c : Canon.singularChains X n} :
    intEquiv X n c ∈ subspaceChains ℤ A n ↔ c ∈ Canon.chainsWithin A n := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := (intEquiv A n).surjective a
    obtain rfl : Canon.pushChain (Canon.subtypeInclusion A) n b = c :=
      (intEquiv X n).injective ((intEquiv_pushChain _ b).trans ha)
    exact Canon.pushChain_mem _ (fun a => a.2) b
  · intro hc
    obtain ⟨b, rfl⟩ := Canon.exists_pushChain_eq hc
    exact ⟨intEquiv A n b, (intEquiv_pushChain _ b).symm⟩

/-- **Cycles away from a subset.** The boundary of an integral singular chain misses `A` exactly if
the chain is an official relative cycle of the pair `(X, X ∖ A)`. -/
theorem isCycleAway_iff {c : Canon.singularChains X n} :
    Canon.IsCycleAway A c ↔ intEquiv X n c ∈ relativeCycles ℤ Aᶜ n := by
  cases n with
  | zero =>
    refine iff_of_true (Canon.isCycleAway_zero c) ?_
    rw [relativeCycles, Submodule.mem_comap, HomologicalComplex.shape _ _ _ (by simp)]
    exact Submodule.zero_mem _
  | succ n =>
    rw [Canon.isCycleAway_succ, ← intEquiv_mem_subspaceChains_iff, intEquiv_boundary]
    rfl

/-- **Null away from a subset.** An integral singular chain is a boundary up to a chain that misses
`A` exactly if it is an official relative boundary of the pair `(X, X ∖ A)`. -/
theorem isNullAway_iff {c : Canon.singularChains X n} :
    Canon.IsNullAway A c ↔ intEquiv X n c ∈ relativeBoundaries ℤ Aᶜ n := by
  rw [relativeBoundaries, Submodule.mem_sup]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨_, ⟨intEquiv X (n + 1) b, rfl⟩, _, intEquiv_mem_subspaceChains_iff.2 hb, ?_⟩
    rw [map_sub, intEquiv_boundary, add_sub_cancel]
  · rintro ⟨_, ⟨b, rfl⟩, a, ha, h⟩
    obtain ⟨b, rfl⟩ := (intEquiv X (n + 1)).surjective b
    refine ⟨b, intEquiv_mem_subspaceChains_iff.1 ?_⟩
    rwa [map_sub, intEquiv_boundary, ← h, add_sub_cancel_left]

/-- The second copy of the cycles away from a subset: the relative cycles of `(X, X ∖ A)`. -/
theorem port_isCycleAway_iff {c : Port.singularChains X n} :
    Port.IsCycleAway A c ↔ intEquiv X n c ∈ relativeCycles ℤ Aᶜ n :=
  isCycleAway_iff

/-- The second copy of the chains null away from a subset: the relative boundaries of
`(X, X ∖ A)`. -/
theorem port_isNullAway_iff {c : Port.singularChains X n} :
    Port.IsNullAway A c ↔ intEquiv X n c ∈ relativeBoundaries ℤ Aᶜ n :=
  isNullAway_iff

end Published2.Links.SingularHomology
