import Canon.AlgebraicTopology.SingularHomology.Basic
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Integral singular chains modulo those of a subset

The official relative singular chain complex `TopPair.singularChainComplex ℤ (X, A)` is a cokernel
of complexes. In each degree it is the quotient of the group `Canon.singularChains X n` by the
subgroup `Canon.chainsWithin A n` of the chains in `A`.

## Main results

* `Published2.Links.SingularChains.modSubset`: the class of a chain in the relative complex.
* `Published2.Links.SingularChains.modSubset_surjective`, `modSubset_eq_zero_iff`,
  `modSubset_singularBoundary`: it is onto, its kernel consists of the chains in `A`, and it
  commutes with the boundary.
-/

noncomputable section

open CategoryTheory Limits

namespace Published2.Links.SingularChains

variable {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ)

/-- The pair of a space and a subset. -/
abbrev subsetPair : TopPair.{0} := TopPair.ofSubset (X := TopCat.of X) A

/-- The class of a singular chain in the official complex of chains modulo those of a subset. -/
def modSubset : Canon.singularChains X n →+ (TopPair.singularChainComplex ℤ (subsetPair A)).X n :=
  ((cokernel.π ((TopCat.singularChainComplex ℤ).map (subsetPair A).map)).f n).hom.toAddMonoidHom

/-- Every relative chain is the class of a chain. -/
theorem modSubset_surjective : Function.Surjective (modSubset A n) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- The chain map of the inclusion of a subset is the push-forward of chains. -/
theorem map_subsetPair (c : Canon.singularChains A n) :
    (((TopCat.singularChainComplex ℤ).map (subsetPair A).map).f n).hom c =
      Canon.pushChain (Canon.subtypeInclusion A) n c :=
  (Canon.pushChain_eq_map (Canon.subtypeInclusion A) c).symm

/-- The class of a chain vanishes exactly if the chain lies in the subset. -/
theorem modSubset_eq_zero_iff {c : Canon.singularChains X n} :
    modSubset A n c = 0 ↔ c ∈ Canon.chainsWithin A n := by
  have h := ((ShortComplex.exact_cokernel
    ((TopCat.singularChainComplex ℤ).map (subsetPair A).map)).map
      (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n)).moduleCat_range_eq_ker
  refine Iff.trans (b := ∃ a : Canon.singularChains A n,
    Canon.pushChain (Canon.subtypeInclusion A) n a = c) ?_ ⟨?_, fun hc => ?_⟩
  · refine (iff_of_eq (congrArg (c ∈ ·) h)).symm.trans ?_
    exact exists_congr fun a => Eq.congr_left (map_subsetPair A n a)
  · rintro ⟨a, rfl⟩
    exact Canon.pushChain_mem _ (fun a => a.2) a
  · exact ⟨_, Canon.pushChain_chainRestriction hc⟩

/-- Two chains have the same class exactly if they differ by a chain in the subset. -/
theorem modSubset_eq_iff {c c' : Canon.singularChains X n} :
    modSubset A n c = modSubset A n c' ↔ c - c' ∈ Canon.chainsWithin A n := by
  rw [← modSubset_eq_zero_iff, map_sub, sub_eq_zero]

/-- Passing to classes commutes with the boundary. -/
theorem modSubset_singularBoundary (c : Canon.singularChains X (n + 1)) :
    modSubset A n (Canon.singularBoundary X n c) =
      ((TopPair.singularChainComplex ℤ (subsetPair A)).d (n + 1) n).hom (modSubset A (n + 1) c) :=
  (ConcreteCategory.congr_hom ((cokernel.π
    ((TopCat.singularChainComplex ℤ).map (subsetPair A).map)).comm (n + 1) n) c).symm

end Published2.Links.SingularChains

end
