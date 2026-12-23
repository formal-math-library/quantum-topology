/-
Excision for the relative singular homology of a pair of a space and a subspace.
-/
import Canon.Lemmas.SingularHomology.PairIsoNaturality

/-!
# Excision for the functor of relative singular homology

The relative singular homology `TopCat.relativeSingularHomologyFunctor` of pairs is defined by
normalized singular chains in degrees `ℤ`.  Excision is known for all singular chains in degrees
`ℕ`; this file carries it over.

## Main results

* `Published2.LocalHomology.isIso_relativeSingularHomologyFunctor_map`: a square of injective maps
  that induces a quasi-isomorphism of the singular chains of the pairs induces isomorphisms of
  relative homology in all degrees.
* `Published2.LocalHomology.isIso_map_of_interior_union`: the excision theorem for two subspaces
  whose interiors cover the space.
-/

universe u

open CategoryTheory Limits TopCat

namespace Published2.LocalHomology

variable (R : Type u) [CommRing R]

/-- A commutative square of injective continuous maps `f : Y → X` and `f' : Y' → X'` that induces
a quasi-isomorphism from the singular chains of `X` modulo `Y` to those of `X'` modulo `Y'` induces
isomorphisms of the relative singular homology of the two pairs in every degree. -/
theorem isIso_relativeSingularHomologyFunctor_map {Y X Y' X' : TopCat.{u}} (f : Y ⟶ X)
    (f' : Y' ⟶ X') [Mono f] [Mono f'] (a : Y ⟶ Y') (b : X ⟶ X') (w : f ≫ b = a ≫ f')
    (h : QuasiIso (cokernel.map ((singularChainFunctor R).map f) ((singularChainFunctor R).map f')
      ((singularChainFunctor R).map a) ((singularChainFunctor R).map b)
      (by rw [← Functor.map_comp, ← Functor.map_comp, w]))) (n : ℤ) :
    IsIso ((relativeSingularHomologyFunctor R n).map
      (Arrow.homMk a b w.symm : Arrow.mk f ⟶ Arrow.mk f')) := by
  obtain ⟨k, rfl⟩ | hn : (∃ k : ℕ, n = k) ∨ n < 0 := by
    rcases lt_or_ge n 0 with hn | hn
    · exact Or.inr hn
    · exact Or.inl ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
  · have e1 := relativeSingularHomologyIsoNormalizedNat_hom_naturality R f f' a b w k
    have e2 := homologyCokernelSingularIsoNormalized_hom_naturality R f f' a b w k
    have h1 := (quasiIsoAt_iff_isIso_homologyMap _ k).1 (h.quasiIsoAt k)
    rw [← Iso.eq_comp_inv] at e1
    rw [← Iso.inv_comp_eq] at e2
    rw [e1, ← e2]
    infer_instance
  · have hz : ∀ {Y X : TopCat.{u}} (f : Y ⟶ X) [Mono f],
        IsZero ((relativeSingularHomologyFunctor R n).obj (Arrow.mk f)) := fun f _ =>
      ShortComplex.isZero_homology_of_isZero_X₂ _
        (HomologicalComplex.isZero_cokernel_extendMap_X ComplexShape.embeddingDownNatToInt
          ((normalizedSingularChainFunctorNat R).map f) n fun i hi => by
            have h : (i : ℤ) = n := hi
            omega)
    exact (hz f).isIso (hz f') _

/-- **The excision theorem.**  Let `i : U → X` and `j : B → X` be embeddings whose images have
interiors that cover `X`, and let `a : P → B` and `k : P → U` exhibit `P` as the intersection of
`U` and `B`, with `k` an embedding.  Then the map of pairs `(U, P) → (X, B)` induces isomorphisms
of relative singular homology in every degree. -/
theorem isIso_map_of_interior_union {P U B X : TopCat.{u}} (k : P ⟶ U) (j : B ⟶ X) (a : P ⟶ B)
    (i : U ⟶ X) (w : k ≫ i = a ≫ j) (hk : Topology.IsEmbedding k.hom)
    (hj : Topology.IsEmbedding j.hom) (hi : Topology.IsEmbedding i.hom)
    (hP : ∀ x y, i.hom x = j.hom y → ∃ p, k.hom p = x ∧ a.hom p = y)
    (hcov : interior (Set.range i.hom) ∪ interior (Set.range j.hom) = Set.univ) (n : ℤ) :
    IsIso ((relativeSingularHomologyFunctor R n).map
      (Arrow.homMk a i w.symm : Arrow.mk k ⟶ Arrow.mk j)) := by
  have : Mono k := (TopCat.mono_iff_injective _).2 hk.injective
  have : Mono j := (TopCat.mono_iff_injective _).2 hj.injective
  exact isIso_relativeSingularHomologyFunctor_map R k j a i w
    (SingularHomology.quasiIso_cokernel_map_singularChainComplexFunctor (ModuleCat.of R R) k a i j
      w hk hi hj hP hcov) n

end Published2.LocalHomology
