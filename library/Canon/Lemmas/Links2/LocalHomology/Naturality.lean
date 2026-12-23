/-
Naturality, for maps of pairs, of the comparison of the forms of relative singular homology.
-/
import Canon.Lemmas.SingularHomology.PairIsoNaturality
import Canon.Published2.LocalHomology.PairMap

/-!
# Maps of pairs and all singular chains

The relative singular homology of a pair `(X, A)` can be computed with normalized chains in degrees
`ℤ` (`TopCat.relativeSingularHomologyFunctor`) or with all singular chains
(`AlgebraicTopology.relativeHomology`).  This file shows that the comparison of the two commutes
with the maps that a map of pairs `(X, A) → (Y, B)` induces.

## Main results

* `Published2.LocalHomology.map_comp_relativeSingularHomologyIso_hom`: the comparison with the
  quotient of all singular chains commutes with the maps of a square of injective maps.
* `Published2.LocalHomology.map_pairMap_comp_relativeSingularHomologyPairIso_hom`: the comparison
  with `AlgebraicTopology.relativeHomology` commutes with the maps of a map of pairs.
-/

universe u

open CategoryTheory Limits TopCat

namespace Published2.LocalHomology

variable (R : Type u) [CommRing R]

/-- The comparison of the relative homology of normalized chains with the homology of the quotient
of all singular chains is natural for commutative squares of injective maps. -/
theorem map_comp_relativeSingularHomologyIso_hom {Y X Y' X' : TopCat.{u}} (f : Y ⟶ X)
    (f' : Y' ⟶ X') [Mono f] [Mono f'] (a : Y ⟶ Y') (b : X ⟶ X') (w : f ≫ b = a ≫ f') (n : ℕ) :
    (relativeSingularHomologyFunctor R (n : ℤ)).map
          (Arrow.homMk a b w.symm : Arrow.mk f ⟶ Arrow.mk f') ≫
        (relativeSingularHomologyIso R f' n).hom =
      (relativeSingularHomologyIso R f n).hom ≫
        HomologicalComplex.homologyMap (cokernel.map ((singularChainFunctor R).map f)
          ((singularChainFunctor R).map f') ((singularChainFunctor R).map a)
          ((singularChainFunctor R).map b)
          (by rw [← Functor.map_comp, ← Functor.map_comp, w])) n := by
  have e1 := relativeSingularHomologyIsoNormalizedNat_hom_naturality R f f' a b w n
  have e2 := homologyCokernelSingularIsoNormalized_hom_naturality R f f' a b w n
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at e2
  rw [relativeSingularHomologyIso, relativeSingularHomologyIso, Iso.trans_hom, Iso.trans_hom,
    Iso.symm_hom, Iso.symm_hom, ← Category.assoc, e1, Category.assoc, ← e2, Category.assoc]

variable {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y) (h : Set.MapsTo f A B)

/-- The comparison of the two forms of the singular chains of a space modulo those of a subspace is
natural for maps of pairs. -/
theorem relativeChainMap_comp_relativeChainComplexUnivIso_hom :
    AlgebraicTopology.relativeChainMap R f.hom (Set.subset_univ A) (Set.subset_univ B)
          (Set.mapsTo_univ _ _) h ≫ (relativeChainComplexUnivIso R Y B).hom =
      (relativeChainComplexUnivIso R X A).hom ≫
        cokernel.map ((singularChainFunctor R).map (pair X A).hom)
          ((singularChainFunctor R).map (pair Y B).hom)
          ((singularChainFunctor R).map (pairMap f h).left)
          ((singularChainFunctor R).map (pairMap f h).right)
          (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) := by
  refine cokernel.comp_eq_comp_of_π_comp
    (f₁ := AlgebraicTopology.inclusionChainMap R Set.univ A (Set.subset_univ A))
    (f₂ := AlgebraicTopology.inclusionChainMap R Set.univ B (Set.subset_univ B))
    (f₃ := (singularChainFunctor R).map (pair X A).hom)
    (f₄ := (singularChainFunctor R).map (pair Y B).hom)
    (cokernel.π_desc _ _ _) (cokernel.π_desc _ _ _) (cokernel.π_desc _ _ _)
    (cokernel.π_desc _ _ _) ?_
  have h1 := (singularChainFunctorULiftIso R).hom.naturality
    (ofHom (AlgebraicTopology.restrictPair f.hom (Set.mapsTo_univ f.hom Set.univ)))
  have h2 : (singularChainFunctor R).map
        (ofHom (AlgebraicTopology.restrictPair f.hom (Set.mapsTo_univ f.hom Set.univ))) ≫
          (singularChainFunctor R).map (isoOfHomeo (Homeomorph.Set.univ Y)).hom =
      (singularChainFunctor R).map (isoOfHomeo (Homeomorph.Set.univ X)).hom ≫
        (singularChainFunctor R).map f := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  exact ((reassoc_of% h1) _).trans ((congrArg _ h2).trans (Category.assoc _ _ _).symm)

/-- The comparison `TopCat.relativeSingularHomologyPairIso` between the relative homology of
normalized chains and of all chains commutes with the maps that a map of pairs induces. -/
theorem map_pairMap_comp_relativeSingularHomologyPairIso_hom (n : ℕ) :
    (relativeSingularHomologyFunctor R (n : ℤ)).map (pairMap f h) ≫
        (relativeSingularHomologyPairIso R Y B n).hom =
      (relativeSingularHomologyPairIso R X A n).hom ≫
        AlgebraicTopology.relativeHomology.map R f.hom (Set.subset_univ A) (Set.subset_univ B)
          (Set.mapsTo_univ _ _) h n := by
  have e1 := map_comp_relativeSingularHomologyIso_hom R (pair X A).hom (pair Y B).hom
    (pairMap f h).left (pairMap f h).right rfl n
  have e2 := relativeChainMap_comp_relativeChainComplexUnivIso_hom R f h
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at e2
  change _ ≫ (relativeSingularHomologyIso R (pair Y B).hom n).hom ≫
      HomologicalComplex.homologyMap (relativeChainComplexUnivIso R Y B).inv n =
    ((relativeSingularHomologyIso R (pair X A).hom n).hom ≫
      HomologicalComplex.homologyMap (relativeChainComplexUnivIso R X A).inv n) ≫
      HomologicalComplex.homologyMap (AlgebraicTopology.relativeChainMap R f.hom
        (Set.subset_univ A) (Set.subset_univ B) (Set.mapsTo_univ _ _) h) n
  rw [Category.assoc, ← HomologicalComplex.homologyMap_comp, e2,
    HomologicalComplex.homologyMap_comp]
  exact (reassoc_of% e1) _

end Published2.LocalHomology
