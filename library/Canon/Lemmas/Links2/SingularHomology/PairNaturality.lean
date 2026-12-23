/-
Naturality, for all maps of pairs, of the comparison of the two forms of relative homology.
-/
import Canon.Lemmas.Links2.SingularHomology.PairHomotopyEquiv
import Canon.Lemmas.SingularHomology.PairIsoNaturality
import Mathlib.Analysis.Convex.Contractible

/-!
# Maps of pairs and the two forms of relative singular homology

The isomorphism `TopCat.relativeSingularHomologyPairIso` between the homology of the normalized
chains and of all singular chains of a space modulo those of a subspace is natural for all
continuous maps of pairs.  Homotopic maps of pairs induce the same map.

## Main results

* `Published2.PairHomotopy.relativeSingularHomologyPairIso_hom_naturality`: naturality.
* `Published2.PairHomotopy.hom_ext`: a map of pairs is determined by the map of the spaces.
* `Published2.PairHomotopy.map_eq_of_homotopy`: homotopy invariance.
-/

universe u

open CategoryTheory Limits TopCat

namespace Published2.PairHomotopy

variable (R : Type u) [CommRing R] {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (f : X ⟶ Y)
  (h : Set.MapsTo f.hom A B) (g : of A ⟶ of B) (w : g ≫ (pair Y B).hom = (pair X A).hom ≫ f)

/-- The comparison of the two forms of the singular chains of a space modulo those of a subspace is
natural for maps of pairs. -/
theorem relativeChainComplexUnivIso_hom_naturality :
    AlgebraicTopology.relativeChainMap R f.hom (Set.subset_univ A) (Set.subset_univ B)
          (Set.mapsTo_univ _ _) h ≫ (relativeChainComplexUnivIso R Y B).hom =
      (relativeChainComplexUnivIso R X A).hom ≫
        cokernel.map ((singularChainFunctor R).map (pair X A).hom)
          ((singularChainFunctor R).map (pair Y B).hom) ((singularChainFunctor R).map g)
          ((singularChainFunctor R).map f)
          (((singularChainFunctor R).map_comp _ _).symm.trans
            ((congrArg (singularChainFunctor R).map w.symm).trans
              ((singularChainFunctor R).map_comp _ _))) := by
  refine cokernel.comp_eq_comp_of_π_comp
    (f₁ := AlgebraicTopology.inclusionChainMap R Set.univ A (Set.subset_univ A))
    (f₂ := AlgebraicTopology.inclusionChainMap R Set.univ B (Set.subset_univ B))
    (f₃ := (singularChainFunctor R).map (pair X A).hom)
    (f₄ := (singularChainFunctor R).map (pair Y B).hom)
    (cokernel.π_desc _ _ _) (cokernel.π_desc _ _ _) (cokernel.π_desc _ _ _)
    (cokernel.π_desc _ _ _) ?_
  have h1 := (singularChainFunctorULiftIso R).hom.naturality
    (ofHom (AlgebraicTopology.restrictPair f.hom (Set.mapsTo_univ f.hom (Set.univ : Set X))))
  have h2 : ofHom (AlgebraicTopology.restrictPair f.hom
        (Set.mapsTo_univ f.hom (Set.univ : Set X))) ≫ (isoOfHomeo (Homeomorph.Set.univ Y)).hom =
      (isoOfHomeo (Homeomorph.Set.univ X)).hom ≫ f := rfl
  have h3 := congrArg (singularChainFunctor R).map h2
  rw [Functor.map_comp, Functor.map_comp] at h3
  have key := congrArg (· ≫ (singularChainFunctor R).map (isoOfHomeo (Homeomorph.Set.univ Y)).hom) h1
  simp only [Category.assoc] at key
  rw [h3] at key
  exact key.trans (Category.assoc _ _ _).symm

/-- The comparison `TopCat.relativeSingularHomologyPairIso` between the relative homology of
normalized chains and of all chains commutes with the maps induced by a map of pairs. -/
theorem relativeSingularHomologyPairIso_hom_naturality (n : ℕ) :
    (relativeSingularHomologyFunctor R (n : ℤ)).map (Arrow.homMk g f w : pair X A ⟶ pair Y B) ≫
        (relativeSingularHomologyPairIso R Y B n).hom =
      (relativeSingularHomologyPairIso R X A n).hom ≫
        AlgebraicTopology.relativeHomology.map R f.hom (Set.subset_univ A)
          (Set.subset_univ B) (Set.mapsTo_univ _ _) h n := by
  have e1 := relativeSingularHomologyIsoNormalizedNat_hom_naturality R (pair X A).hom
    (pair Y B).hom g f w.symm n
  have e2 := homologyCokernelSingularIsoNormalized_hom_naturality R (pair X A).hom
    (pair Y B).hom g f w.symm n
  have e3 := relativeChainComplexUnivIso_hom_naturality R f h g w
  have e2' := congrArg (fun t => (homologyCokernelSingularIsoNormalized R (pair X A).hom n).inv ≫
    t ≫ (homologyCokernelSingularIsoNormalized R (pair Y B).hom n).inv) e2
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at e2'
  have e3' := congrArg (fun t => (relativeChainComplexUnivIso R X A).inv ≫
    t ≫ (relativeChainComplexUnivIso R Y B).inv) e3
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at e3'
  change _ ≫ ((relativeSingularHomologyIsoNormalizedNat R (pair Y B).hom n).hom ≫
      (homologyCokernelSingularIsoNormalized R (pair Y B).hom n).inv) ≫
      HomologicalComplex.homologyMap (relativeChainComplexUnivIso R Y B).inv n =
    (((relativeSingularHomologyIsoNormalizedNat R (pair X A).hom n).hom ≫
      (homologyCokernelSingularIsoNormalized R (pair X A).hom n).inv) ≫
      HomologicalComplex.homologyMap (relativeChainComplexUnivIso R X A).inv n) ≫
      HomologicalComplex.homologyMap (AlgebraicTopology.relativeChainMap R f.hom
        (Set.subset_univ A) (Set.subset_univ B) (Set.mapsTo_univ _ _) h) n
  rw [Category.assoc, Category.assoc, ← HomologicalComplex.homologyMap_comp, e3',
    HomologicalComplex.homologyMap_comp, Category.assoc, reassoc_of% e2']
  exact (reassoc_of% e1) _

/-- A map of pairs is determined by the map of the spaces. -/
theorem hom_ext {P : Arrow TopCat.{u}} {φ ψ : P ⟶ pair Y B} (h : φ.right = ψ.right) : φ = ψ :=
  Arrow.hom_ext _ _ ((cancel_mono (pair Y B).hom).1
    ((Arrow.w φ).trans ((congrArg (P.hom ≫ ·) h).trans (Arrow.w ψ).symm))) h

/-- The projection of the cylinder of a pair induces isomorphisms of relative homology. -/
theorem isIso_map_cylinder (q : of ↥(A ×ˢ (Set.univ : Set unitInterval)) ⟶ of A)
    (wq : q ≫ (pair X A).hom = (pair (of (X × unitInterval)) (A ×ˢ Set.univ)).hom ≫
      ofHom ContinuousMap.fst) (n : ℤ) :
    IsIso ((relativeSingularHomologyFunctor R n).map (Arrow.homMk q (ofHom ContinuousMap.fst) wq :
      pair (of (X × unitInterval)) (A ×ˢ Set.univ) ⟶ pair X A)) := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit unitInterval
  refine isIso_relativeSingularHomologyFunctor_map R _
    ((((Homeomorph.Set.prod A (Set.univ : Set unitInterval)).toHomotopyEquiv).trans
      ((ContinuousMap.HomotopyEquiv.refl A).prodCongr
        ((Homeomorph.Set.univ unitInterval).toHomotopyEquiv.trans e))).trans
      (Homeomorph.prodPUnit A).toHomotopyEquiv) (ContinuousMap.ext fun p => Subtype.ext ?_)
    (((ContinuousMap.HomotopyEquiv.refl X).prodCongr e).trans
      (Homeomorph.prodPUnit X).toHomotopyEquiv) rfl n
  exact (congrArg (fun k => k.hom p) wq).symm

/-- **Homotopy invariance.**  Two maps of pairs `(X, A) → (Y, B)` that are joined by a homotopy
through maps of pairs induce the same map of relative singular homology. -/
theorem map_eq_of_homotopy {f₀ f₁ : X ⟶ Y} {g₀ g₁ : of A ⟶ of B}
    (w₀ : g₀ ≫ (pair Y B).hom = (pair X A).hom ≫ f₀)
    (w₁ : g₁ ≫ (pair Y B).hom = (pair X A).hom ≫ f₁) (H : C(X × unitInterval, Y))
    (h₀ : ∀ x, H (x, 0) = f₀ x) (h₁ : ∀ x, H (x, 1) = f₁ x)
    (hH : ∀ x ∈ A, ∀ t, H (x, t) ∈ B) (n : ℤ) :
    (relativeSingularHomologyFunctor R n).map (Arrow.homMk g₀ f₀ w₀ : pair X A ⟶ pair Y B) =
      (relativeSingularHomologyFunctor R n).map (Arrow.homMk g₁ f₁ w₁ : pair X A ⟶ pair Y B) := by
  let P := pair (of (X × unitInterval)) (A ×ˢ (Set.univ : Set unitInterval))
  let p : P ⟶ pair X A := Arrow.homMk
    (ofHom ⟨fun z => ⟨z.1.1, z.2.1⟩, by fun_prop⟩) (ofHom ContinuousMap.fst) rfl
  let i (t : unitInterval) : pair X A ⟶ P := Arrow.homMk
    (ofHom ⟨fun a => ⟨(a.1, t), a.2, trivial⟩, by fun_prop⟩)
    (ofHom ⟨fun x => (x, t), by fun_prop⟩) rfl
  let Φ : P ⟶ pair Y B := Arrow.homMk
    (ofHom ⟨fun z => ⟨H z.1, hH _ z.2.1 _⟩, by fun_prop⟩) (ofHom H) rfl
  have hp : IsIso ((relativeSingularHomologyFunctor R n).map p) := isIso_map_cylinder R _ rfl n
  have hi : ∀ t, i t ≫ p = 𝟙 _ := fun t => rfl
  have h01 : (relativeSingularHomologyFunctor R n).map (i 0) =
      (relativeSingularHomologyFunctor R n).map (i 1) := by
    rw [← cancel_mono ((relativeSingularHomologyFunctor R n).map p), ← Functor.map_comp,
      ← Functor.map_comp, hi, hi]
  have e₀ : (Arrow.homMk g₀ f₀ w₀ : pair X A ⟶ pair Y B) = i 0 ≫ Φ :=
    hom_ext (TopCat.hom_ext (ContinuousMap.ext fun x => (h₀ x).symm))
  have e₁ : (Arrow.homMk g₁ f₁ w₁ : pair X A ⟶ pair Y B) = i 1 ≫ Φ :=
    hom_ext (TopCat.hom_ext (ContinuousMap.ext fun x => (h₁ x).symm))
  rw [e₀, e₁, Functor.map_comp, Functor.map_comp, h01]

end Published2.PairHomotopy
