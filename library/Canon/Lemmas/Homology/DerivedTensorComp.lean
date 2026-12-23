import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.MonoidalTransformation
import Canon.Lemmas.Homology.DerivedBaseChange
import Canon.Lemmas.Homology.DerivedTensorFunctor

/-!
# Compositions of derived braided functors

Let `f ⋙ g ≅ h` be a monoidal isomorphism of exact braided functors of abelian categories that
commute with colimits. Then the isomorphism between the derived functor of `h` and the composition
of the derived functors of `f` and `g` is monoidal.

## Main results

* `DerivedTensor.isMonoidal_derivedCompIso`: derived functors compose monoidally.
* `DerivedTensor.isMonoidal_squareIso`: the derived functors along the two sides of a square.
-/

open CategoryTheory Limits MonoidalCategory HomologicalComplex DerivedCategory
open ComplementaryLemmas.TensorComplexes StatementNotions.WebsterWilliamson

noncomputable section

namespace DerivedTensor

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
  [MonoidalPreadditive A] [MonoidalPreadditive B] [MonoidalPreadditive C] [SymmetricCategory A]
  [SymmetricCategory B] [SymmetricCategory C] [HasColimitsOfSize.{0, 0} A]
  [HasColimitsOfSize.{0, 0} B] [HasColimitsOfSize.{0, 0} C]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} ((curriedTensor A).obj X)]
  [∀ X : B, PreservesColimitsOfSize.{0, 0} ((curriedTensor B).obj X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} ((curriedTensor C).obj X)]
  {f : A ⥤ B} {g : B ⥤ C} {h : A ⥤ C} [f.Additive] [g.Additive] [h.Additive] [f.Braided]
  [g.Braided] [h.Braided] [PreservesColimitsOfSize.{0, 0} f] [PreservesColimitsOfSize.{0, 0} g]
  [PreservesColimitsOfSize.{0, 0} h] (c : f ⋙ g ≅ h) [NatTrans.IsMonoidal c.hom]

attribute [local instance] complexMonoidal complexSymmetric monoidalCategory symmetricCategory
  braidedQ braidedComplexes braidedDerived

/-- Functors of complexes compose monoidally. -/
theorem isMonoidal_mapHomologicalComplexCompIso :
    (Functor.mapHomologicalComplexCompIso c (ComplexShape.up ℤ)).hom.IsMonoidal :=
  have : (Functor.mapHomologicalComplexCompIso c (ComplexShape.up ℤ)).symm.hom.IsMonoidal :=
    ⟨complexEps_comp c.inv, complexMu_comp c.inv⟩
  inferInstanceAs
    (Functor.mapHomologicalComplexCompIso c (ComplexShape.up ℤ)).symm.inv.IsMonoidal

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [(quasiIso A (ComplexShape.up ℤ)).IsMonoidal] [(quasiIso B (ComplexShape.up ℤ)).IsMonoidal]
  [(quasiIso C (ComplexShape.up ℤ)).IsMonoidal] [PreservesFiniteLimits f]
  [PreservesFiniteColimits f] [PreservesFiniteLimits g] [PreservesFiniteColimits g]

/-- Derived functors of exact braided functors compose monoidally. -/
theorem isMonoidal_derivedCompIso [PreservesFiniteLimits h] [PreservesFiniteColimits h] :
    (derivedCompIso c).hom.IsMonoidal := by
  have := isMonoidal_mapHomologicalComplexCompIso c
  have := isMonoidal_mapDerivedCategoryFactors f
  have := isMonoidal_mapDerivedCategoryFactors g
  have := isMonoidal_mapDerivedCategoryFactors h
  have := Localization.essSurj (Q (C := A)) (quasiIso A (ComplexShape.up ℤ))
  refine isMonoidal_of_whiskerLeft Q _ ?_
  have h₁ : (Functor.whiskerRight f.mapDerivedCategoryFactors.hom
      g.mapDerivedCategory).IsMonoidal := inferInstance
  have h₂ : (Functor.whiskerLeft (f.mapHomologicalComplex (ComplexShape.up ℤ))
      g.mapDerivedCategoryFactors.hom).IsMonoidal := inferInstance
  have h₃ : (Functor.whiskerRight (Functor.mapHomologicalComplexCompIso c (ComplexShape.up ℤ)).hom
      (Q (C := C))).IsMonoidal := inferInstance
  have h₄ : h.mapDerivedCategoryFactors.inv.IsMonoidal := inferInstance
  rw [show Functor.whiskerLeft Q (derivedCompIso c).hom = (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight f.mapDerivedCategoryFactors.hom g.mapDerivedCategory ≫
        (Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft (f.mapHomologicalComplex (ComplexShape.up ℤ))
            g.mapDerivedCategoryFactors.hom ≫ (Functor.associator _ _ _).inv ≫
              Functor.whiskerRight (Functor.mapHomologicalComplexCompIso c
                (ComplexShape.up ℤ)).hom Q ≫ h.mapDerivedCategoryFactors.inv from by
    ext K; simp [derivedCompIso_hom_app]]
  exact isMonoidal_comp inferInstance <| isMonoidal_comp h₁ <| isMonoidal_comp inferInstance <|
    isMonoidal_comp h₂ <| isMonoidal_comp inferInstance <| isMonoidal_comp h₃ h₄

/-- The derived functors along the two sides of a square of exact braided functors are isomorphic
as monoidal functors. -/
theorem isMonoidal_squareIso {B' : Type*} [Category* B'] [Abelian B'] [MonoidalCategory B']
    [MonoidalPreadditive B'] [SymmetricCategory B'] [HasColimitsOfSize.{0, 0} B']
    [∀ X : B', PreservesColimitsOfSize.{0, 0} ((curriedTensor B').obj X)] [HasDerivedCategory B']
    [(quasiIso B' (ComplexShape.up ℤ)).IsMonoidal] {f' : A ⥤ B'} {g' : B' ⥤ C} [f'.Additive]
    [g'.Additive] [f'.Braided] [g'.Braided] [PreservesColimitsOfSize.{0, 0} f']
    [PreservesColimitsOfSize.{0, 0} g'] [PreservesFiniteLimits f'] [PreservesFiniteColimits f']
    [PreservesFiniteLimits g'] [PreservesFiniteColimits g'] (c : f ⋙ g ≅ f' ⋙ g')
    [NatTrans.IsMonoidal c.hom] : (squareIso c).hom.IsMonoidal := by
  have := comp_preservesFiniteLimits f' g'
  have := comp_preservesFiniteColimits f' g'
  have : (Iso.refl (f' ⋙ g')).hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal (𝟙 (f' ⋙ g')))
  have := isMonoidal_derivedCompIso (Iso.refl (f' ⋙ g'))
  exact isMonoidal_comp (isMonoidal_derivedCompIso c)
    (inferInstanceAs (derivedCompIso (Iso.refl (f' ⋙ g'))).inv.IsMonoidal)

end DerivedTensor
