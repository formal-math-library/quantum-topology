import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.ComplexFunctor
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.LocalizedBraided
import Canon.Lemmas.Homology.DerivedTensor

/-!
# Braided functors of derived categories

An exact braided functor of abelian categories that commutes with colimits induces braided functors
of complexes and of derived categories.

## Main definitions

* `DerivedTensor.braidedComplexes`: the functor of complexes is braided.
* `DerivedTensor.braidedDerived`: the functor of derived categories is braided.
-/

open CategoryTheory Limits MonoidalCategory HomologicalComplex DerivedCategory
open ComplementaryLemmas.TensorComplexes

noncomputable section

namespace DerivedTensor

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] (f : A ⥤ B) [f.Additive]
  [HasDerivedCategory A] [HasDerivedCategory B]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalPreadditive A] [MonoidalPreadditive B]
  [SymmetricCategory A] [SymmetricCategory B] [HasColimitsOfSize.{0, 0} A]
  [HasColimitsOfSize.{0, 0} B] [∀ X : A, PreservesColimitsOfSize.{0, 0} ((curriedTensor A).obj X)]
  [∀ X : B, PreservesColimitsOfSize.{0, 0} ((curriedTensor B).obj X)] [f.Braided]
  [PreservesColimitsOfSize.{0, 0} f] [PreservesFiniteLimits f] [PreservesFiniteColimits f]
  [(quasiIso A (ComplexShape.up ℤ)).IsMonoidal] [(quasiIso B (ComplexShape.up ℤ)).IsMonoidal]

attribute [local instance] DerivedTensor.complexMonoidal DerivedTensor.complexSymmetric
  DerivedTensor.monoidalCategory DerivedTensor.symmetricCategory DerivedTensor.braidedQ

/-- The functor of complexes that a braided functor induces is braided. -/
@[implicit_reducible]
def braidedComplexes : (f.mapHomologicalComplex (ComplexShape.up ℤ)).Braided :=
  complexBraidedFunctor f

attribute [local instance] braidedComplexes

/-- The functor of derived categories that an exact braided functor induces is braided. -/
@[implicit_reducible]
def braidedDerived : f.mapDerivedCategory.Braided :=
  functorBraidedOfComp Q (quasiIso A (ComplexShape.up ℤ)) _
    (f.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)

attribute [local instance] braidedDerived

/-- The functor of derived categories extends the one of complexes as a monoidal functor. -/
theorem isMonoidal_mapDerivedCategoryFactors : f.mapDerivedCategoryFactors.hom.IsMonoidal :=
  Localization.Monoidal.lifting_isMonoidal Q (quasiIso A (ComplexShape.up ℤ)) f.mapDerivedCategory
    (f.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)

end DerivedTensor
