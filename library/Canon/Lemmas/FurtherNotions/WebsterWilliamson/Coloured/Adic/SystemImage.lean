import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.GlobalSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Hypercohomology

/-!
# Derived direct images of Weil sheaves under smooth maps

The derived direct image of a complex of Weil sheaves under a smooth map of quotient stacks does not
depend on whether Weil sheaves are sheaves on the charts or projective systems with a Frobenius
isomorphism. It has the same hypercohomology as the complex.

## Main definitions

* `FurtherNotions.WebsterWilliamson.directSystemIso F hφ R`: the comparison of the direct images.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_derivedDirectSystem_iso`: the same for complexes.
* `FurtherNotions.WebsterWilliamson.nonempty_derivedSystemSections_iso`: the hypercohomology.
-/

open CategoryTheory DerivedCategory Functor WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  {φ : Map S T} (hφ : φ.IsSmooth) (R : Type) [CommRing R]

section

variable [Algebra.IsAlgebraic k F]

instance : (QuotientStack.inverseImage (F := F) hφ R).rightAdjoint.Additive :=
  (Adjunction.ofIsLeftAdjoint (QuotientStack.inverseImage (F := F) hφ R)).right_adjoint_additive

instance : (Weil.inverseImage F hφ R).rightAdjoint.Additive :=
  (Adjunction.ofIsLeftAdjoint (Weil.inverseImage F hφ R)).right_adjoint_additive

/-- The direct image of sheaves on the charts is that of Weil systems. -/
def directSystemIso : (QuotientStack.inverseImage (F := F) hφ R).rightAdjoint ⋙ toSystem T F R ≅
    toSystem S F R ⋙ (Weil.inverseImage F hφ R).rightAdjoint :=
  asIso (mateEquiv (Adjunction.ofIsLeftAdjoint _) (Adjunction.ofIsLeftAdjoint _)
    (.mk _ _ _ _ (inverseImageSystemIso F hφ R).inv)).natTrans

end

variable [IsAlgClosure k F]

/-- The derived direct image of sheaves on the charts is that of Weil systems. -/
theorem nonempty_derivedDirectSystem_iso :
    Nonempty ((QuotientStack.inverseImage (F := F) hφ R).rightAdjoint.rightDerivedFunctorPlus ⋙
      (toSystem T F R).mapDerivedPlus ≅ (toSystem S F R).mapDerivedPlus ⋙
        (Weil.inverseImage F hφ R).rightAdjoint.rightDerivedFunctorPlus) := by
  have := (Adjunction.ofIsLeftAdjoint (Weil.inverseImage F hφ R)).rightAdjoint_preservesLimits
  exact nonempty_rightDerived_mapDerivedPlus_iso (directSystemIso F hφ R) fun X _ ↦
    ((toSystem S F R).asEquivalence.map_injective_iff X).2 ‹_›

/-- The hypercohomology of the derived direct image is the hypercohomology. -/
theorem nonempty_derivedSystemSections_iso (j : ℤ) :
    Nonempty ((Weil.inverseImage F hφ R).rightAdjoint.rightDerivedFunctorPlus ⋙
      Weil.derivedPushforward T F R j ≅ Weil.derivedPushforward S F R j) := by
  let _ := HasDerivedCategory.standard (Rep.{1} R (Multiplicative ℤ))
  let adj := Adjunction.ofIsLeftAdjoint (Weil.inverseImage F hφ R)
  have := preservesFiniteLimits_pushforward_systems T F R
  have := isIso_rightDerivedPlusCompHom (asIso (directSectionsHom F hφ R))
    (isAcyclicClass_injective _) fun X _ ↦ adj.map_injective X ‹_›
  exact ⟨(Functor.associator _ _ _).symm ≪≫ isoWhiskerRight
    (asIso (rightDerivedPlusCompHom (asIso (directSectionsHom F hφ R)))).symm _⟩

end FurtherNotions.WebsterWilliamson
