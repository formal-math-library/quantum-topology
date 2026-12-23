import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.GlobalSections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Functors
import Canon.StatementNotions.WebsterWilliamson.Adic.DiagramSheaf

/-!
# Extensions of constant sheaves on equivalent quotient stacks

The inverse image under a smooth map of quotient stacks takes constant sheaves to constant sheaves.
If the map is an equivalence, then it takes the two extensions from open substacks to the extensions
from the corresponding open substacks.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_openExtension_map_iso`
-/

open CategoryTheory Functor Limits DerivedCategory WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth)
  (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The inverse image of the constant sheaf is the constant sheaf. -/
def constantSheafMapIso :
    (adicInverseImage F hφ E).obj (Adic.constantSheaf T F E) ≅ Adic.constantSheaf S F E :=
  ObjectProperty.isoMk _ (inverseImageConstantIso F hφ 1)

/-- The inverse image of the constant sheaf, as a complex. -/
def singleConstantMapIso : (adicInverseImage F hφ E).mapDerivedPlus.obj
      ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf T F E)) ≅
    (Plus.singleFunctor _ 0).obj (Adic.constantSheaf S F E) :=
  (_root_.StatementNotions.WebsterWilliamson.singlePlusIso (adicInverseImage F hφ E)).app _ ≪≫
    (Plus.singleFunctor _ 0).mapIso (constantSheafMapIso hφ F E)

/-- The inverse image of complexes commutes with the restriction to open substacks. -/
def derivedRestrictionMapIso (U : OpenPart T) : (Adic.restriction F E U).mapDerivedPlus ⋙
      (adicInverseImage F (hφ.openMap U) E).mapDerivedPlus ≅
    (adicInverseImage F hφ E).mapDerivedPlus ⋙
      (Adic.restriction F E (openPreimage φ U)).mapDerivedPlus :=
  derivedSquare (adicRestrictionIso hφ F E U)

variable [Fact φ.IsEquivalence]

/-- The inverse image of the direct image of the constant sheaf from an open substack. -/
theorem nonempty_directImage_constant_iso (U : OpenPart T) :
    Nonempty ((adicInverseImage F hφ E).mapDerivedPlus.obj ((Adic.directImage F E U).obj
        ((Plus.singleFunctor _ 0).obj (Adic.constantSheaf (Weil.openSubstack U) F E))) ≅
      (Adic.directImage F E (openPreimage φ U)).obj ((Plus.singleFunctor _ 0).obj
        (Adic.constantSheaf (Weil.openSubstack (openPreimage φ U)) F E))) :=
  (nonempty_directImage_map_iso hφ F E U).map fun e ↦ e.app _ ≪≫
    (Adic.directImage F E (openPreimage φ U)).mapIso (singleConstantMapIso (hφ.openMap U) F E)

/-- The inverse image commutes with the part of a complex that is extended by zero from an open
substack. -/
def openPartMapIso (U : OpenPart T) :
    ((Adic.restriction F E U).mapDerivedPlus ⋙ Adic.extensionByZero F E U) ⋙
        (adicInverseImage F hφ E).mapDerivedPlus ≅
      (adicInverseImage F hφ E).mapDerivedPlus ⋙
        (Adic.restriction F E (openPreimage φ U)).mapDerivedPlus ⋙
          Adic.extensionByZero F E (openPreimage φ U) :=
  isoWhiskerLeft (Adic.restriction F E U).mapDerivedPlus (extensionByZeroMapIso hφ F E U) ≪≫
    isoWhiskerRight (derivedRestrictionMapIso hφ F E U)
      (Adic.extensionByZero F E (openPreimage φ U))

/-- The inverse image of the extensions of the constant sheaf from two open substacks. -/
theorem nonempty_openExtension_map_iso (U U' : OpenPart T) :
    Nonempty ((adicInverseImage F hφ E).mapDerivedPlus.obj (Adic.openExtension F E U U') ≅
      Adic.openExtension F E (openPreimage φ U) (openPreimage φ U')) :=
  (nonempty_directImage_constant_iso hφ F E U).map fun e ↦ (openPartMapIso hφ F E U').app _ ≪≫
    ((Adic.restriction F E (openPreimage φ U')).mapDerivedPlus ⋙
      Adic.extensionByZero F E (openPreimage φ U')).mapIso e

end FurtherNotions.WebsterWilliamson
