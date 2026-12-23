import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Squares
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Systems
import Canon.StatementNotions.WebsterWilliamson.Adic.ClosedSubstack
import Canon.StatementNotions.WebsterWilliamson.Adic.Extension

/-!
# The extensions and the closed restrictions on equivalent quotient stacks

The inverse image of complexes under an equivalence of quotient stacks commutes with the two
extensions from an open substack and with the two restrictions to its closed complement.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_directImage_map_iso`,
  `FurtherNotions.WebsterWilliamson.extensionByZeroMapIso`: the extensions.
* `FurtherNotions.WebsterWilliamson.nonempty_closedRestriction_map_iso`,
  `FurtherNotions.WebsterWilliamson.nonempty_closedSupport_map_iso`: the cohomology sheaves of the
  restrictions.
-/

open CategoryTheory Functor Limits DerivedCategory WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {φ : Map S T}
  [Fact φ.IsEquivalence] (hφ : φ.IsSmooth) (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (U V : OpenPart T)

/-- The inverse image commutes with the derived direct image from an open substack. -/
theorem nonempty_directImage_map_iso :
    Nonempty (Adic.directImage F E U ⋙ (adicInverseImage F hφ E).mapDerivedPlus ≅
      (adicInverseImage F (hφ.openMap U) E).mapDerivedPlus ⋙
        Adic.directImage F E (openPreimage φ U)) :=
  nonempty_rightAdjoint_square (adicRestrictionIso hφ F E U)

/-- The inverse image commutes with the extension by zero from an open substack. -/
def extensionByZeroMapIso :
    Adic.extensionByZero F E U ⋙ (adicInverseImage F hφ E).mapDerivedPlus ≅
      (adicInverseImage F (hφ.openMap U) E).mapDerivedPlus ⋙
        Adic.extensionByZero F E (openPreimage φ U) :=
  derivedLeftAdjointSquare (adicRestrictionIso hφ F E U)

/-- The inverse image of systems on a closed complement. -/
def closedMap : Adic.ClosedSystem F E U ⥤ Adic.ClosedSystem F E (openPreimage φ U) :=
  kernelMap (adicRestrictionIso hφ F E U)

instance : (closedMap hφ F E U).IsEquivalence :=
  inferInstanceAs (kernelMap (adicRestrictionIso hφ F E U)).IsEquivalence

instance : (closedMap hφ F E U).Additive where

/-- The inverse image commutes with the direct image of systems from a closed complement. -/
def closedImageMapIso : Adic.closedImage F E U ⋙ adicInverseImage F hφ E ≅
    closedMap hφ F E U ⋙ Adic.closedImage F E (openPreimage φ U) :=
  Iso.refl _

/-- Let `G` and `G'` be functors of complexes with values in complexes on closed complements. If
they correspond to each other, then so do their cohomology sheaves on open substacks. -/
def closedHomologyMapIso {G : Plus (Adic.ModuleSystem T F E) ⥤ Plus (Adic.ClosedSystem F E U)}
    {G' : Plus (Adic.ModuleSystem S F E) ⥤ Plus (Adic.ClosedSystem F E (openPreimage φ U))}
    (e : G ⋙ (closedMap hφ F E U).mapDerivedPlus ≅
      (adicInverseImage F hφ E).mapDerivedPlus ⋙ G') (j : ℤ) :
    (G ⋙ Plus.homologyFunctor _ j ⋙ Adic.closedImage F E U ⋙ Adic.restriction F E V) ⋙
        adicInverseImage F (hφ.openMap V) E ≅
      (adicInverseImage F hφ E).mapDerivedPlus ⋙ G' ⋙ Plus.homologyFunctor _ j ⋙
        Adic.closedImage F E (openPreimage φ U) ⋙ Adic.restriction F E (openPreimage φ V) :=
  compSquare e (compSquare ((closedMap hφ F E U).mapDerivedPlusHomologyIso j).symm
    (compSquare (closedImageMapIso hφ F E U) (adicRestrictionIso hφ F E V)))

/-- The inverse image commutes with the cohomology sheaves of the restriction to a closed
complement, on open substacks. -/
theorem nonempty_closedRestriction_map_iso (j : ℤ) :
    Nonempty ((Adic.closedRestriction F E U ⋙ Plus.homologyFunctor _ j ⋙ Adic.closedImage F E U ⋙
        Adic.restriction F E V) ⋙ adicInverseImage F (hφ.openMap V) E ≅
      (adicInverseImage F hφ E).mapDerivedPlus ⋙ Adic.closedRestriction F E (openPreimage φ U) ⋙
        Plus.homologyFunctor _ j ⋙ Adic.closedImage F E (openPreimage φ U) ⋙
          Adic.restriction F E (openPreimage φ V)) :=
  ⟨closedHomologyMapIso hφ F E U V (derivedLeftAdjointSquare (closedImageMapIso hφ F E U)) j⟩

/-- The inverse image commutes with the cohomology sheaves with support in a closed complement, on
open substacks. -/
theorem nonempty_closedSupport_map_iso (j : ℤ) :
    Nonempty ((Adic.closedSupport F E U ⋙ Plus.homologyFunctor _ j ⋙ Adic.closedImage F E U ⋙
        Adic.restriction F E V) ⋙ adicInverseImage F (hφ.openMap V) E ≅
      (adicInverseImage F hφ E).mapDerivedPlus ⋙ Adic.closedSupport F E (openPreimage φ U) ⋙
        Plus.homologyFunctor _ j ⋙ Adic.closedImage F E (openPreimage φ U) ⋙
          Adic.restriction F E (openPreimage φ V)) :=
  (nonempty_rightAdjoint_square (closedImageMapIso hφ F E U)).map fun e ↦
    closedHomologyMapIso hφ F E U V e j

end FurtherNotions.WebsterWilliamson
