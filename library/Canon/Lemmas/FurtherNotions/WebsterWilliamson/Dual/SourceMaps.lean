import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.SystemImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.ClosedQuotient
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.FamilyAdjoint
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.PulledSupports
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ConstantDual

/-!
# Sheaves of maps on the source of a smooth map

Let `φ : T ⟶ S` be a smooth map of quotient stacks. For complexes `N` and `L` on `T`, the maps from
`N` to `L` over the inverse images of the charts of `S` form a sheaf on `S`. If `N` is the inverse
image of a complex `K`, then this is the sheaf of the maps from `K` to the direct image of `L`. If
`N` is restricted to a closed substack, then `L` can be replaced by its sections with support there.

## Main definitions and results

* `WebsterWilliamson.QuotientStack.derivedImageIso`: the inverse image of the restrictions of
  complexes to charts, extended by zero.
* `WebsterWilliamson.QuotientStack.nonempty_mapsSheaf_inverseImage_iso`: inverse images.
* `WebsterWilliamson.QuotientStack.nonempty_mapsSheaf_closedPart_iso`: closed substacks.
-/

open CategoryTheory DerivedCategory Limits Opposite
open StatementNotions.WebsterWilliamson FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] {φ : Map T S} (hφ : φ.IsSmooth)

variable (F) in
/-- The inverse image of the restriction to a chart, extended by zero. -/
def imageRestrictionIso (X : Chart S F) : inverseImage (F := F) hφ R ⋙
      (pulledRestriction (etaleTopology T F) R (chartMap hφ)).obj X ≅
    (extendedRestriction (etaleTopology S F) R).obj X ⋙ inverseImage hφ R :=
  pulledRestrictionIso R X

theorem imageRestrictionIso_naturality {X Y : Chart S F} (f : X ⟶ Y) :
    Functor.whiskerLeft (inverseImage hφ R)
        ((pulledRestriction (etaleTopology T F) R (chartMap hφ)).map f) ≫
          (imageRestrictionIso F R hφ Y).hom =
      (imageRestrictionIso F R hφ X).hom ≫
        Functor.whiskerRight ((extendedRestriction (etaleTopology S F) R).map f)
          (inverseImage hφ R) :=
  pulledRestrictionIso_naturality R f

variable (F) in
/-- The inverse image of the restrictions of complexes to charts, extended by zero. -/
def derivedImageIso : (inverseImage (F := F) hφ R).mapDerivedPlus ⋙
      (derivedFamily (pulledRestriction (etaleTopology T F) R (chartMap hφ))).flip ≅
    (derivedRestriction (etaleTopology S F) R).flip ⋙
      (Functor.whiskeringRight _ _ _).obj (inverseImage hφ R).mapDerivedPlus :=
  derivedFamilySquareIso (E := extendedRestriction (etaleTopology S F) R)
    (imageRestrictionIso F R hφ) (imageRestrictionIso_naturality R hφ)

/-- The maps from the inverse images of complexes to a complex `L`, over the charts of the target,
are the maps to the direct image of `L`. -/
theorem nonempty_mapsSheaf_inverseImage_iso (L : Plus (Charts.WeilSheaf T F R)) :
    Nonempty ((inverseImage (F := F) hφ R).mapDerivedPlus.op ⋙ (mapsSheaf (etaleTopology S F) R
        (derivedFamily (pulledRestriction (etaleTopology T F) R (chartMap (F := F) hφ)))).obj L ≅
      (sheafMaps (etaleTopology S F) R).obj
        ((inverseImage (F := F) hφ R).rightAdjoint.rightDerivedFunctorPlus.obj L)) := by
  let adj := Adjunction.ofIsLeftAdjoint (inverseImage (F := F) hφ R)
  have : (inverseImage (F := F) hφ R).rightAdjoint.Linear R :=
    ⟨fun f r ↦ (adj.homEquiv _ _).symm.injective (by
      rw [adj.homEquiv_counit, adj.homEquiv_counit, (inverseImage hφ R).map_smul, Linear.smul_comp,
        adj.counit_naturality, adj.counit_naturality, Linear.comp_smul])⟩
  exact ⟨mapsSheafAdjoint (etaleTopology S F) (E := extendedRestriction (etaleTopology S F) R)
    adj (derivedImageIso F R hφ) L⟩

/-- The maps from the restrictions of complexes to the complement of an open substack are the maps
to the sections with support in the complement. -/
theorem nonempty_mapsSheaf_closedPart_iso (U : OpenPart T) (s : Chart T F ⥤ Chart S F)
    (L : Plus (Charts.WeilSheaf T F R)) :
    Nonempty ((Charts.closedPart F R U false).op ⋙ (mapsSheaf (etaleTopology S F) R
        (derivedFamily (pulledRestriction (etaleTopology T F) R s))).obj L ≅
      (mapsSheaf (etaleTopology S F) R (derivedFamily (pulledRestriction (etaleTopology T F) R
        s))).obj ((Charts.closedPart F R U true).obj L)) := by
  let adj := Charts.extensionByZeroAdjunction F R U
  let adj' := Charts.restrictionAdjunction F R U
  obtain ⟨_, _⟩ := exact_cokernel_counit adj adj'
  have := linear_kernel R adj'.unit
  exact ⟨Functor.isoWhiskerRight (NatIso.op (rightDerivedExactIso (cokernel adj.counit)).symm) _ ≪≫
    mapsSheafAdjoint (etaleTopology S F) (closedAdjunction adj adj')
      (derivedFamilySquareIso (quotientRestrictionIso (isOpenQuotient_cokernel_π U) s)
        (quotientRestrictionIso_naturality _ s)) L⟩

end WebsterWilliamson.QuotientStack
