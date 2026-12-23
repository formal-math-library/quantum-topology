import Canon.Lemmas.MicrolocalSheaf.Derived.Plus
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.LocalBases
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.BraidUnique

/-!
# Bases over closed parts

Let a smooth map of quotient stacks take an open part to an open part, and let finitely many maps be
a basis of the maps from the inverse images. Then the maps that they give on the sections with
support in the closed complements are a basis. The maps on the restrictions to the closed
complements are a basis, if the direct image commutes with the restriction.

## Main results

* `FurtherNotions.WebsterWilliamson.isImageBasis_mapSupport`: bases for sections with support.
* `FurtherNotions.WebsterWilliamson.isImageBasis_mapClosed`: bases for restrictions.
-/

open CategoryTheory DerivedCategory Functor Limits Pretriangulated
open WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {φ : Map S T} (hφ : φ.IsSmooth) {U : OpenPart S}
  {V : OpenPart T}
  (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ U.1 A ↔ φ.onPoints x ∈ V.1 A)
  {ι : Type} [Fintype ι] {M : ι → Plus (WeilSheaf T F R)} {N : Plus (WeilSheaf S F R)}
  {ξ : ∀ i, (inverseImage hφ R).mapDerivedPlus.obj (M i) ⟶ N}
  (hξ : IsImageBasis (inverseImage hφ R).mapDerivedPlus ξ)

attribute [local instance] rightDerivedPlusCommShift isTriangulated_rightDerivedFunctorPlus

include hξ in
/-- A basis gives a basis for the restrictions to closed parts, if the direct image commutes with
the restriction. -/
theorem isImageBasis_mapClosed (hN : IsIso ((closedPart F R V false).map
      ((inverseImage hφ R).rightAdjoint.rightDerivedFunctorPlus.map ((toClosed F R U).app N)))) :
    IsImageBasis (inverseImage hφ R).mapDerivedPlus fun i ↦
      mapClosed hφ (fun A _ _ x ↦ (h A x).2) (ξ i) := by
  let adj := (Adjunction.ofIsLeftAdjoint (inverseImage (F := F) hφ R)).derivedPlus
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R V false
  obtain ⟨_, _⟩ := exists_isTriangulated_extension F R V false
  have h' := respectsLocalisation_closed hφ (F := F) (R := R) fun A _ _ x ↦ (h A x).2
  exact hξ.of_unit adj (toClosed F R V) (fun i ↦ comp_mapClosed ..)
    (fun i ↦ h'.source.isIso_map_right (M i)) (fun i ↦ h'.source.isIso_right (M i)) hN
    (h'.isIso_app_rightAdjoint adj N)

include h hφ in
/-- The direct image of a complex with support in a closed part has support in its image. -/
theorem isZero_extension_rightAdjoint (N : Plus (WeilSheaf S F R)) :
    IsZero ((extension F R V true).obj ((inverseImage hφ R).rightAdjoint.rightDerivedFunctorPlus.obj
      ((closedPart F R U true).obj N))) := by
  let adj := (Adjunction.ofIsLeftAdjoint (inverseImage (F := F) hφ R)).derivedPlus
  let X := (closedPart F R U true).obj N
  obtain ⟨_, _⟩ := exists_isTriangulated_extension F R V false
  have h' := respectsLocalisation_closed hφ (F := F) (R := R) fun A _ _ x ↦ (h A x).2
  obtain ⟨δ, hδ⟩ := h'.target.1 X
  have : IsIso ((toClosed F R U).app X) := (Triangle.isZero₁_iff_isIso₂ _ hδ).1
    (isZero_extension_true_iff_false.1 ((isLocalisation_directImage
      (extensionByZeroAdjunction F R U) (Charts.restrictionAdjunction F R U)).2.2 N))
  exact isZero_extension_true_iff_false.2 ((h'.isZero_sub_obj adj X).of_iso
    (((inverseImage hφ R).rightAdjoint.rightDerivedFunctorPlus ⋙ extension F R V false).mapIso
      (asIso ((toClosed F R U).app X))))

include hξ in
/-- A basis gives a basis for the sections with support in closed parts. -/
theorem isImageBasis_mapSupport : IsImageBasis (inverseImage hφ R).mapDerivedPlus fun i ↦
    mapSupport hφ (fun A _ _ x ↦ (h A x).1) (ξ i) := by
  let adj := (Adjunction.ofIsLeftAdjoint (inverseImage (F := F) hφ R)).derivedPlus
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R V true
  have h' := respectsLocalisation_support hφ (F := F) (R := R) fun A _ _ x ↦ (h A x).1
  obtain ⟨δ, hδ⟩ := h'.source.1 ((inverseImage hφ R).rightAdjoint.rightDerivedFunctorPlus.obj
    ((closedPart F R U true).obj N))
  exact hξ.of_counit adj (fromSupport F R V) (fun i ↦ mapSupport_comp ..)
    (fun i ↦ h'.source.isIso_map_left (M i)) (fun i ↦ h'.source.isIso_left (M i))
    (h'.isIso_map_rightAdjoint adj N) ((Triangle.isZero₃_iff_isIso₁ _ hδ).1
      (isZero_extension_rightAdjoint hφ h N))

end FurtherNotions.WebsterWilliamson
