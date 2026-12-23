/-
Localizations in larger universes.
-/
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.CatTransfer.UniverseLifts
import Canon.Lemmas.InfinityCat.LocalizationEquivalence
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison

/-!
# Localizations in larger universes

A localization of infinity-categories is one in every larger universe, since every class of edges
has one localization that is.

## Main results

* `InfinityCat.CatTransfer.isLocalizationAt_uliftMap`
-/

universe u v

open CategoryTheory SSet Simplicial
open CobordismGeneral.Localisation InfinityCat.LocalizationExistence

namespace InfinityCat.CatTransfer

variable {C D : SSet.{u}}

/-- An invertible edge is invertible in every larger universe. -/
theorem isInvertibleEdge_up {e : C _⦋1⦌} (he : C.IsInvertibleEdge e) :
    (SSet.uliftFunctor.{v, u}.obj C).IsInvertibleEdge (ULift.up e) := by
  obtain ⟨I⟩ := he
  exact ⟨⟨Edge.mk ⟨I.inv.edge⟩ (ULift.ext _ _ I.inv.src_eq) (ULift.ext _ _ I.inv.tgt_eq),
    Edge.CompStruct.mk ⟨I.homInvId.simplex⟩ (ULift.ext _ _ I.homInvId.d₂)
      (ULift.ext _ _ I.homInvId.d₀) (ULift.ext _ _ I.homInvId.d₁),
    Edge.CompStruct.mk ⟨I.invHomId.simplex⟩ (ULift.ext _ _ I.invHomId.d₂)
      (ULift.ext _ _ I.invHomId.d₀) (ULift.ext _ _ I.invHomId.d₁)⟩⟩

/-- A localization is one in every larger universe. -/
theorem isLocalizationAt_uliftMap [Quasicategory C] [Quasicategory D] {S : C _⦋1⦌ → Prop}
    {i : C ⟶ D} (hi : IsLocalizationAt S i) :
    IsLocalizationAt (fun e : (SSet.uliftFunctor.{v, u}.obj C) _⦋1⦌ => S e.down)
      (SSet.uliftFunctor.{v, u}.map i) := by
  obtain ⟨L, j, hL, hS, hj, -⟩ := exists_isLocalization_uliftMap.{u, v} S
  obtain ⟨T, hT, h⟩ := exists_isEquivalence_of_isLocalizationAt
    (isLocalizationAt_of_liftsInverting j hS hj) hi
  obtain ⟨H, h₀, h₁, hH⟩ := areNaturallyEquivalent_of_natEquiv h
  refine isLocalizationAt_of_natEquiv inferInstance inferInstance
    (isLocalizationAt_comp_of_isEquivalence (isLocalizationAt_of_liftsInverting
      (SSet.uliftFunctor.{v, u}.map j) (fun f hf => isInvertibleEdge_up (hS f.down hf))
        (liftsInverting_uliftMap hj)) (isEquivalence_uliftMap.{u, v} hT))
    (natEquiv_of_areNaturallyEquivalent ⟨uliftTransformation.{v} H, ?_, ?_,
      isInvertibleTransformation_uliftTransformation hH⟩)
  · rw [ι₀_uliftTransformation, h₀, CategoryTheory.Functor.map_comp]
  · rw [ι₁_uliftTransformation, h₁]

end InfinityCat.CatTransfer
