import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Basic

/-!
# Lifting retractions along local equivalences

## Main results

* `FurtherTheory.nonempty_pointRetraction_of_map`: an object is a retract of another when their
  images under a pseudofunctor that is an equivalence on categories of 1-morphisms are.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace FurtherTheory

/-- Retractions lift along local equivalences. -/
theorem nonempty_pointRetraction_of_map {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] (F : M ⥤ᵖ D) [∀ a b : M, (F.mapFunctor a b).IsEquivalence] {R X : M}
    (r : PointRetraction (F.obj R) (F.obj X)) : Nonempty (PointRetraction R X) := by
  let p := (F.mapFunctor R X).objPreimage r.point
  let b := (F.mapFunctor X R).objPreimage r.back
  let e : F.map (b ≫ p) ≅ r.back ≫ r.point := F.mapComp b p ≪≫
    whiskerRightIso ((F.mapFunctor X R).objObjPreimageIso r.back) _ ≪≫
    whiskerLeftIso _ ((F.mapFunctor R X).objObjPreimageIso r.point)
  obtain ⟨s, hs⟩ := (F.mapFunctor X X).map_surjective
    ((F.mapId X).hom ≫ r.sec ≫ e.inv : F.map (𝟙 X) ⟶ F.map (b ≫ p))
  obtain ⟨t, ht⟩ := (F.mapFunctor X X).map_surjective
    (e.hom ≫ r.ret ≫ (F.mapId X).inv : F.map (b ≫ p) ⟶ F.map (𝟙 X))
  have hst : F.map₂ (s ≫ t) = F.map₂ (𝟙 (𝟙 X)) := by
    rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_id]
    refine (congrArg₂ (· ≫ ·) hs ht).trans ?_
    change ((F.mapId X).hom ≫ r.sec ≫ e.inv) ≫ e.hom ≫ r.ret ≫ (F.mapId X).inv = 𝟙 (F.map (𝟙 X))
    rw [Category.assoc, Category.assoc, e.inv_hom_id_assoc, reassoc_of% r.sec_ret,
      (F.mapId X).hom_inv_id]
  exact ⟨⟨p, b, s, t, (F.mapFunctor X X).map_injective hst⟩⟩

end FurtherTheory
