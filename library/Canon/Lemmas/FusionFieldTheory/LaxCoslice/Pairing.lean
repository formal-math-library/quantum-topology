import Canon.Lemmas.FusionFieldTheory.LaxCoslice.Triangles

/-!
# Arrows under an object along a pair of pseudofunctors

When two pseudofunctors are together an equivalence on the categories of 1-morphisms, the arrows
under an object are the pairs of arrows under its two images, and tightness is read in the images.

## Main results

* `FusionFieldTheory.BicatCoslice.bijective_map_pair`, `isTight_of_isTight_map`,
  `exists_obj_pair`.
-/

open CategoryTheory Bicategory
open CobordismLow.DimensionTwo.DualPart (IsInvertible)

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

namespace FusionFieldTheory.BicatCoslice

variable {B : Type u} [Bicategory.{w, v} B] {D₁ : Type u₁} [Bicategory.{w₁, v₁} D₁]
  {D₂ : Type u₂} [Bicategory.{w₂, v₂} D₂]

/-- The functor of two pseudofunctors on the 1-morphisms between two objects. -/
abbrev pairMapFunctor (F₁ : Pseudofunctor B D₁) (F₂ : Pseudofunctor B D₂) (x y : B) :
    (x ⟶ y) ⥤ (F₁.obj x ⟶ F₁.obj y) × (F₂.obj x ⟶ F₂.obj y) :=
  (F₁.mapFunctor x y).prod' (F₂.mapFunctor x y)

variable (F₁ : Pseudofunctor B D₁) (F₂ : Pseudofunctor B D₂)
  (hF : ∀ x y : B, (pairMapFunctor F₁ F₂ x y).IsEquivalence)
  {o : B} {o₁ : D₁} {o₂ : D₂} (ho₁ : F₁.obj o = o₁) (ho₂ : F₂.obj o = o₂)
  {X Y : BicatCoslice o}

include hF in
/-- An arrow under an object is the pair of its images. -/
theorem bijective_map_pair : Function.Bijective fun r : X ⟶ Y ↦
    ((map F₁ ho₁).map r, (map F₂ ho₂).map r) := by
  subst ho₁ ho₂
  constructor
  · intro r s h
    obtain ⟨g, a, rfl⟩ := exists_homMk r
    obtain ⟨g', a', rfl⟩ := exists_homMk s
    have h₁ := (Prod.ext_iff.1 h).1
    have h₂ := (Prod.ext_iff.1 h).2
    simp only [map_homMk] at h₁ h₂
    obtain ⟨θ₁, hθ₁⟩ := homMk_eq_iff.1 h₁
    obtain ⟨θ₂, hθ₂⟩ := homMk_eq_iff.1 h₂
    have := hF X.obj Y.obj
    let E := pairMapFunctor F₁ F₂ X.obj Y.obj
    let θ : g ≅ g' := E.preimageIso (Iso.prod θ₁ θ₂)
    have hθ : E.map θ.hom = (θ₁.hom, θ₂.hom) := E.map_preimage _
    refine homMk_eq θ ?_
    have := hF o Y.obj
    refine (pairMapFunctor F₁ F₂ o Y.obj).map_injective (Prod.ext ?_ ?_)
    · refine (cancel_epi (F₁.mapComp X.hom g).inv).1 ?_
      show _ ≫ F₁.map₂ (X.hom ◁ θ.hom ≫ a') = _
      rw [PrelaxFunctor.map₂_comp, F₁.map₂_whisker_left,
        show F₁.map₂ θ.hom = θ₁.hom from congrArg Prod.fst hθ]
      have h' : F₁.map X.hom ◁ θ₁.hom ≫ (F₁.mapComp X.hom g').inv ≫ F₁.map₂ a' =
          (F₁.mapComp X.hom g).inv ≫ F₁.map₂ a := hθ₁
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact h'
    · refine (cancel_epi (F₂.mapComp X.hom g).inv).1 ?_
      show _ ≫ F₂.map₂ (X.hom ◁ θ.hom ≫ a') = _
      rw [PrelaxFunctor.map₂_comp, F₂.map₂_whisker_left,
        show F₂.map₂ θ.hom = θ₂.hom from congrArg Prod.snd hθ]
      have h' : F₂.map X.hom ◁ θ₂.hom ≫ (F₂.mapComp X.hom g').inv ≫ F₂.map₂ a' =
          (F₂.mapComp X.hom g).inv ≫ F₂.map₂ a := hθ₂
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact h'
  · rintro ⟨r₁, r₂⟩
    obtain ⟨g₁, a₁, rfl⟩ := exists_homMk r₁
    obtain ⟨g₂, a₂, rfl⟩ := exists_homMk r₂
    have := hF X.obj Y.obj
    have := hF o Y.obj
    let E := pairMapFunctor F₁ F₂ X.obj Y.obj
    let g := E.objPreimage (g₁, g₂)
    let i : E.obj g ≅ (g₁, g₂) := E.objObjPreimageIso (g₁, g₂)
    let b : X.hom ≫ g ⟶ Y.hom := (pairMapFunctor F₁ F₂ o Y.obj).preimage
      ((F₁.mapComp X.hom g).hom ≫ F₁.map X.hom ◁ i.hom.1 ≫ a₁,
        (F₂.mapComp X.hom g).hom ≫ F₂.map X.hom ◁ i.hom.2 ≫ a₂)
    have hb := (pairMapFunctor F₁ F₂ o Y.obj).map_preimage
      (X := X.hom ≫ g) (Y := Y.hom)
      ((F₁.mapComp X.hom g).hom ≫ F₁.map X.hom ◁ i.hom.1 ≫ a₁,
        (F₂.mapComp X.hom g).hom ≫ F₂.map X.hom ◁ i.hom.2 ≫ a₂)
    refine ⟨homMk g b, Prod.ext ?_ ?_⟩
    · refine (map_homMk F₁ g b).trans
        (homMk_eq ((CategoryTheory.Prod.fst _ _).mapIso i) ?_)
      rw [show F₁.map₂ b = _ from congrArg Prod.fst hb]
      exact (Iso.inv_hom_id_assoc _ _).symm
    · refine (map_homMk F₂ g b).trans
        (homMk_eq ((CategoryTheory.Prod.snd _ _).mapIso i) ?_)
      rw [show F₂.map₂ b = _ from congrArg Prod.snd hb]
      exact (Iso.inv_hom_id_assoc _ _).symm

include hF in
/-- An arrow with tight images is tight. -/
theorem isTight_of_isTight_map {r : X ⟶ Y} (h₁ : IsTight ((map F₁ ho₁).map r))
    (h₂ : IsTight ((map F₂ ho₂).map r)) : IsTight r := by
  subst ho₁ ho₂
  obtain ⟨g, a, rfl⟩ := exists_homMk r
  rw [map_homMk] at h₁ h₂
  have k₁ : IsIso ((F₁.mapComp X.hom g).inv ≫ F₁.map₂ a) := h₁.isIso
  have k₂ : IsIso ((F₂.mapComp X.hom g).inv ≫ F₂.map₂ a) := h₂.isIso
  have e₁ : IsIso (F₁.map₂ a) := IsIso.of_isIso_comp_left (F₁.mapComp X.hom g).inv _
  have e₂ : IsIso (F₂.map₂ a) := IsIso.of_isIso_comp_left (F₂.mapComp X.hom g).inv _
  have := hF o Y.obj
  have : IsIso ((pairMapFunctor F₁ F₂ o Y.obj).map a) :=
    (isIso_prod_iff _ _).2 ⟨e₁, e₂⟩
  have : IsIso a := isIso_of_reflects_iso a (pairMapFunctor F₁ F₂ o Y.obj)
  exact isTight_homMk g a

include hF in
/-- An object over a given one with components joined to given objects by strong arrows. -/
theorem exists_obj_pair {p : B} (X₁ : BicatCoslice o₁) (X₂ : BicatCoslice o₂)
    {j₁ : F₁.obj p ⟶ X₁.obj} {j₂ : F₂.obj p ⟶ X₂.obj} (h₁ : IsInvertible j₁)
    (h₂ : IsInvertible j₂) :
    ∃ (P : BicatCoslice o) (_ : P.obj = p) (r₁ : (map F₁ ho₁).obj P ⟶ X₁)
      (r₂ : (map F₂ ho₂).obj P ⟶ X₂), IsStrong r₁ ∧ IsStrong r₂ := by
  subst ho₁ ho₂
  obtain ⟨j₁', ⟨i₁⟩, ⟨k₁⟩⟩ := h₁
  obtain ⟨j₂', ⟨i₂⟩, ⟨k₂⟩⟩ := h₂
  have := hF o p
  let E := pairMapFunctor F₁ F₂ o p
  let t : (F₁.obj o ⟶ F₁.obj p) × (F₂.obj o ⟶ F₂.obj p) := (X₁.hom ≫ j₁', X₂.hom ≫ j₂')
  let i : E.obj (E.objPreimage t) ≅ t := E.objObjPreimageIso t
  let a₁ : F₁.map (E.objPreimage t) ≫ j₁ ≅ X₁.hom :=
    whiskerRightIso ((CategoryTheory.Prod.fst _ _).mapIso i) j₁ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso X₁.hom k₁ ≪≫ ρ_ X₁.hom
  let a₂ : F₂.map (E.objPreimage t) ≫ j₂ ≅ X₂.hom :=
    whiskerRightIso ((CategoryTheory.Prod.snd _ _).mapIso i) j₂ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso X₂.hom k₂ ≪≫ ρ_ X₂.hom
  exact ⟨⟨p, E.objPreimage t⟩, rfl, homMk j₁ a₁.hom, homMk j₂ a₂.hom,
    ⟨j₁, a₁.hom, rfl, ⟨j₁', ⟨i₁⟩, ⟨k₁⟩⟩, a₁.isIso_hom⟩,
    ⟨j₂, a₂.hom, rfl, ⟨j₂', ⟨i₂⟩, ⟨k₂⟩⟩, a₂.isIso_hom⟩⟩

end FusionFieldTheory.BicatCoslice
