import Canon.Lemmas.FurtherTheory.Gray.RealisationFunctor

/-!
# The cells under a strict functor of Gray categories

A strict functor of Gray categories maps whiskerings, composites and Gray products of cells to those
of the images.

## Main results

* `FurtherTheory.GrayComparison.map_grayProduct₂`: Gray products of 3-morphisms.
-/

universe w v u u₀

open CategoryTheory Bicategory DefectTQFT
open scoped CategoryTheory.Prod

namespace FurtherTheory.GrayComparison

section Strict

variable {B C : Type*} [Bicategory B] [Bicategory C] (F : StrictPseudofunctor B C) {x y z : B}

/-- A strict 2-functor maps left whiskerings to left whiskerings. -/
theorem map₂_whiskerLeft_heq (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) :
    HEq (F.map₂ (f ◁ η)) (F.map f ◁ F.map₂ η) := by
  rw [F.map₂_whisker_left, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso]
  exact Pasting.conj_eqToHom_heq (F.map_comp f g) _ (F.map_comp f h).symm

/-- A strict 2-functor maps right whiskerings to right whiskerings. -/
theorem map₂_whiskerRight_heq {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) :
    HEq (F.map₂ (η ▷ h)) (F.map₂ η ▷ F.map h) := by
  rw [F.map₂_whisker_right, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso]
  exact Pasting.conj_eqToHom_heq (F.map_comp f h) _ (F.map_comp g h).symm

/-- The image of a 2-cell does not depend on identifications of its ends. -/
theorem map₂_conj_heq {f f' g g' : x ⟶ y} (h : f' = f) (η : f ⟶ g) (h' : g = g') :
    HEq (F.map₂ (eqToHom h ≫ η ≫ eqToHom h')) (F.map₂ η) := by
  subst h h'
  simp

end Strict

variable {G G' : GrayCategory.{w, v, u, u₀}} (F : G.StrictFunctor G')
  {a b c : G.Obj}

/-- A strict functor maps composites of 1-morphisms to composites. -/
theorem mapHom_comp_obj (f : G.Hom a b) (g : G.Hom b c) :
    (F.mapHom a c).obj ((G.comp a b c).obj (f, g)) =
      (G'.comp _ _ _).obj ((F.mapHom a b).obj f, (F.mapHom b c).obj g) :=
  congrArg (fun P : G.Hom a b × G.Hom b c ⥤ᵖ G'.Hom (F.obj a) (F.obj c) => P.obj (f, g))
    (F.map_comp a b c)

/-- A strict functor maps products of 2-morphisms to products. -/
theorem mapHom_comp_map {f f' : G.Hom a b} {g g' : G.Hom b c} (X : f ⟶ f') (Y : g ⟶ g') :
    HEq ((F.mapHom a c).map ((G.comp a b c).map (X ×ₘ Y)))
      ((G'.comp _ _ _).map ((F.mapHom a b).map X ×ₘ (F.mapHom b c).map Y)) :=
  congr_arg_heq (fun P : G.Hom a b × G.Hom b c ⥤ᵖ G'.Hom (F.obj a) (F.obj c) => P.map (X ×ₘ Y))
    (F.map_comp a b c)

/-- A strict functor maps products of 3-morphisms to products. -/
theorem mapHom_comp_map₂ {f f' : G.Hom a b} {g g' : G.Hom b c} {X X' : f ⟶ f'} {Y Y' : g ⟶ g'}
    (φ : X ⟶ X') (ψ : Y ⟶ Y') :
    HEq ((F.mapHom a c).map₂ ((G.comp a b c).map₂ (φ ×ₘ ψ : (X ×ₘ Y) ⟶ (X' ×ₘ Y'))))
      ((G'.comp _ _ _).map₂ ((F.mapHom a b).map₂ φ ×ₘ (F.mapHom b c).map₂ ψ :
        ((F.mapHom a b).map X ×ₘ (F.mapHom b c).map Y) ⟶
          ((F.mapHom a b).map X' ×ₘ (F.mapHom b c).map Y'))) :=
  congr_arg_heq (fun P : G.Hom a b × G.Hom b c ⥤ᵖ G'.Hom (F.obj a) (F.obj c) =>
    P.map₂ (φ ×ₘ ψ : (X ×ₘ Y) ⟶ (X' ×ₘ Y'))) (F.map_comp a b c)

/-- The identity 3-morphism of an identity 2-morphism is mapped to one. -/
theorem mapHom_id₂ (f : G.Hom a b) : HEq ((F.mapHom a b).map₂ (𝟙 (𝟙 f)))
    (𝟙 (𝟙 ((F.mapHom a b).obj f))) := by
  rw [PrelaxFunctor.map₂_id]
  exact congr_arg_heq (fun X : (F.mapHom a b).obj f ⟶ _ => 𝟙 X) ((F.mapHom a b).map_id f)

/-- A strict functor maps Gray products of 3-morphisms to Gray products. -/
theorem map_grayProduct₂ {f f' : G.Hom a b} {g g' : G.Hom b c} {Y Y' : f ⟶ f'} {X X' : g ⟶ g'}
    (ψ : Y ⟶ Y') (φ : X ⟶ X') : HEq ((F.mapHom a c).map₂ (G.grayProduct₂ ψ φ))
      (G'.grayProduct₂ ((F.mapHom a b).map₂ ψ) ((F.mapHom b c).map₂ φ)) := by
  have hr (Y : f ⟶ f') : HEq ((F.mapHom a c).map ((G.comp a b c).map (Y ×ₘ 𝟙 g)))
      ((G'.comp _ _ _).map ((F.mapHom a b).map Y ×ₘ 𝟙 ((F.mapHom b c).obj g))) :=
    (mapHom_comp_map F Y (𝟙 g)).trans (by rw [(F.mapHom b c).map_id])
  have hl (X : g ⟶ g') : HEq ((F.mapHom a c).map ((G.comp a b c).map (𝟙 f' ×ₘ X)))
      ((G'.comp _ _ _).map (𝟙 ((F.mapHom a b).obj f') ×ₘ (F.mapHom b c).map X)) :=
    (mapHom_comp_map F (𝟙 f') X).trans (by rw [(F.mapHom a b).map_id])
  have h₁ := mapHom_comp_obj F f g
  have h₂ := mapHom_comp_obj F f' g
  have h₃ := mapHom_comp_obj F f' g'
  have hr₂ : HEq ((F.mapHom a c).map₂ ((G.comp a b c).map₂ (ψ ×ₘ 𝟙 (𝟙 g) : (Y ×ₘ 𝟙 g) ⟶ _)))
      ((G'.comp _ _ _).map₂ ((F.mapHom a b).map₂ ψ ×ₘ 𝟙 (𝟙 ((F.mapHom b c).obj g)) :
        ((F.mapHom a b).map Y ×ₘ 𝟙 ((F.mapHom b c).obj g)) ⟶ _)) :=
    (mapHom_comp_map₂ F ψ (𝟙 (𝟙 g))).trans (compMap₂_congr G' rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl
      HEq.rfl HEq.rfl HEq.rfl (heq_of_eq ((F.mapHom b c).map_id g))
      (heq_of_eq ((F.mapHom b c).map_id g)) HEq.rfl (mapHom_id₂ F g))
  have hl₂ : HEq ((F.mapHom a c).map₂ ((G.comp a b c).map₂ (𝟙 (𝟙 f') ×ₘ φ : (𝟙 f' ×ₘ X) ⟶ _)))
      ((G'.comp _ _ _).map₂ (𝟙 (𝟙 ((F.mapHom a b).obj f')) ×ₘ (F.mapHom b c).map₂ φ :
        (𝟙 ((F.mapHom a b).obj f') ×ₘ (F.mapHom b c).map X) ⟶ _)) :=
    (mapHom_comp_map₂ F (𝟙 (𝟙 f')) φ).trans (compMap₂_congr G' rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl
      HEq.rfl (heq_of_eq ((F.mapHom a b).map_id f')) (heq_of_eq ((F.mapHom a b).map_id f'))
      HEq.rfl HEq.rfl (mapHom_id₂ F f') HEq.rfl)
  rw [GrayCategory.grayProduct₂, PrelaxFunctor.map₂_comp]
  refine vcomp_congr G' rfl rfl (heq_of_eq h₁) (heq_of_eq h₃) ?_ ?_ ?_
    ((map₂_whiskerRight_heq _ _ _).trans (Pasting.whiskerRight_heq h₁ h₂ h₃ (hr Y) (hr Y') hr₂
      (hl X)))
    ((map₂_whiskerLeft_heq _ _ _).trans (Pasting.whiskerLeft_heq h₁ h₂ h₃ (hr Y') (hl X) (hl X')
      hl₂)) <;>
  · rw [StrictPseudofunctor.map_comp]
    exact Pasting.comp_heq h₁ h₂ h₃ (hr _) (hl _)

end FurtherTheory.GrayComparison
