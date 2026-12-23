/-
Composites of cells in a linear Gray category with duals.
-/
import Canon.CategoryTheory.Tricategory.Gray
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Composites of cells in a linear Gray category with duals

In a linear Gray category the horizontal composite and the Gray product of 3-morphisms are bilinear.
With duals the Z-shaped and the straight 2-morphism of a 1-morphism are composites of folds and
identities.

## Main results

* `FurtherNotions.GrayDuals.isBilinearMap_hcomp`, `FurtherNotions.GrayDuals.isBilinearMap_grayProduct₂`.
* `FurtherNotions.GrayDuals.zorro_eq_comp`, `FurtherNotions.GrayDuals.straight_eq_cast`.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace FurtherNotions.GrayDuals

/-- A 1-cell of a strict 2-category with its ends written otherwise. -/
theorem cast_hom {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {x x' y y' : B}
    (h : x = x') (h' : y = y') (e : (x ⟶ y) = (x' ⟶ y')) (f : x ⟶ y) :
    cast e f = eqToHom h.symm ≫ f ≫ eqToHom h' := by
  subst h h'
  simp

variable (G : GrayCategory.{w, v, u, u₀}) {a b c : G.Obj}

/-- A 1-morphism followed by an identity. -/
theorem obj_id (f : G.Hom a b) : (G.comp a b b).obj (f, G.id b) = f :=
  congrArg (fun F : G.Hom a b ⥤ᵖ G.Hom a b => F.obj f) (G.comp_id a b)

/-- An identity followed by a 1-morphism. -/
theorem id_obj (f : G.Hom a b) : (G.comp a a b).obj (G.id a, f) = f :=
  congrArg (fun F : G.Hom a b ⥤ᵖ G.Hom a b => F.obj f) (G.id_comp a b)

/-- The Gray product of a 2-morphism with an identity. -/
theorem grayProduct_id {f f' : G.Hom a b} (X : f ⟶ f') (g : G.Hom b c) :
    G.grayProduct X (𝟙 g) = (G.comp a b c).map (X ×ₘ 𝟙 g) := by
  obtain ⟨e, -⟩ := (G.comp_isCubical a b c).1 (f', g)
  rw [GrayCategory.grayProduct, show (𝟙 f' ×ₘ 𝟙 g) = 𝟙 (f', g) from rfl, e, Strict.comp_id]

/-- The Gray product of an identity with a 2-morphism. -/
theorem id_grayProduct (f : G.Hom a b) {g g' : G.Hom b c} (Y : g ⟶ g') :
    G.grayProduct (𝟙 f) Y = (G.comp a b c).map (𝟙 f ×ₘ Y) := by
  obtain ⟨e, -⟩ := (G.comp_isCubical a b c).1 (f, g)
  rw [GrayCategory.grayProduct, show (𝟙 f ×ₘ 𝟙 g) = 𝟙 (f, g) from rfl, e, Strict.id_comp]

/-- The Z of `f` is the fold of `f` beside `f`, followed by the dagger of the fold of `f#` beside
`f`. -/
theorem zorro_eq_comp (P : ∀ a b, StrictPivotal (G.Hom a b))
    (sharp : ∀ {a b : G.Obj}, G.Hom a b → G.Hom b a)
    (fold : ∀ {a b : G.Obj} (f : G.Hom a b), G.id b ⟶ (G.comp b a b).obj (sharp f, f))
    (sharp_sharp : ∀ {a b : G.Obj} (f : G.Hom a b), sharp (sharp f) = f) (f : G.Hom a b) :
    ∃ (h₁ : sharp (sharp f) = f) (h₂ : (G.comp a b b).obj (f, (G.comp b a b).obj (sharp f, f)) =
      (G.comp a a b).obj ((G.comp a b a).obj (f, sharp f), f)),
      G.zorro P sharp fold sharp_sharp f =
        cast (congrArg (fun g => (G.comp a b b).obj (f, G.id b) ⟶ g) h₂)
            (G.grayProduct (𝟙 f) (fold f)) ≫
          G.grayProduct (cast (congrArg (fun g => (G.comp a b a).obj (g, sharp f) ⟶ G.id a) h₁)
            ((P a a).dual (fold (sharp f)))) (𝟙 f) := by
  have h₂ : (G.comp a b b).obj (f, (G.comp b a b).obj (sharp f, f)) =
      (G.comp a a b).obj ((G.comp a b a).obj (f, sharp f), f) :=
    (congrArg (fun F : (G.Hom a b × G.Hom b a) × G.Hom a b ⥤ᵖ G.Hom a b =>
      F.obj ((f, sharp f), f)) (G.assoc a b a b)).symm
  refine ⟨sharp_sharp f, h₂, ?_⟩
  rw [cast_hom rfl h₂, cast_hom (congrArg (fun g => (G.comp a b a).obj (g, sharp f))
    (sharp_sharp f)) rfl, id_grayProduct, grayProduct_id, eqToHom_refl, eqToHom_refl,
    Strict.id_comp, Strict.comp_id, Strict.assoc]
  rfl

/-- The straight 2-morphism of `f` is its identity. -/
theorem straight_eq_cast (f : G.Hom a b) : ∃ (h₁ : f = (G.comp a b b).obj (f, G.id b))
    (h₂ : f = (G.comp a a b).obj (G.id a, f)),
    eqToHom ((obj_id G f).trans (id_obj G f).symm) =
      cast (congrArg₂ (fun x y : G.Hom a b => (x ⟶ y)) h₁ h₂) (𝟙 f) := by
  refine ⟨(obj_id G f).symm, (id_obj G f).symm, ?_⟩
  rw [cast_hom (obj_id G f).symm (id_obj G f).symm, Strict.id_comp, eqToHom_trans]

section Linear

variable {G} {k : Type uk} [Field k] [∀ a b (f g : G.Hom a b), Preadditive (f ⟶ g)]
  [∀ a b (f g : G.Hom a b), Linear k (f ⟶ g)] (h : G.IsLinear k)
include h

/-- Horizontal composition of 3-morphisms is bilinear. -/
theorem isBilinearMap_hcomp {f g l : G.Hom a b} (X X' : f ⟶ g) (Y Y' : g ⟶ l) :
    IsBilinearMap k fun (φ : X ⟶ X') (ψ : Y ⟶ Y') => φ ▷ Y ≫ X' ◁ ψ where
  add_left _ _ _ := by rw [(h.whiskerRight X X' Y).map_add, Preadditive.add_comp]
  smul_left _ _ _ := by rw [(h.whiskerRight X X' Y).map_smul, Linear.smul_comp]
  add_right _ _ _ := by rw [(h.whiskerLeft X' Y Y').map_add, Preadditive.comp_add]
  smul_right _ _ _ := by rw [(h.whiskerLeft X' Y Y').map_smul, Linear.comp_smul]

/-- The Gray product of 3-morphisms is bilinear. -/
theorem isBilinearMap_grayProduct₂ {f f' : G.Hom a b} {g g' : G.Hom b c} (X X' : f ⟶ f')
    (Y Y' : g ⟶ g') :
    IsBilinearMap k fun (φ : X ⟶ X') (ψ : Y ⟶ Y') => G.grayProduct₂ φ ψ := by
  have hl (φ φ' : X ⟶ X') := (h.compRight a g).map₂_add φ φ'
  have hl' (r : k) (φ : X ⟶ X') := (h.compRight a g).map₂_smul r φ
  have hr (ψ ψ' : Y ⟶ Y') := (h.compLeft c f').map₂_add ψ ψ'
  have hr' (r : k) (ψ : Y ⟶ Y') := (h.compLeft c f').map₂_smul r ψ
  have hb := isBilinearMap_hcomp h ((G.comp a b c).map (X ×ₘ 𝟙 g))
    ((G.comp a b c).map (X' ×ₘ 𝟙 g)) ((G.comp a b c).map (𝟙 f' ×ₘ Y))
    ((G.comp a b c).map (𝟙 f' ×ₘ Y'))
  exact ⟨fun φ φ' ψ => (congrArg (· ▷ _ ≫ _) (hl φ φ')).trans (hb.add_left _ _ _),
    fun r φ ψ => (congrArg (· ▷ _ ≫ _) (hl' r φ)).trans (hb.smul_left _ _ _),
    fun φ ψ ψ' => (congrArg (_ ≫ _ ◁ ·) (hr ψ ψ')).trans (hb.add_right _ _ _),
    fun r φ ψ => (congrArg (_ ≫ _ ◁ ·) (hr' r ψ)).trans (hb.smul_right _ _ _)⟩

end Linear

end FurtherNotions.GrayDuals
