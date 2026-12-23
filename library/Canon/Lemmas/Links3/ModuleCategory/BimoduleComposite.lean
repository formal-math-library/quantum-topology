/-
Composites of functors of bimodule categories.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic

/-!
# Composites of functors of bimodule categories

If two functors commute with the left actions of `A` and the right actions of `B` and respect the
middle associativity isomorphisms, then so does their composite.
-/

namespace Published3

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.OplaxLeftLinear Functor.OplaxRightLinear

variable {A B X Y Z : Type*} [Category A] [MonoidalCategory A] [Category B] [MonoidalCategory B]
  [Category X] [Category Y] [Category Z] [MonoidalLeftAction A X] [MonoidalRightAction B X]
  [MonoidalLeftAction A Y] [MonoidalRightAction B Y] [MonoidalLeftAction A Z]
  [MonoidalRightAction B Z]

/-- The composite of two functors that respect the middle associativity isomorphisms respects
them. -/
theorem bimoduleFunctor_middle_comp {F : X ⥤ Y} {G : Y ⥤ Z} [F.LeftLinear A] [F.RightLinear B]
    [G.LeftLinear A] [G.RightLinear B]
    {mX : ∀ (a : A) (x : X) (b : B), (a ⊙ₗ x) ⊙ᵣ b ≅ a ⊙ₗ (x ⊙ᵣ b)}
    {mY : ∀ (a : A) (y : Y) (b : B), (a ⊙ₗ y) ⊙ᵣ b ≅ a ⊙ₗ (y ⊙ᵣ b)}
    {mZ : ∀ (a : A) (z : Z) (b : B), (a ⊙ₗ z) ⊙ᵣ b ≅ a ⊙ₗ (z ⊙ᵣ b)}
    (hF : ∀ (a : A) (x : X) (b : B),
      F.map (mX a x b).hom ≫ δₗ F a (x ⊙ᵣ b) ≫ a ⊴ₗ δᵣ F x b =
        δᵣ F (a ⊙ₗ x) b ≫ δₗ F a x ⊵ᵣ b ≫ (mY a (F.obj x) b).hom)
    (hG : ∀ (a : A) (y : Y) (b : B),
      G.map (mY a y b).hom ≫ δₗ G a (y ⊙ᵣ b) ≫ a ⊴ₗ δᵣ G y b =
        δᵣ G (a ⊙ₗ y) b ≫ δₗ G a y ⊵ᵣ b ≫ (mZ a (G.obj y) b).hom)
    (a : A) (x : X) (b : B) :
    (F ⋙ G).map (mX a x b).hom ≫ δₗ (F ⋙ G) a (x ⊙ᵣ b) ≫ a ⊴ₗ δᵣ (F ⋙ G) x b =
      δᵣ (F ⋙ G) (a ⊙ₗ x) b ≫ δₗ (F ⋙ G) a x ⊵ᵣ b ≫ (mZ a (G.obj (F.obj x)) b).hom := by
  change G.map (F.map (mX a x b).hom) ≫ (G.map (δₗ F a (x ⊙ᵣ b)) ≫ δₗ G a (F.obj (x ⊙ᵣ b))) ≫
      a ⊴ₗ (G.map (δᵣ F x b) ≫ δᵣ G (F.obj x) b) =
    (G.map (δᵣ F (a ⊙ₗ x) b) ≫ δᵣ G (F.obj (a ⊙ₗ x)) b) ≫
      (G.map (δₗ F a x) ≫ δₗ G a (F.obj x)) ⊵ᵣ b ≫ (mZ a (G.obj (F.obj x)) b).hom
  have h := congrArg (fun f => G.map f ≫ δₗ G a (F.obj x ⊙ᵣ b) ≫ a ⊴ₗ δᵣ G (F.obj x) b) (hF a x b)
  simp only [Functor.map_comp, Category.assoc, hG, δₗ_naturality_right_assoc] at h
  simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc, h, δᵣ_naturality_left_assoc]

end Published3
