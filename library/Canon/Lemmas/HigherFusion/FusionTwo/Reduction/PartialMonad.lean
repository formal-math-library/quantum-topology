/-
A monad in the second variable of a pseudofunctor of two variables.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MapSquare
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.TransMonad
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Pointwise monads from a monad in one variable

For a pseudofunctor `T` of two variables and an endomorphism `a` of an object `e` with a
multiplication and a unit, the 1-morphisms `T (𝟙 Y, a)` form a pointwise monad on the pseudofunctor
`Y ↦ T (Y, e)`.

* `HigherFusion.Reduction.partialMonad`: this pointwise monad.
-/

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace HigherFusion.Reduction

variable {B : Type u} [Bicategory.{w, v} B] {E : Type u₁} [Bicategory.{w₁, v₁} E] {D : Type u₂}
  [Bicategory.{w₂, v₂} D] (T : B × E ⥤ᵖ D) {e : E} (a : e ⟶ e)

/-- The pseudofunctor `Y ↦ T (Y, e)`. -/
abbrev partialObj (e : E) : B ⥤ᵖ D :=
  (Bicategory.Prod.sectL B e).toPseudofunctor.comp T

/-- The square of `(f, 𝟙)` at `(𝟙, a)`. -/
def prodSquare {X Y : B} (f : X ⟶ Y) :
    ((f ×ₘ 𝟙 e : (X, e) ⟶ (Y, e)) ≫ (𝟙 Y ×ₘ a : (Y, e) ⟶ (Y, e))) ≅
      ((𝟙 X ×ₘ a : (X, e) ⟶ (X, e)) ≫ (f ×ₘ 𝟙 e : (X, e) ⟶ (Y, e))) :=
  Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (λ_ a ≪≫ (ρ_ a).symm)

/-- These squares are natural in the 1-morphism. -/
theorem isNatural_prodSquare {X Y : B} {f g : X ⟶ Y} (η : f ⟶ g) :
    IsNatural (prodSquare a f) (prodSquare a g) (η ×ₘ 𝟙 (𝟙 e)) := by
  unfold IsNatural prodSquare
  refine Prod.ext ?_ ?_ <;> simp

/-- At an identity the square is the identity square. -/
theorem isNatural_prodSquare_id (X : B) :
    IsNatural (prodSquare a (𝟙 X)) (idSquare (𝟙 X ×ₘ a : (X, e) ⟶ (X, e)))
      ((Bicategory.Prod.sectL B e).toPseudofunctor.mapId X).hom := by
  unfold IsNatural prodSquare idSquare
  refine Prod.ext ?_ ?_ <;> simp [unitors_equal]

/-- At a composite the square is the pasted square. -/
theorem isNatural_prodSquare_comp {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsNatural (prodSquare a (f ≫ g)) (pasteSquare (prodSquare a f) (prodSquare a g))
      ((Bicategory.Prod.sectL B e).toPseudofunctor.mapComp f g).hom := by
  unfold IsNatural prodSquare pasteSquare
  refine Prod.ext ?_ ?_ <;> simp

variable (μ : a ≫ a ⟶ a) (η : 𝟙 e ⟶ a)

/-- The squares respect the multiplication and the unit. -/
theorem isMonadNatural_prodSquare {X Y : B} (f : X ⟶ Y) :
    IsMonadNatural (tX := (𝟙 X ×ₘ a : (X, e) ⟶ (X, e))) (tY := (𝟙 Y ×ₘ a : (Y, e) ⟶ (Y, e)))
      ((λ_ (𝟙 X)).hom ×ₘ μ) (𝟙 (𝟙 X) ×ₘ η) ((λ_ (𝟙 Y)).hom ×ₘ μ) (𝟙 (𝟙 Y) ×ₘ η)
      (prodSquare a f) := by
  constructor
  · unfold prodSquare
    refine Prod.ext ?_ ?_
    · simp [unitors_equal]
    · simp [unitors_equal]
  · unfold prodSquare
    refine Prod.ext ?_ ?_
    · simp
    · simp

/-- The pointwise monad `T (𝟙 Y, a)` on `Y ↦ T (Y, e)`. -/
def partialMonad : TransMonad (partialObj T e) where
  t :=
    { app := fun Y => T.map (𝟙 Y ×ₘ a)
      naturality := fun f => mapSquare T (prodSquare a f)
      naturality_naturality := fun θ => isNatural_mapSquare T (isNatural_prodSquare a θ)
      naturality_id := fun X =>
        ((isNatural_mapSquare T (isNatural_prodSquare_id a X)).comp
          (isNatural_mapSquare_id T (𝟙 X ×ₘ a : (X, e) ⟶ (X, e)))).symm
      naturality_comp := fun {X Y Z} f g => by
        have h := ((isNatural_mapSquare T (isNatural_prodSquare_comp a f g)).comp
          (isNatural_mapSquare_comp T (prodSquare a f) (prodSquare a g))).symm
        simp only [pasteSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom] at h
        exact h }
  mul Y := (T.mapComp _ _).inv ≫
    T.map₂ (f := (𝟙 Y ×ₘ a) ≫ (𝟙 Y ×ₘ a)) ((λ_ (𝟙 Y)).hom ×ₘ μ)
  one Y := (T.mapId (Y, e)).inv ≫
    T.map₂ (f := 𝟙 (Y, e)) (g := 𝟙 Y ×ₘ a) (𝟙 (𝟙 Y) ×ₘ η)
  natural f := (isMonadNatural_prodSquare a μ η f).map T

end HigherFusion.Reduction
