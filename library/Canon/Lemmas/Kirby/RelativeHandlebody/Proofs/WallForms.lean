/-
Integral forms of the morphisms of relative 2-handlebodies that are glued along walls.
-/
import Canon.Kirby.HandlebodyCategory
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Inertia.Squares
import Mathlib.Algebra.Category.Grp.Basic

/-!
# Forms that are glued along walls

A composite of relative 2-handlebodies consists of the two parts and of the wall between them, a
3-dimensional handlebody.  The second homology of the composite contains that of the parts, as the
classes that do not pass the wall, and the intersection form restricts to the forms of the parts.
This file states these properties for an assignment of integral forms to the morphisms of
`Kirby.HandlebodyCat`, so that algebraic consequences can be drawn.

## Main definitions

* `Kirby.HandlebodyCat.WallForms`: integral forms that are glued along walls.
* `Kirby.HandlebodyCat.WallForms.HasSignature`: the signature of one of the forms.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.HandlebodyCat

/-- Integral forms for the morphisms of `Kirby.HandlebodyCat` that are glued along walls, as the
intersection forms on the second homology are. -/
structure WallForms where
  /-- The group of 2-dimensional classes. -/
  cycles {X Y : HandlebodyCat} (f : X ⟶ Y) : AddCommGrpCat.{0}
  /-- The intersection form. -/
  form {X Y : HandlebodyCat} (f : X ⟶ Y) : LinearMap.BilinForm ℤ (cycles f)
  /-- The classes of the 3-dimensional handlebody at the top that bound in `f`. -/
  top {X Y : HandlebodyCat} (f : X ⟶ Y) : Submodule ℤ (Fin Y.genus → ℤ)
  /-- The classes of the 3-dimensional handlebody at the bottom that bound in `f`. -/
  bottom {X Y : HandlebodyCat} (f : X ⟶ Y) : Submodule ℤ (Fin X.genus → ℤ)
  /-- The classes of the first part of a composite. -/
  below {X Y Z : HandlebodyCat} (f : X ⟶ Y) (g : Y ⟶ Z) : cycles f →ₗ[ℤ] cycles (f ≫ g)
  /-- The classes of the second part of a composite. -/
  above {X Y Z : HandlebodyCat} (f : X ⟶ Y) (g : Y ⟶ Z) : cycles g →ₗ[ℤ] cycles (f ≫ g)
  /-- The section of a class with the wall. -/
  wall {X Y Z : HandlebodyCat} (f : X ⟶ Y) (g : Y ⟶ Z) : cycles (f ≫ g) →ₗ[ℤ] (Fin Y.genus → ℤ)
  form_comm {X Y : HandlebodyCat} (f : X ⟶ Y) (x y : cycles f) : form f x y = form f y x
  subsingleton_id : Subsingleton (cycles (𝟙 (𝟙_ HandlebodyCat)))
  injective {X Y Z : HandlebodyCat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Function.Injective ((below f g).coprod (above f g))
  exact {X Y Z : HandlebodyCat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    LinearMap.range ((below f g).coprod (above f g)) = LinearMap.ker (wall f g)
  range_wall {X Y Z : HandlebodyCat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    LinearMap.range (wall f g) = top f ⊓ bottom g
  form_below {X Y Z : HandlebodyCat} (f : X ⟶ Y) (g : Y ⟶ Z) (x y : cycles f) :
    form (f ≫ g) (below f g x) (below f g y) = form f x y
  form_above {X Y Z : HandlebodyCat} (f : X ⟶ Y) (g : Y ⟶ Z) (x y : cycles g) :
    form (f ≫ g) (above f g x) (above f g y) = form g x y
  form_below_above {X Y Z : HandlebodyCat} (f : X ⟶ Y) (g : Y ⟶ Z) (x : cycles f) (y : cycles g) :
    form (f ≫ g) (below f g x) (above f g y) = 0
  /-- How a class in the radical of the first part meets a class depends only on the section of
  the latter with the wall. -/
  form_below_eq {X Y Z Z' : HandlebodyCat} (f : X ⟶ Y) (g : Y ⟶ Z) (g' : Y ⟶ Z') (x : cycles f)
    (hx : ∀ y, form f x y = 0) (y : cycles (f ≫ g)) (y' : cycles (f ≫ g'))
    (h : wall f g y = wall f g' y') :
    form (f ≫ g) (below f g x) y = form (f ≫ g') (below f g' x) y'

namespace WallForms

open HandleCalculus.Wall

/-- The form of `f` has the signature `σ`: the numbers of its positive and of its negative squares
differ by `σ`. -/
def HasSignature (G : WallForms) {X Y : HandlebodyCat} (f : X ⟶ Y) (σ : ℤ) : Prop :=
  ∃ p q : ℕ, HasSquares (G.form f) p q ∧ (p : ℤ) - q = σ

end WallForms

end Kirby.HandlebodyCat
