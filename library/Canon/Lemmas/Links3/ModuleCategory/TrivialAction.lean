/-
The trivial action of a monoidal category on a category.
-/
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Trivial actions

Every monoidal category `C` acts on every category `X` by `c ⊙ₗ x = x`. For these actions every
functor is a module functor. They are used to test notions about module functors.
-/

namespace Published3.TrivialAction

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ v₂ v₃ u₁ u₂ u₃

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]

/-- The trivial left action of a monoidal category: `c ⊙ₗ x = x`. -/
@[instance_reducible]
def leftAction (X : Type u₂) [Category.{v₂} X] : MonoidalLeftAction C X where
  actionObj _ x := x
  actionHomLeft _ x := 𝟙 x
  actionHomRight _ _ _ g := g
  actionHom _ g := g
  actionAssocIso _ _ x := Iso.refl x
  actionUnitIso x := Iso.refl x

/-- Every functor is a module functor for the trivial actions, with identities as structure
isomorphisms. -/
@[instance_reducible]
def leftLinear {X : Type u₂} [Category.{v₂} X] {Y : Type u₃} [Category.{v₃} Y] (F : X ⥤ Y) :
    letI := leftAction C X
    letI := leftAction C Y
    F.LeftLinear C :=
  letI := leftAction C X
  letI := leftAction C Y
  { μₗ := fun _ x => 𝟙 (F.obj x)
    δₗ := fun _ x => 𝟙 (F.obj x)
    μₗ_naturality_left := fun {_ _} _ x => by
      change 𝟙 (F.obj x) ≫ 𝟙 (F.obj x) = 𝟙 (F.obj x) ≫ F.map (𝟙 x)
      simp
    μₗ_naturality_right := fun _ {x y} f => by
      change F.map f ≫ 𝟙 (F.obj y) = 𝟙 (F.obj x) ≫ F.map f
      simp
    μₗ_associativity := fun _ _ x => by
      change 𝟙 (F.obj x) ≫ F.map (𝟙 x) = 𝟙 (F.obj x) ≫ 𝟙 (F.obj x) ≫ 𝟙 (F.obj x)
      simp
    μₗ_unitality := fun x => by
      change 𝟙 (F.obj x) = 𝟙 (F.obj x) ≫ F.map (𝟙 x)
      simp
    δₗ_naturality_left := fun {_ _} _ x => by
      change F.map (𝟙 x) ≫ 𝟙 (F.obj x) = 𝟙 (F.obj x) ≫ 𝟙 (F.obj x)
      simp
    δₗ_naturality_right := fun _ {x y} f => by
      change F.map f ≫ 𝟙 (F.obj y) = 𝟙 (F.obj x) ≫ F.map f
      simp
    δₗ_associativity := fun _ _ x => by
      change 𝟙 (F.obj x) ≫ 𝟙 (F.obj x) = F.map (𝟙 x) ≫ 𝟙 (F.obj x) ≫ 𝟙 (F.obj x)
      simp
    δₗ_unitality_inv := fun x => by
      change 𝟙 (F.obj x) = F.map (𝟙 x) ≫ 𝟙 (F.obj x)
      simp
    μₗ_comp_δₗ := fun _ x => Category.id_comp (𝟙 (F.obj x))
    δₗ_comp_μₗ := fun _ x => Category.id_comp (𝟙 (F.obj x)) }

end Published3.TrivialAction
