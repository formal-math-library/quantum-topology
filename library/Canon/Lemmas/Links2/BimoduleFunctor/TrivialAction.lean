/-
Trivial actions, and bimodule categories with trivial actions.
-/
import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Tactic.Ring

/-!
# Trivial actions

Every monoidal category acts trivially on every category. Two trivial actions can be made a bimodule
category in several ways: for the integers as discrete monoidal category, acting on the category
with one object whose automorphisms are the integers, there is one for every integer `t`.
-/

namespace Published2.TrivialAction

open CategoryTheory MonoidalCategory TensorCat

universe v u

/-- The action from the left on `M` in which every object of `C` acts as the identity. -/
@[implicit_reducible]
def left (C M : Type*) [Category C] [MonoidalCategory C] [Category M] :
    MonoidalLeftAction C M where
  actionObj _ m := m
  actionHomLeft _ _ := 𝟙 _
  actionHomRight _ _ _ g := g
  actionHom _ g := g
  actionAssocIso _ _ _ := Iso.refl _
  actionUnitIso _ := Iso.refl _

/-- The action from the right on `M` in which every object of `D` acts as the identity. -/
@[implicit_reducible]
def right (D M : Type*) [Category D] [MonoidalCategory D] [Category M] :
    MonoidalRightAction D M where
  actionObj m _ := m
  actionHomLeft g _ := g
  actionHomRight _ _ _ _ := 𝟙 _
  actionHom g _ := g
  actionAssocIso _ _ _ := Iso.refl _
  actionUnitIso _ := Iso.refl _

attribute [local instance] left right

/-- Two trivial actions as a bimodule category with identities as middle associators. -/
@[implicit_reducible]
def untwisted (C D M : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
    [MonoidalCategory D] [Category.{v} M] : BimoduleCategory C D M where
  middleAssocIso _ _ _ := Iso.refl _
  middleAssocIso_hom_naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  pentagon_left _ _ m _ := congrArg (𝟙 m ≫ ·) (Category.comp_id (𝟙 m))
  pentagon_right _ m _ _ := congrArg (𝟙 m ≫ ·) (Category.comp_id (𝟙 m)).symm
  triangle_left m _ := Category.comp_id (𝟙 m)
  triangle_right _ m := Category.comp_id (𝟙 m)

/-- The category with one object, whose automorphisms are the integers, as a bimodule category over
the integers on both sides, which act trivially. The middle associator of `a` and `b` is
`t * a * b`. -/
@[implicit_reducible]
def twisted (t : ℤ) : BimoduleCategory (Discrete (Multiplicative ℤ)) (Discrete (Multiplicative ℤ))
    (SingleObj (Multiplicative ℤ)) where
  middleAssocIso a _ b :=
    { hom := .ofAdd (t * a.as.toAdd * b.as.toAdd)
      inv := .ofAdd (-(t * a.as.toAdd * b.as.toAdd))
      hom_inv_id := neg_add_cancel (t * a.as.toAdd * b.as.toAdd)
      inv_hom_id := add_neg_cancel (t * a.as.toAdd * b.as.toAdd) }
  middleAssocIso_hom_naturality := by
    rintro ⟨a⟩ ⟨a'⟩ m m' ⟨b⟩ ⟨b'⟩ f g h
    obtain rfl := Discrete.eq_of_hom f
    obtain rfl := Discrete.eq_of_hom h
    exact mul_comm (G := Multiplicative ℤ) _ _
  pentagon_left := by
    rintro ⟨a⟩ ⟨a'⟩ _ ⟨b⟩
    change (t * a'.toAdd * b.toAdd + t * a.toAdd * b.toAdd) + (0 : ℤ) =
      0 + t * (a.toAdd + a'.toAdd) * b.toAdd
    ring
  pentagon_right := by
    rintro ⟨a⟩ _ ⟨b⟩ ⟨b'⟩
    change (0 : ℤ) + t * a.toAdd * (b.toAdd + b'.toAdd) =
      (t * a.toAdd * b'.toAdd + t * a.toAdd * b.toAdd) + 0
    ring
  triangle_left := by
    rintro _ ⟨b⟩
    change (0 : ℤ) + t * 0 * b.toAdd = 0
    ring
  triangle_right := by
    rintro ⟨a⟩ _
    change (0 : ℤ) + t * a.toAdd * 0 = 0
    ring

/-- The identity functor of a category with trivial left action, with the identity as lineator. -/
@[implicit_reducible]
def idLeft (C M : Type*) [Category C] [MonoidalCategory C] [Category M] : (𝟭 M).LeftLinear C where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  μₗ_comp_δₗ _ _ := Category.comp_id _
  δₗ_comp_μₗ _ _ := Category.comp_id _

/-- The identity functor of a category with trivial right action, with the identity as lineator. -/
@[implicit_reducible]
def idRight (D M : Type*) [Category D] [MonoidalCategory D] [Category M] : (𝟭 M).RightLinear D where
  μᵣ _ _ := 𝟙 _
  δᵣ _ _ := 𝟙 _
  μᵣ_comp_δᵣ _ _ := Category.comp_id _
  δᵣ_comp_μᵣ _ _ := Category.comp_id _

/-- An element of a group as an automorphism of the object of the category of this group. -/
def aut {G : Type*} [Group G] (g : G) (m : SingleObj G) : m ≅ m where
  hom := g
  inv := g⁻¹
  hom_inv_id := inv_mul_cancel g
  inv_hom_id := mul_inv_cancel g

end Published2.TrivialAction
