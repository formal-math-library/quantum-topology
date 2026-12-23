/-
The module category of a bicharacter over a discrete monoidal category.
-/
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.SingleObj

/-!
# The module category of a bicharacter

A bicharacter `ψ : G × G → A` of a commutative group `G` is a cocycle. The discrete monoidal
category `G` acts trivially on the category with one object and the automorphism group `A`, with
the associativity constraint `ψ`.
-/

namespace Published2.Bicharacter

open CategoryTheory MonoidalCategory

variable {G A : Type} [CommGroup G] [CommGroup A] (ψ : G →* G →* A)

/-- A bicharacter `ψ` of `G` with values in `A` makes the category with one object and the
automorphism group `A` a module category over the discrete monoidal category `G`: the action is
trivial, and its associativity constraint is the cocycle `ψ`. -/
@[instance_reducible]
def action : MonoidalLeftAction (Discrete G) (SingleObj A) where
  actionObj _ m := m
  actionHomLeft _ m := 𝟙 m
  actionHomRight _ _ _ g := g
  actionAssocIso c d m :=
    { hom := (ψ c.as d.as : A)
      inv := ((ψ c.as d.as)⁻¹ : A)
      hom_inv_id := inv_mul_cancel (ψ c.as d.as)
      inv_hom_id := mul_inv_cancel (ψ c.as d.as) }
  actionUnitIso m := Iso.refl m
  actionHomRight_id _ _ := rfl
  id_actionHomLeft _ _ := rfl
  actionHom_comp _ _ g₁ g₂ := by simp
  actionAssocIso_hom_naturality {c₁ c₂ c₃ c₄ _ _} f g h := by
    obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
    obtain rfl := Discrete.ext (Discrete.eq_of_hom g)
    change ψ c₁.as c₃.as * (h * 1) = h * 1 * 1 * ψ c₁.as c₃.as
    simp [mul_comm]
  actionUnitIso_hom_naturality f := (Category.id_comp f).trans (Category.comp_id f).symm
  whiskerLeft_actionHomLeft c {d d'} f m := by
    obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
    change (1 : A) = (ψ c.as d.as)⁻¹ * 1 * ψ c.as d.as
    simp
  whiskerRight_actionHomLeft {c c'} d f m := by
    obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
    change (1 : A) = (ψ c.as d.as)⁻¹ * 1 * ψ c.as d.as
    simp
  associator_actionHom c₁ c₂ c₃ m := by
    change ψ c₂.as c₃.as * ψ c₁.as (c₂.as * c₃.as) * 1 = ψ c₁.as c₂.as * ψ (c₁.as * c₂.as) c₃.as
    simp [mul_comm, mul_left_comm]
  leftUnitor_actionHom c m := by
    change (1 : A) = 1 * ψ 1 c.as
    simp
  rightUnitor_actionHom c m := by
    change (1 : A) = 1 * ψ c.as 1
    simp

/-- An element of a commutative group `G`, as a central object of the discrete monoidal category
`G`. -/
def central (z : G) : Center (Discrete G) :=
  ⟨Discrete.mk z,
    { β := fun c => Discrete.eqToIso (mul_comm z c.as)
      monoidal := fun _ _ => Subsingleton.elim _ _
      naturality := fun _ => Subsingleton.elim _ _ }⟩

end Published2.Bicharacter
