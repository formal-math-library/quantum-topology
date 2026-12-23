import Canon.CategoryTheory.Monoidal.TensorCategory.Semigroup
import Mathlib.CategoryTheory.SingleObj

/-!
# Examples of semigroup categories

Monoidal categories, commutative groups as categories with one object, and the first projection of
any category.
-/

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.SemigroupCategory

universe v u

/-- A monoidal category, without its unit, is a semigroup category. -/
@[implicit_reducible]
def ofMonoidal (C : Type u) [Category.{v} C] [MonoidalCategory C] : SemigroupCategory C where
  tensor := MonoidalCategory.tensor C
  associator := α_
  associator_naturality := MonoidalCategory.associator_naturality
  pentagon W X Y Z := by
    have h := MonoidalCategory.pentagon W X Y Z
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h

/-- A commutative group `A`, as the category with one object, with the multiplication of `A` as
tensor product of morphisms and `1` as associativity constraint. -/
@[implicit_reducible]
def ofCommGroup (A : Type) [CommGroup A] : SemigroupCategory (SingleObj A) where
  tensor :=
    { obj _ := SingleObj.star A
      map f := (f.1 * f.2 : A)
      map_id _ := mul_one (1 : A)
      map_comp f g := mul_mul_mul_comm (g.1 : A) f.1 g.2 f.2 }
  associator _ _ _ := Iso.refl _
  associator_naturality f g h :=
    (Category.comp_id _).trans ((mul_assoc (f : A) g h).trans (Category.id_comp _).symm)
  pentagon _ _ _ _ := by
    change ((1 * 1 : A) * 1) * (1 * 1) = 1 * 1
    simp

/-- The first projection `(X, Y) ↦ X` is a tensor product, with identities as associativity
constraint. -/
@[implicit_reducible]
def fst (C : Type u) [Category.{v} C] : SemigroupCategory C where
  tensor := Prod.fst C C
  associator X _ _ := Iso.refl X
  associator_naturality f _ _ := (Category.comp_id f).trans (Category.id_comp f).symm
  pentagon _ _ _ _ := Category.id_comp _

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensoring with the unit of a monoidal category on the left is an equivalence. -/
theorem isEquivalence_tensorUnit_left :
    (Prod.sectR (𝟙_ C) C ⋙ (ofMonoidal C).tensor).IsEquivalence :=
  Functor.isEquivalence_of_iso (F := 𝟭 C) (NatIso.ofComponents (fun X => (λ_ X).symm) fun f =>
    (leftUnitor_inv_naturality f).trans (by rw [← id_tensorHom]; rfl))

/-- Tensoring with the unit of a monoidal category on the right is an equivalence. -/
theorem isEquivalence_tensorUnit_right :
    (Prod.sectL C (𝟙_ C) ⋙ (ofMonoidal C).tensor).IsEquivalence :=
  Functor.isEquivalence_of_iso (F := 𝟭 C) (NatIso.ofComponents (fun X => (ρ_ X).symm) fun f =>
    (rightUnitor_inv_naturality f).trans (by rw [← tensorHom_id]; rfl))

end CategoryTheory.SemigroupCategory
