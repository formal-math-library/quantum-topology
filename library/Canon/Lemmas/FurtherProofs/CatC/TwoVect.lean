/-
Bicategories of 2-vector spaces.
-/
import Canon.Lemmas.FurtherProofs.CatC.SimpleBasis
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
# 2-vector spaces

A bicategory consists of 2-vector spaces when it has an object whose endomorphisms are the finite
dimensional vector spaces and of which every object is a finite sum.

## Main definitions

* `FurtherProofs.CatC.scalar u z`: the action of a scalar on a morphism `u` out of the unit.
* `FurtherProofs.CatC.IsTwoVect e`: the bicategory consists of finite sums of `e`.
-/

open CategoryTheory CategoryTheory.Limits Bicategory

universe w v u

namespace FurtherProofs.CatC

variable {B : Type u} [Bicategory.{w, v} B] {e : B} [Preadditive (e ⟶ e)] [Linear ℂ (e ⟶ e)]

/-- The action of a scalar on a morphism out of `e`. -/
def scalar {a : B} (u : e ⟶ a) (z : ℂ) : u ⟶ u :=
  (λ_ u).inv ≫ (z • 𝟙 (𝟙 e)) ▷ u ≫ (λ_ u).hom

variable (e)

/-- The endomorphisms of `e` are the finite-dimensional vector spaces and every object is a finite
sum of copies of `e`, in a bicategory with adjoints whose categories of morphisms have finite
coproducts. -/
structure IsTwoVect : Prop where
  /-- The endomorphisms of `e` are the finite-dimensional vector spaces. -/
  isSimpleBasis : IsSimpleBasis fun _ : Unit => 𝟙 e
  /-- Every morphism has a right adjoint. -/
  isLeftAdjoint : ∀ {a b : B} (f : a ⟶ b), IsLeftAdjoint f
  /-- Every morphism has a left adjoint. -/
  isRightAdjoint : ∀ {a b : B} (f : a ⟶ b), IsRightAdjoint f
  /-- The categories of morphisms have finite coproducts. -/
  hasFiniteCoproducts : ∀ a b : B, HasFiniteCoproducts (a ⟶ b)
  /-- Every object is a finite sum of copies of `e`. -/
  exists_sum : ∀ a : B, ∃ (n : ℕ) (i : Fin n → (e ⟶ a)) (p : Fin n → (a ⟶ e)),
    (∀ s, Nonempty (i s ≫ p s ≅ 𝟙 e)) ∧ (∀ s t, s ≠ t → Nonempty (IsInitial (i s ≫ p t))) ∧
      ∃ c : ∀ s, p s ≫ i s ⟶ 𝟙 a, Nonempty (IsColimit (Cofan.mk (𝟙 a) c))

end FurtherProofs.CatC
