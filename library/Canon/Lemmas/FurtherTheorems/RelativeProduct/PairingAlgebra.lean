import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Pairing algebras of a braided category

Let `B` be a braided category and `F : B × B ⥤ P` a monoidal functor. A pairing algebra of `B` for
`F` is an algebra `A` of `P` such that the morphisms `x ⊗ y ⟶ 𝟙` of `B` correspond to the morphisms
`F (x, y) ⟶ A`. When `B` and `P` are fusion categories and `F` is fully faithful on pairs, these are
the gluing algebras of `B`, for the reverse braiding (`FurtherTheorems.isGluingAlgebra_iff`).

* `FurtherTheorems.IsPairingAlgebra`: the pairing algebras.
-/

namespace FurtherTheorems

open CategoryTheory MonoidalCategory Functor

/-- The algebra `A` of the monoidal category `P` is a pairing algebra of the braided category `B`
for the monoidal functor `F : B × B ⥤ P`. That is, the morphisms from `x ⊗ y` to the unit object of
`B` correspond to the morphisms from `F (x, y)` to `A`, naturally in `x` and `y`; the unit and the
products of the latter correspond to the unit and the products of the former, where `y` moves past
`x'` by the braiding; and these morphisms generate `A`. -/
def IsPairingAlgebra {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B] {P : Type*}
    [Category* P] [MonoidalCategory P] (F : B × B ⥤ P) [F.Monoidal] (A : P) [MonObj A] : Prop :=
  ∃ φ : ∀ x y : B, (x ⊗ y ⟶ 𝟙_ B) ≃ (F.obj (x, y) ⟶ A),
    (∀ {x x' y y' : B} (a : x ⟶ x') (b : y ⟶ y') (f : x' ⊗ y' ⟶ 𝟙_ B),
      φ x y ((a ⊗ₘ b) ≫ f) = F.map (Prod.mkHom a b) ≫ φ x' y' f) ∧
    LaxMonoidal.ε F ≫ φ (𝟙_ B) (𝟙_ B) (λ_ (𝟙_ B)).hom = MonObj.one ∧
    (∀ {x x' y y' : B} (f : x ⊗ y ⟶ 𝟙_ B) (g : x' ⊗ y' ⟶ 𝟙_ B),
      LaxMonoidal.μ F (x, y) (x', y') ≫
          φ (x ⊗ x') (y ⊗ y') (tensorμ x x' y y' ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ B)).hom) =
        (φ x y f ⊗ₘ φ x' y' g) ≫ MonObj.mul) ∧
    ∀ {Z : P} (u v : A ⟶ Z), (∀ (x y : B) (f : x ⊗ y ⟶ 𝟙_ B), φ x y f ≫ u = φ x y f ≫ v) → u = v

end FurtherTheorems
