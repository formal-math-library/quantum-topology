/-
Expansions by two acting objects.
-/
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Expansions by two acting objects

Let a monoidal category `A` act from the left on a category `M`. A morphism `t : 𝟙_ A ⟶ p ⊗ q`
gives morphisms `m ⟶ p ⊙ₗ (q ⊙ₗ m)`, the expansions along `t`. The coevaluations of duals are the
main case.

* `Published2.Expansion.left t m`: the expansion.
* `Published2.Expansion.left_naturality`, `left_mate`: naturality in `m` and in `p` and `q`.
* `Published2.Expansion.left_tensor`, `left_unit`: the expansions along the coevaluations of a
  tensor product and of the unit object.
-/

namespace Published2.Expansion

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ u₁ v₂ u₂

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction A M]

/-- The expansion `m ⟶ p ⊙ₗ (q ⊙ₗ m)` along `t : 𝟙_ A ⟶ p ⊗ q`. -/
def left {p q : A} (t : 𝟙_ A ⟶ p ⊗ q) (m : M) : m ⟶ p ⊙ₗ (q ⊙ₗ m) :=
  (λₗ m).inv ≫ t ⊵ₗ m ≫ (αₗ p q m).hom

/-- Expansions are natural in the object acted on. -/
@[reassoc]
theorem left_naturality {p q : A} (t : 𝟙_ A ⟶ p ⊗ q) {m m' : M} (f : m ⟶ m') :
    f ≫ left t m' = left t m ≫ p ⊴ₗ (q ⊴ₗ f) := by
  rw [left, left, ← actionUnitIso_inv_naturality_assoc, action_exchange_assoc,
    tensor_actionHomRight]
  simp

/-- A morphism between the first acting objects can be moved to the second acting objects. -/
@[reassoc]
theorem left_mate {p q p' q' : A} (t : 𝟙_ A ⟶ p ⊗ q) (t' : 𝟙_ A ⟶ p' ⊗ q') (f : p ⟶ p')
    (g : q' ⟶ q) (h : t ≫ f ▷ q = t' ≫ p' ◁ g) (m : M) :
    left t m ≫ f ⊵ₗ (q ⊙ₗ m) = left t' m ≫ p' ⊴ₗ (g ⊵ₗ m) := by
  have h1 : (αₗ p q m).hom ≫ f ⊵ₗ (q ⊙ₗ m) = (f ▷ q) ⊵ₗ m ≫ (αₗ p' q m).hom := by simp
  have h2 : (αₗ p' q' m).hom ≫ p' ⊴ₗ (g ⊵ₗ m) = (p' ◁ g) ⊵ₗ m ≫ (αₗ p' q m).hom := by simp
  rw [left, left, Category.assoc, Category.assoc, Category.assoc, Category.assoc, h1, h2,
    ← comp_actionHomLeft_assoc, h, comp_actionHomLeft_assoc]

/-- Two nested expansions along coevaluations are the expansion along the coevaluation of the tensor
product. -/
theorem left_tensor {p q p' q' : A} [ExactPairing p q] [ExactPairing p' q'] (m : M) :
    left (η_ p q) m ≫ p ⊴ₗ left (η_ p' q') (q ⊙ₗ m) =
      left (η_ (p ⊗ p') (q' ⊗ q)) m ≫ (p ⊗ p') ⊴ₗ (αₗ q' q m).hom ≫
        (αₗ p p' (q' ⊙ₗ (q ⊙ₗ m))).hom := by
  have hη : η_ (p ⊗ p') (q' ⊗ q) = η_ p q ≫
      p ◁ ((λ_ q).inv ≫ η_ p' q' ▷ q ≫ (α_ p' q' q).hom) ≫ (α_ p p' (q' ⊗ q)).inv := by
    rw [ExactPairing.tensor_coevaluation]
    monoidal
  have h1 : (α_ p p' (q' ⊗ q)).inv ⊵ₗ m ≫ (αₗ (p ⊗ p') (q' ⊗ q) m).hom ≫
      (p ⊗ p') ⊴ₗ (αₗ q' q m).hom ≫ (αₗ p p' (q' ⊙ₗ (q ⊙ₗ m))).hom =
        (αₗ p (p' ⊗ q' ⊗ q) m).hom ≫ p ⊴ₗ ((αₗ p' (q' ⊗ q) m).hom ≫ p' ⊴ₗ (αₗ q' q m).hom) := by
    rw [← cancel_epi ((α_ p p' (q' ⊗ q)).hom ⊵ₗ m), hom_inv_actionHomLeft_assoc,
      actionHomRight_comp, associator_actionHom_assoc]
    simp
  have h2 : ((λ_ q).inv ≫ η_ p' q' ▷ q ≫ (α_ p' q' q).hom) ⊵ₗ m ≫
      (αₗ p' (q' ⊗ q) m).hom ≫ p' ⊴ₗ (αₗ q' q m).hom = left (η_ p' q') (q ⊙ₗ m) := by
    have h3 : (λ_ q).inv ⊵ₗ m ≫ (αₗ (𝟙_ A) q m).hom = (λₗ (q ⊙ₗ m)).inv := by
      rw [← cancel_mono (λₗ (q ⊙ₗ m)).hom, Category.assoc, ← leftUnitor_actionHom,
        inv_hom_actionHomLeft, Iso.inv_hom_id]
    rw [comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc,
      associator_actionHom, left, ← h3]
    simp
  generalize (λ_ q).inv ≫ η_ p' q' ▷ q ≫ (α_ p' q' q).hom = u at hη h2
  rw [← h2, left, left, hη]
  simp only [comp_actionHomLeft, Category.assoc]
  rw [h1]
  simp

/-- The expansion along the coevaluation of the unit object. -/
theorem left_unit (m : M) :
    left (η_ (𝟙_ A) (𝟙_ A)) m ≫ 𝟙_ A ⊴ₗ (λₗ m).hom = (λₗ m).inv := by
  change ((λₗ m).inv ≫ (ρ_ (𝟙_ A)).inv ⊵ₗ m ≫ _) ≫ _ = _
  rw [Category.assoc, Category.assoc, ← rightUnitor_actionHom, inv_hom_actionHomLeft,
    Category.comp_id]

end Published2.Expansion
