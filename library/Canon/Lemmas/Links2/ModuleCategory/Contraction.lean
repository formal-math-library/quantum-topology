/-
Contractions of two acting objects.
-/
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Contractions of two acting objects

Let a monoidal category `D` act from the right on a category `M`. A morphism `t : p ⊗ q ⟶ 𝟙_ D`
gives morphisms `(m ⊙ᵣ p) ⊙ᵣ q ⟶ m`, the contractions along `t`. The evaluations of duals are the
main case.

* `Published2.Contraction.right t m`: the contraction.
* `Published2.Contraction.right_nested`: two nested contractions are one contraction.
-/

namespace Published2.Contraction

open CategoryTheory MonoidalCategory MonoidalRightAction

universe v₁ u₁ v₂ u₂

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction D M]

/-- The contraction `(m ⊙ᵣ p) ⊙ᵣ q ⟶ m` along `t : p ⊗ q ⟶ 𝟙_ D`. -/
def right {p q : D} (t : p ⊗ q ⟶ 𝟙_ D) (m : M) : (m ⊙ᵣ p) ⊙ᵣ q ⟶ m :=
  (αᵣ m p q).inv ≫ m ⊴ᵣ t ≫ (ρᵣ m).hom

/-- Contractions are natural in the object acted on. -/
@[reassoc]
theorem right_naturality {p q : D} (t : p ⊗ q ⟶ 𝟙_ D) {m m' : M} (f : m ⟶ m') :
    (f ⊵ᵣ p) ⊵ᵣ q ≫ right t m' = right t m ≫ f := by
  rw [right, right, Category.assoc, Category.assoc, actionUnitIso_hom_naturality,
    action_exchange_assoc, actionHomLeft_tensor]
  simp

/-- A morphism between the first acting objects can be moved to the second acting objects. -/
@[reassoc]
theorem right_mate {p q p' q' : D} (t : p ⊗ q ⟶ 𝟙_ D) (t' : p' ⊗ q' ⟶ 𝟙_ D) (f : p ⟶ p')
    (g : q' ⟶ q) (h : f ▷ q' ≫ t' = p ◁ g ≫ t) (m : M) :
    (m ⊴ᵣ f) ⊵ᵣ q' ≫ right t' m = (m ⊙ᵣ p) ⊴ᵣ g ≫ right t m := by
  have h1 : (m ⊴ᵣ f) ⊵ᵣ q' ≫ (αᵣ m p' q').inv = (αᵣ m p q').inv ≫ m ⊴ᵣ (f ▷ q') := by simp
  have h2 : (m ⊙ᵣ p) ⊴ᵣ g ≫ (αᵣ m p q).inv = (αᵣ m p q').inv ≫ m ⊴ᵣ (p ◁ g) := by simp
  rw [right, right, reassoc_of% h1, reassoc_of% h2, ← actionHomRight_comp_assoc, h,
    actionHomRight_comp_assoc]

/-- A morphism to the second acting object can be put into the contraction. -/
@[reassoc]
theorem actionHomRight_right {p q q' : D} (t : p ⊗ q ⟶ 𝟙_ D) (s : q' ⟶ q) (m : M) :
    (m ⊙ᵣ p) ⊴ᵣ s ≫ right t m = right (p ◁ s ≫ t) m := by
  simp [right]

/-- The pentagon for a right action. -/
private theorem assoc_inv (m : M) (a b c : D) :
    (αᵣ m a b).inv ⊵ᵣ c ≫ (αᵣ m (a ⊗ b) c).inv ≫ m ⊴ᵣ (α_ a b c).hom =
      (αᵣ (m ⊙ᵣ a) b c).inv ≫ (αᵣ m a (b ⊗ c)).inv := by
  rw [← cancel_mono ((αᵣ m a (b ⊗ c)).hom ≫ (αᵣ (m ⊙ᵣ a) b c).hom), Category.assoc,
    Category.assoc, actionHom_associator, Iso.inv_hom_id_assoc, inv_hom_actionHomLeft]
  simp

/-- Two nested contractions are one contraction along the nested morphism. -/
theorem right_nested {p q p' q' : D} (t : p ⊗ q ⟶ 𝟙_ D) (t' : p' ⊗ q' ⟶ 𝟙_ D) (m : M) :
    right t' (m ⊙ᵣ p) ⊵ᵣ q ≫ right t m =
      ((αᵣ m p p').inv ⊵ᵣ q') ⊵ᵣ q ≫ (αᵣ (m ⊙ᵣ (p ⊗ p')) q' q).inv ≫
        right ((α_ p p' (q' ⊗ q)).hom ≫ p ◁ (α_ p' q' q).inv ≫ p ◁ t' ▷ q ≫
          p ◁ (λ_ q).hom ≫ t) m := by
  have h1 : right t' (m ⊙ᵣ p) = (αᵣ (m ⊙ᵣ p) p' q').inv ≫ (αᵣ m p (p' ⊗ q')).inv ≫
      m ⊴ᵣ (p ◁ t' ≫ (ρ_ p).hom) := by simp [right]
  have h2 {s s' : D} (f : s ⟶ s') {z : M} (g : m ⊙ᵣ (s' ⊗ q) ⟶ z) :
      (m ⊴ᵣ f) ⊵ᵣ q ≫ (αᵣ m s' q).inv ≫ g = (αᵣ m s q).inv ≫ m ⊴ᵣ (f ▷ q) ≫ g := by simp
  have h3 : ((αᵣ m p p').inv ⊵ᵣ q') ⊵ᵣ q ≫ (αᵣ (m ⊙ᵣ (p ⊗ p')) q' q).inv ≫
      (αᵣ m (p ⊗ p') (q' ⊗ q)).inv =
        (αᵣ (m ⊙ᵣ p) p' q').inv ⊵ᵣ q ≫ (αᵣ m p (p' ⊗ q')).inv ⊵ᵣ q ≫
          (αᵣ m (p ⊗ p' ⊗ q') q).inv ≫ m ⊴ᵣ ((α_ p (p' ⊗ q') q).hom ≫ p ◁ (α_ p' q' q).hom ≫
            (α_ p p' (q' ⊗ q)).inv) := by
    rw [← assoc_inv, ← comp_actionHomLeft_assoc, ← comp_actionHomLeft_assoc, ← assoc_inv]
    simp only [comp_actionHomLeft, Category.assoc, h2]
    rw [← actionHomRight_comp]
    congr 4
    monoidal
  have h4 : (p ◁ t' ≫ (ρ_ p).hom) ▷ q =
      (α_ p (p' ⊗ q') q).hom ≫ p ◁ t' ▷ q ≫ p ◁ (λ_ q).hom := by simp
  rw [h1, right, right, comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc, h2,
    h4]
  simp only [← Category.assoc] at h3
  simp only [← Category.assoc]
  rw [h3]
  simp only [Category.assoc]
  simp only [← actionHomRight_comp_assoc]
  congr 4
  simp

end Published2.Contraction
