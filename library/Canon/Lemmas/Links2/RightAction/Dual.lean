/-
Dual pairs of objects acting on a category from the right.
-/
import Canon.Lemmas.TensorCat.ActionUnit

/-!
# Dual pairs in a right action

Let a monoidal category `B` act from the right on a category `M`, and let `b'` be a left dual of an
object `b` of `B`. At an object `x ⊙ᵣ c` the unit and the counit of the adjunction between acting by
`b'` and acting by `b` are the coevaluation and the evaluation tensored with `c`, acting on `x`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalRightAction

universe v₁ u₁ v₂ u₂

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M] (b b' : B) [ExactPairing b' b]

/-- The counit at `x ⊙ᵣ c` is the evaluation tensored with `c`, acting on `x`. -/
theorem actionRightCounit_action (x : M) (c : B) :
    (αᵣ x c b).inv ⊵ᵣ b' ≫ (αᵣ x (c ⊗ b) b').inv ≫
      x ⊴ᵣ ((α_ c b b').hom ≫ c ◁ ε_ b' b ≫ (ρ_ c).hom) = actionRightCounit b b' (x ⊙ᵣ c) := by
  have h : x ⊴ᵣ (α_ c b b').hom = (αᵣ x (c ⊗ b) b').hom ≫ (αᵣ x c b).hom ⊵ᵣ b' ≫
      (αᵣ (x ⊙ᵣ c) b b').inv ≫ (αᵣ x c (b ⊗ b')).inv := by
    rw [← actionHom_associator_assoc]
    simp
  simp only [actionHomRight_comp, h, whiskerRight_actionHomLeft, actionRightCounit_eq]
  simp

/-- The unit at `x ⊙ᵣ c` is the coevaluation tensored with `c`, acting on `x`. -/
theorem actionRightUnit_action (x : M) (c : B) :
    x ⊴ᵣ ((ρ_ c).inv ≫ c ◁ η_ b' b ≫ (α_ c b' b).inv) =
      actionRightUnit b b' (x ⊙ᵣ c) ≫ (αᵣ x c b').inv ⊵ᵣ b ≫ (αᵣ x (c ⊗ b') b).inv := by
  simp only [actionHomRight_comp, actionHomRight_associator_inv, actionHomRight_rightUnitor_inv,
    whiskerRight_actionHomLeft, actionRightUnit_eq, Category.assoc, Iso.inv_hom_id_assoc]

end TensorCat
