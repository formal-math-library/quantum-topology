/-
Loops of products of strands.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Trace.SymmetricAlgebra

/-!
# Loops of products of strands

A loop of a product of strands is a loop of one around a loop of the other, and maps move around
a loop.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.loopLeft_tensor`: the loop of a product.
* `FurtherTheorems.GeneralisedOrbifolds.loopLeft_cyclic`: maps move around a loop.
-/

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The left loop as a partial trace for the pairings of the ribbon structure. -/
theorem loopLeft_eq_leftPartialTrace (hθ : TensorCat.IsRibbon θ) {T M N : C}
    (F : T ⊗ M ⟶ T ⊗ N) :
    loopLeft θ F =
      @Pivotal.leftPartialTrace C _ _ T (Tᘁ : C) _ (TensorCat.twistedPairing θ T) M N F := by
  rw [loopLeft, Pivotal.leftPartialTrace,
    show TensorCat.coevaluationTwisted θ T =
      @ExactPairing.coevaluation C _ _ (Tᘁ : C) T (TensorCat.twistedPairing θ T) from
        ModifiedTrace.coevaluation_comp_braiding_comp_twist hθ T]

/-- The loop of a product is the loop of the second factor around that of the first. -/
theorem loopLeft_tensor (hθ : TensorCat.IsRibbon θ) {X T M N : C}
    (F : (X ⊗ T) ⊗ M ⟶ (X ⊗ T) ⊗ N) :
    loopLeft θ F = loopLeft θ (loopLeft θ ((α_ X T M).inv ≫ F ≫ (α_ X T N).hom)) := by
  let _ := TensorCat.twistedPairing θ X
  let _ := TensorCat.twistedPairing θ T
  let _ := TensorCat.twistedPairing θ (X ⊗ T)
  rw [loopLeft_eq_leftPartialTrace hθ F, loopLeft_eq_leftPartialTrace hθ,
    loopLeft_eq_leftPartialTrace hθ,
    Pivotal.leftPartialTrace_eq_of_matesAgree (X ⊗ T) ((X ⊗ T)ᘁ : C) ((Tᘁ : C) ⊗ (Xᘁ : C))
      (TensorCat.matesAgree_twistedPairing_tensor hθ.1 X T), Pivotal.leftPartialTrace_tensor]

/-- A map moves around the left loop. -/
theorem loopLeft_cyclic (hθ : TensorCat.IsRibbon θ) {T S M N : C} (p : T ⟶ S)
    (F : S ⊗ M ⟶ T ⊗ N) : loopLeft θ (p ▷ M ≫ F) = loopLeft θ (F ≫ p ▷ N) := by
  let _ := TensorCat.twistedPairing θ T
  let _ := TensorCat.twistedPairing θ S
  rw [loopLeft_eq_leftPartialTrace hθ, loopLeft_eq_leftPartialTrace hθ]
  exact Pivotal.leftPartialTrace_cyclic T (Tᘁ : C) S (Sᘁ : C) p
    (TensorCat.matesAgree_twistedPairing θ p) F

end FurtherTheorems.GeneralisedOrbifolds
