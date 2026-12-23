import Canon.Lemmas.BraidLine
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals in the braided line

In the braided line, whose objects are the integers with addition as tensor product, the object `-k`
is dual to `k`.

## Main definitions

* `Published2.PatternCrossing.lineDual k`: the object `-k` as a right dual of `k`.
-/

open CategoryTheory MonoidalCategory CategoryTheory.EnrichedSanity BraidLine

namespace Published2.PatternCrossing

/-- The unitors of the braided line are labelled `0`. -/
theorem lab_unitors (a : BraidLine) : lab (λ_ a).hom = 0 ∧ lab (λ_ a).inv = 0 ∧
    lab (ρ_ a).hom = 0 ∧ lab (ρ_ a).inv = 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- The label of a composite of morphisms labelled `0` is `0`. -/
theorem zigzag_label (p q : Prop) [Decidable p] [Decidable q] :
    (if p then (0 : ℤ) + (if q then 0 + 0 else 0) else 0) = if p then 0 + 0 else 0 := by
  simp

/-- The object `-k` of the braided line is a right dual of `k`. -/
@[implicit_reducible]
def lineDual (k : ℤ) : HasRightDual (⟨k⟩ : BraidLine) where
  rightDual := ⟨-k⟩
  exact :=
    { coevaluation' := auto (add_neg_cancel k).symm 0
      evaluation' := auto (neg_add_cancel k) 0
      coevaluation_evaluation' := hom_ext (by
        simp only [lab_comp, lab_whiskerLeft, lab_whiskerRight, lab_assoc_inv, lab_unitors]
        exact zigzag_label _ _)
      evaluation_coevaluation' := hom_ext (by
        simp only [lab_comp, lab_whiskerLeft, lab_whiskerRight, lab_assoc_hom, lab_unitors]
        exact zigzag_label _ _) }

end Published2.PatternCrossing
