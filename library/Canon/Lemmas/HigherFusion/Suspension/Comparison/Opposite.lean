/-
The interchange in the monoidal opposite.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The interchange in the monoidal opposite

The interchange `(f ⊗ f') ⊗ (g ⊗ g') ⟶ (f ⊗ g) ⊗ (f' ⊗ g')` of a braided category is, in its
monoidal opposite, the interchange of the reversed list of the four objects.

## Main results

* `HigherFusion.Suspension.mop_tensorμ`.
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalOpposite

namespace HigherFusion.Suspension

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- The interchange read in the monoidal opposite. -/
theorem mop_tensorμ (f f' g g' : B) :
    (tensorμ f f' g g').mop = tensorμ (mop g') (mop g) (mop f') (mop f) := by
  apply Quiver.Hom.unmop_inj
  simp only [tensorμ, unmop_comp, unmop_whiskerLeft, unmop_whiskerRight, unmop_hom_associator,
    unmop_inv_associator, Quiver.Hom.unmop_mop, unmop_tensorObj, unmop_hom_braiding]
  monoidal

end HigherFusion.Suspension
