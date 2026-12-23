import Canon.Lemmas.FurtherTheory.RelativeTensor.OrderedSetting
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The cardinals as an ordered monoid with least upper bounds

The cardinals of one universe have least upper bounds of all small sets, and their product preserves
them in each variable.  Their sum does not preserve the least element.

## Main results

* `FurtherTheory.CardinalMonoid.exists_isLUB`
* `FurtherTheory.CardinalMonoid.isLUB_image_mul_left`,
  `FurtherTheory.CardinalMonoid.isLUB_image_mul_right`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace FurtherTheory.CardinalMonoid

/-- Every small set of cardinals has a least upper bound. -/
theorem exists_isLUB (S : Set Cardinal.{w}) (_ : Small.{w} S) : ∃ b, IsLUB S b :=
  ⟨_, isLUB_csSup' Cardinal.bddAbove_of_small⟩

/-- Multiplication from the left preserves least upper bounds of cardinals. -/
theorem isLUB_image_mul_left (x : Cardinal.{w}) (S : Set Cardinal.{w}) (b : Cardinal.{w})
    (h : IsLUB S b) : IsLUB ((x * ·) '' S) (x * b) := by
  have hb : BddAbove ((x * ·) '' S) :=
    ⟨x * b, by rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_right (h.1 hy) x⟩
  obtain rfl : sSup S = b := (isLUB_csSup' ⟨b, h.1⟩).unique h
  rw [show x * sSup S = sSup ((x * ·) '' S) by rw [sSup_eq_iSup', Cardinal.mul_ciSup, sSup_image']]
  exact isLUB_csSup' hb

/-- Multiplication from the right preserves least upper bounds of cardinals. -/
theorem isLUB_image_mul_right (y : Cardinal.{w}) (S : Set Cardinal.{w}) (b : Cardinal.{w})
    (h : IsLUB S b) : IsLUB ((· * y) '' S) (b * y) := by
  simpa only [mul_comm] using isLUB_image_mul_left y S b h

/-! ### The one-point order -/

section Point

universe u

/-- Products on the left in the one-point order are monotone. -/
theorem mulLeftMono_pUnit : MulLeftMono PUnit.{u + 1} :=
  ⟨fun _ _ _ _ => le_rfl⟩

/-- Products on the right in the one-point order are monotone. -/
theorem mulRightMono_pUnit : MulRightMono PUnit.{u + 1} :=
  ⟨fun _ _ _ _ => le_rfl⟩

/-- The trivial monoid acts monotonically on every partial order. -/
theorem isOrderedSMul_pUnit_left (X : Type u) [PartialOrder X] :
    IsOrderedSMul PUnit.{u + 1} X :=
  ⟨fun _ _ h _ => h, fun _ _ _ _ => le_rfl⟩

/-- Every ordered monoid acts monotonically on the one-point order. -/
theorem isOrderedSMul_pUnit_right (G : Type u) [Monoid G] [PartialOrder G] :
    IsOrderedSMul G PUnit.{u + 1} :=
  ⟨fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl⟩

end Point

end FurtherTheory.CardinalMonoid
