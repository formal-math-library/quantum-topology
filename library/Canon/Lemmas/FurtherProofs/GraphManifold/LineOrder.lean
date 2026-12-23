/-
A left order on the homeomorphisms of the line.
-/
import Canon.OrderedGroup.Orderable
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Order.PiLex

/-!
# A left order on the homeomorphisms of the line

Two homeomorphisms of the line that commute with the translation by one are compared at the first
point of a dense sequence where they differ.

## Main definition

* `GraphManifold.denseValues`: the values at a dense sequence, in the lexicographic order.

## Main result

* `GraphManifold.leftOrderable_circleDeg1Lift`
-/

open CircleDeg1Lift Function TopologicalSpace

noncomputable section

namespace FurtherProofs.GraphManifold

/-- The values of a homeomorphism at a dense sequence of points, in the lexicographic order. -/
def denseValues (f : CircleDeg1Liftˣ) : Lex (ℕ → ℝ) :=
  toLex fun n => f (denseSeq ℝ n)

theorem denseValues_injective : Injective denseValues := fun f g h =>
  Units.ext <| CircleDeg1Lift.ext <| congrFun <| (toOrderIso f).continuous.ext_on
    (denseRange_denseSeq ℝ) (toOrderIso g).continuous (Set.forall_mem_range.2 (congrFun
      (toLex_inj.1 h)))

/-- The order of the values is invariant under composition on the left. -/
theorem denseValues_mul_lt (f : CircleDeg1Liftˣ) {g g' : CircleDeg1Liftˣ}
    (h : denseValues g < denseValues g') : denseValues (f * g) < denseValues (f * g') := by
  obtain ⟨i, hi, hlt⟩ := h
  exact ⟨i, fun j hj => congrArg f (hi j hj), (toOrderIso f).strictMono hlt⟩

/-- The homeomorphisms of the line that commute with the translation by one are a left-orderable
group. -/
theorem leftOrderable_circleDeg1Lift : Group.LeftOrderable CircleDeg1Liftˣ :=
  ⟨fun f g => denseValues f < denseValues g, {
    trichotomous := fun _ _ h1 h2 =>
      denseValues_injective (le_antisymm (not_lt.1 h2) (not_lt.1 h1))
    irrefl := fun f => lt_irrefl (denseValues f)
    trans := fun _ _ _ => lt_trans (α := Lex (ℕ → ℝ)) }, fun f _ _ => denseValues_mul_lt f⟩

end FurtherProofs.GraphManifold
