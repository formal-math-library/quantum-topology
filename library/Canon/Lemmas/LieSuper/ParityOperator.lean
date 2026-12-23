/-
Values of the parity operator of a super vector space.
-/
import Canon.LieSuper.Supertrace

/-!
# The parity operator on homogeneous elements

The parity operator of a module with an even and an odd part complementary to each other is the
identity on the even part and minus the identity on the odd part: it multiplies an element of
degree `i` by `(-1) ^ i`.
-/

namespace LieSuper

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  (part : ZMod 2 → Submodule R L) (hc : IsCompl (part 0) (part 1))

/-- The parity operator is the identity on even elements. -/
theorem parityOperator_apply_of_mem_zero {x : L} (hx : x ∈ part 0) :
    parityOperator part hc x = x := by
  rw [parityOperator, LinearMap.sub_apply, Submodule.projection_apply_of_mem_left _ hx,
    Submodule.projection_apply_of_mem_right _ hx, sub_zero]

/-- The parity operator is minus the identity on odd elements. -/
theorem parityOperator_apply_of_mem_one {x : L} (hx : x ∈ part 1) :
    parityOperator part hc x = -x := by
  rw [parityOperator, LinearMap.sub_apply, Submodule.projection_apply_of_mem_left _ hx,
    Submodule.projection_apply_of_mem_right _ hx, zero_sub]

/-- The parity operator multiplies an element of degree `i` by `(-1)^i`. -/
theorem parityOperator_apply_of_mem {i : ZMod 2} {x : L} (hx : x ∈ part i) :
    parityOperator part hc x = (-1 : R) ^ i.val • x := by
  have key : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
  rcases key i with rfl | rfl
  · rw [parityOperator_apply_of_mem_zero part hc hx, ZMod.val_zero, pow_zero, one_smul]
  · rw [parityOperator_apply_of_mem_one part hc hx, ZMod.val_one, pow_one, neg_one_smul]

end LieSuper
