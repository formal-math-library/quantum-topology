/-
The action of braids of four strands on pairs of integers.
-/
import Canon.Bridge.Proofs.Braid.Group
import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.PlatType
import Canon.Published3.Braid.FourStrandsToSL

/-!
# The action of braids of four strands on pairs of integers

The proofs on plats let the braid group on four strands act on pairs of integers by shears.  This is
the action on column vectors of the official homomorphism to `SL(2, ℤ)`.

## Main results

* `Published3.Links.PlatAction.fourStrandsToSL_mulVec`
-/

namespace Published3.Links.PlatAction

open Canon.BridgePlat Published3.Braid
open scoped Matrix

/-- **The action of a braid of four strands on a pair of integers** is the product of its matrix in
`SL(2, ℤ)` and the pair, read as a column. -/
theorem fourStrandsToSL_mulVec (β : _root_.Braid.BraidGroup 4) (v : ℤ × ℤ) :
    (fourStrandsToSL β).1 *ᵥ ![v.1, v.2] =
      ![(platAction (Bridge.Braid.groupEquiv 4 β) v).1,
        (platAction (Bridge.Braid.groupEquiv 4 β) v).2] := by
  have hβ := _root_.Braid.BraidGroup.closure_range_σ 4 ▸ Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction generalizing v with
  | mem β hβ =>
    obtain ⟨i, rfl⟩ := hβ
    rw [Bridge.Braid.groupEquiv_σ, platAction_σ, fourStrandsToSL, _root_.Braid.BraidGroup.lift_σ]
    funext j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mulVec, dotProduct, sub_eq_neg_add]
  | one => simp
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hy,
      hx, Equiv.Perm.mul_apply]
  | inv x _ hx =>
    have h := hx (platAction (Bridge.Braid.groupEquiv 4 x⁻¹) v)
    rw [map_inv, map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
    rw [map_inv, map_inv, map_inv, Equiv.Perm.inv_def, ← h, Matrix.mulVec_mulVec,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_mulVec]

end Published3.Links.PlatAction
