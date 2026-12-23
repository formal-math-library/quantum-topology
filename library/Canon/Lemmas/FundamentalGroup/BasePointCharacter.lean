/-
Characters of the fundamental group and changes of base point.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# Characters and changes of base point

* `FundamentalGroup.apply_mulEquivOfPath_eq`: a homomorphism to a commutative group takes the same
  value on the images of a class under changes of base point along any two paths.
-/

namespace FundamentalGroup

/-- Homomorphisms to commutative groups do not see the path of a change of base point. -/
theorem apply_mulEquivOfPath_eq {X : Type*} [TopologicalSpace X] {x y : X} {H : Type*}
    [CommGroup H] (φ : FundamentalGroup X y →* H) (p q : Path x y) (a : FundamentalGroup X x) :
    φ (fundamentalGroupMulEquivOfPath p a) = φ (fundamentalGroupMulEquivOfPath q a) := by
  have h : fundamentalGroupMulEquivOfPath p a = fundamentalGroupMulEquivOfPath (q.symm.trans p)
      (fundamentalGroupMulEquivOfPath q a) := by
    rw [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_symm_apply]
  rw [h, fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply, map_mul, map_mul, map_inv,
    mul_inv_cancel_comm]

end FundamentalGroup
