/-
The two-tensor `1 ⊗ 1` of a Hopf algebra: its Drinfeld element and its balancing elements.
-/
import Canon.Lemmas.Hopf.Ribbon

/-!
# The two-tensor `1 ⊗ 1`

* `Hopf.drinfeldElement_one_tmul_one`: the Drinfeld element of `1 ⊗ 1` is `1`.
* `Hopf.balancingElement_one_tmul_one`: the balancing element of `1 ⊗ 1` and an element `v`
  with `v * v = 1` is `v`.
-/

open TensorProduct

namespace Hopf

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The Drinfeld element of the two-tensor `1 ⊗ 1` is `1`. -/
theorem drinfeldElement_one_tmul_one : drinfeldElement k (1 : A ⊗[k] A) = 1 := by
  rw [drinfeldElement, Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul,
    HopfAlgebra.antipode_one, TensorProduct.comm_tmul, LinearMap.mul'_apply, one_mul]

/-- The balancing element of the two-tensor `1 ⊗ 1` and an element `v` with `v * v = 1` is
`v`. -/
theorem balancingElement_one_tmul_one {v : A} (hv : v * v = 1) :
    balancingElement k (1 : A ⊗[k] A) v = v := by
  have h := balancingElement_mul (k := k) (R := (1 : A ⊗[k] A)) (v := v) ⟨⟨v, v, hv, hv⟩, rfl⟩
  rw [drinfeldElement_one_tmul_one] at h
  rw [← mul_one (balancingElement k _ v), ← hv, ← mul_assoc, h, one_mul]

end Hopf
