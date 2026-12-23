import Canon.Published3.LinearAlgebra.EichlerTransformation
import Mathlib.Tactic.Module

/-!
# The group law of the Eichler transformations

## Main results

* `Published3.eichlerTransformation_comp`: the product of two Eichler transformations at one vector.
* `Published3.apply_eichlerTransformation`: they preserve the form.
-/

namespace Published3

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {ω : LinearMap.BilinForm R M}
  {a r r' : M}

theorem eichlerTransformation_apply (k : R) (v : M) :
    eichlerTransformation ω a r k v = v + ω a v • (k • a + r) + ω r v • a := rfl

/-- The Eichler transformations at one vector multiply as the elements of a Heisenberg group. -/
theorem eichlerTransformation_comp (hω : ω.IsAlt) (h : ω a r = 0) (h' : ω a r' = 0) (k k' : R) :
    eichlerTransformation ω a r k ∘ₗ eichlerTransformation ω a r' k' =
      eichlerTransformation ω a (r + r') (k + k' + ω r r') := by
  have hr : ω r a = 0 := by rw [← hω.neg_eq, h, neg_zero]
  ext v
  simp only [LinearMap.comp_apply, eichlerTransformation_apply, map_add, map_smul,
    LinearMap.add_apply, hω a, hr, h']
  module

/-- The Eichler transformation with `r` and `k` is the inverse of that with `-r` and `-k`. -/
theorem eichlerTransformation_comp_neg (hω : ω.IsAlt) (h : ω a r = 0) (k : R) :
    eichlerTransformation ω a r k ∘ₗ eichlerTransformation ω a (-r) (-k) = LinearMap.id := by
  rw [eichlerTransformation_comp hω h (by rw [map_neg, h, neg_zero]), map_neg, hω r]
  ext v
  simp [eichlerTransformation_apply]

/-- Eichler transformations preserve the form. -/
theorem apply_eichlerTransformation (hω : ω.IsAlt) (h : ω a r = 0) (k : R) (v w : M) :
    ω (eichlerTransformation ω a r k v) (eichlerTransformation ω a r k w) = ω v w := by
  have hr : ω r a = 0 := by rw [← hω.neg_eq, h, neg_zero]
  have e1 : ω v a = -ω a v := (hω.neg_eq a v).symm
  have e2 : ω v r = -ω r v := (hω.neg_eq r v).symm
  simp only [eichlerTransformation_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hω a, hω r, hr, h, e1, e2]
  ring

end Published3
