import Canon.Other.Proofs.QuantumGroup.GenericParameter
import Canon.QuantumGroup.BarField

/-!
# The bar involution of `ℚ(q)`

The field automorphism `Canon.barQ` of `ℚ(q)` and the ring endomorphism `QuantumGroup.ratFuncBar`
both fix `ℚ` and send `q` to `q⁻¹`.  They are the same map.

## Main statements

* `Published.Links.BarField.barQ`: the two maps are equal.
* `Published.Links.BarField.eq_barQ`: they are the only ring endomorphism that sends `q` to `q⁻¹`.
-/

noncomputable section

open Polynomial

namespace Published.Links.BarField

/-- **The bar involution of `ℚ(q)`.**  The automorphism `Canon.barQ` of the field `ℚ(q)`, as a ring
homomorphism, is the bar involution `QuantumGroup.ratFuncBar`. -/
theorem barQ : (Canon.barQ : RatFunc ℚ →+* RatFunc ℚ) = QuantumGroup.ratFuncBar := rfl

/-- The two maps have the same value at every rational function. -/
theorem barQ_apply (f : RatFunc ℚ) : Canon.barQ f = QuantumGroup.ratFuncBar f := rfl

/-- A ring endomorphism of `ℚ(q)` that sends `q` to `q⁻¹` is the bar involution. -/
theorem eq_barQ (φ : RatFunc ℚ →+* RatFunc ℚ) (h : φ RatFunc.X = (RatFunc.X)⁻¹) :
    φ = (Canon.barQ : RatFunc ℚ →+* RatFunc ℚ) := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X]) (Polynomial.ringHom_ext' ?_ ?_)
  · exact RingHom.ext_rat _ _
  · simp [RatFunc.algebraMap_X, h]

end Published.Links.BarField
