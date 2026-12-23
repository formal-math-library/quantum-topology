/-
The mirror of a ribbon structure: the ribbon element itself and the braiding of `R₂₁⁻¹`.
-/
import Canon.Lemmas.Hopf.RepBraiding

/-!
# The mirror of a ribbon structure, on underlying modules

Let `v` be a ribbon element for the universal R-matrix `R` of a Hopf algebra `A`.  The inverse
`v⁻¹` is balanced for the braiding of `R` (`Hopf.IsRibbonElement.tensorRep_inverse`).  The
flip `R₂₁⁻¹` of the inverse of `R` is a universal R-matrix too; its monodromy is the inverse
of the monodromy of `R`, and it is `v` itself that is balanced for its braiding.

## Main results

* `Hopf.IsUniversalRMatrix.comm_comm_inverse_mul`: the monodromy of `R₂₁⁻¹` is `(R₂₁ R)⁻¹`.
* `Hopf.IsRibbonElement.tensorRep_self`: the balancing identity for `v` and the braiding of
  `R₂₁⁻¹`.
* `Hopf.IsRibbonElement.dualRep_self`: `v` acts on a dual by the transpose of its action.
-/

open TensorProduct

namespace Hopf

variable {k A V W : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {R : A ⊗[k] A} {v : A}

/-- The monodromy of the universal R-matrix `R₂₁⁻¹` is the inverse of the monodromy of `R`:
with `R' = R₂₁⁻¹`, the two-tensor `R'₂₁ R' = R⁻¹ R₂₁⁻¹` is the inverse of `R₂₁ R`. -/
theorem IsUniversalRMatrix.comm_comm_inverse_mul (hR : IsUniversalRMatrix k R) :
    TensorProduct.comm k A A (TensorProduct.comm k A A (Ring.inverse R)) *
        TensorProduct.comm k A A (Ring.inverse R) =
      Ring.inverse (TensorProduct.comm k A A R * R) := by
  have h1 : (TensorProduct.comm k A A R * R) *
      (Ring.inverse R * TensorProduct.comm k A A (Ring.inverse R)) = 1 := by
    rw [mul_assoc, ← mul_assoc R, Ring.mul_inverse_cancel R hR.isUnit, one_mul, ← comm_mul,
      Ring.mul_inverse_cancel R hR.isUnit, comm_one]
  rw [TensorProduct.comm_comm]
  calc Ring.inverse R * TensorProduct.comm k A A (Ring.inverse R)
      = Ring.inverse (TensorProduct.comm k A A R * R) * ((TensorProduct.comm k A A R * R) *
          (Ring.inverse R * TensorProduct.comm k A A (Ring.inverse R))) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hR.isUnit_comm_mul, one_mul]
    _ = Ring.inverse (TensorProduct.comm k A A R * R) := by rw [h1, mul_one]

/-- The balancing identity of the mirror ribbon structure: a ribbon element `v` for `R` acts
on a tensor product `V ⊗ W` as the double braiding of the universal R-matrix `R₂₁⁻¹` followed
by its actions on the two factors. -/
theorem IsRibbonElement.tensorRep_self (hv : IsRibbonElement k R v)
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    tensorRep ρ σ v =
      TensorProduct.map (ρ v) (σ v) ∘ₗ
        braidMap (TensorProduct.comm k A A (Ring.inverse R)) σ ρ ∘ₗ
          braidMap (TensorProduct.comm k A A (Ring.inverse R)) ρ σ := by
  rw [braidMap_comp_braidMap, hv.toIsUniversalRMatrix.comm_comm_inverse_mul,
    tensorRep_eq_extTensorRep, hv.comul_eq, map_mul, extTensorRep_tmul]
  rfl

/-- A ribbon element acts on the dual of a representation by the transpose of its action on
the representation. -/
theorem IsRibbonElement.dualRep_self (hv : IsRibbonElement k R v)
    (ρ : A →ₐ[k] Module.End k V) :
    dualRep ρ v = Module.Dual.transpose (R := k) (ρ v) := by
  refine LinearMap.ext fun φ => ?_
  rw [dualRep_apply, hv.antipode_eq]
  rfl

end Hopf
