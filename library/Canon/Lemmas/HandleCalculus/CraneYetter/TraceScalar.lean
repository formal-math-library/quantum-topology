/-
The categorical trace in the representations of an involutory
quasitriangular Hopf algebra.
-/
import Canon.Hopf.FDRep.RibbonCategory
import Canon.Lemmas.Hopf.FDRepDrinfeld
import Canon.Lemmas.TensorCat.EndScalar

/-!
# Traces for the Drinfeld element as ribbon element

When the Drinfeld element is the ribbon element, the balancing element is `1`: the trace of a
morphism in the ribbon category of representations is the trace of its linear map.

## Main results

* `HandleCalculus.StateSumTensor.endScalar_ribbonTrace`: the trace is the linear trace.
-/

open CategoryTheory MonoidalCategory TensorProduct HopfAlgebra TensorCat Hopf

noncomputable section

namespace HandleCalculus.StateSumTensor

universe u v

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}
  (hv : Hopf.IsRibbonElement k R (Hopf.drinfeldElement k R))

/-- The trace of an endomorphism in the ribbon category of the Drinfeld element is the trace of
its linear map. -/
theorem endScalar_ribbonTrace {M : FDRep k A} (f : M ⟶ M) :
    letI : BraidedCategory (FDRep k A) := (FDRep.ribbonCategory hv).1.1
    endScalar k (ribbonTrace (FDRep.ribbonCategory hv).1.2 f) = LinearMap.trace k M.V f.1 := by
  let _ : BraidedCategory (FDRep k A) := (FDRep.ribbonCategory hv).1.1
  rw [FDRep.ribbonTrace_eq_of_braiding R M rfl, endScalar_smul_id k FDRep.id_unit_ne_zero]
  change LinearMap.trace k M.V (M.ρ (drinfeldElement k R) ∘ₗ
    M.ρ (Ring.inverse (drinfeldElement k R)) ∘ₗ f.1) = _
  rw [← LinearMap.comp_assoc]
  congr 1
  change (M.ρ (drinfeldElement k R) * M.ρ (Ring.inverse (drinfeldElement k R))) * f.1 = _
  rw [← map_mul, Ring.mul_inverse_cancel _ hv.isUnit_ribbon, map_one, one_mul]

variable {Λ : A} (hΛ : IsLeftIntegral k Λ) (hε : Coalgebra.counit (R := k) Λ = 1)
  (hS : ∀ x : A, antipode k (antipode k x) = x)

end HandleCalculus.StateSumTensor
