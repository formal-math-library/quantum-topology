import Canon.Lemmas.Lie.BlockForm
import Canon.Lemmas.Lie.NormalisedForm
import Canon.Lemmas.Lie.Sl2AdTrace
import Mathlib.Algebra.Lie.Killing

/-!
# Lemmas for the Casimir tensor of the normalised invariant form

* `LieAlgebra.bijective_of_nondegenerate`, `LieAlgebra.casimirTensor_smul_of_ne_zero`: over a
  field, a nondegenerate form on a space of finite dimension induces a bijection onto the dual,
  and the Casimir tensor of `c • B` is `c⁻¹` times that of `B`.
* `LieAlgebra.Sl2Chevalley.casimirTensor_traceForm`: the Casimir tensor of the trace form of
  `sl₂` is `e ⊗ f + f ⊗ e + (1 / 2) h ⊗ h`; `LieAlgebra.Sl2Chevalley.smul_casimir_eq_iff`: no
  other multiple of this tensor is equal to it.
* `LieAlgebra.Sl2Chevalley.killingForm_eq`: the Killing form of `sl₂` is four times the trace
  form; `LieAlgebra.Sl2Chevalley.casimirTensor_killingForm`: its Casimir tensor is a quarter of
  that of the trace form.
-/

open scoped TensorProduct

namespace LieAlgebra

section Field

variable {K g : Type*} [Field K] [AddCommGroup g] [Module K g] [FiniteDimensional K g]

/-- A nondegenerate form on a space of finite dimension induces a bijection onto the dual. -/
theorem bijective_of_nondegenerate {B : LinearMap.BilinForm K g} (hB : B.Nondegenerate) :
    Function.Bijective B :=
  (B.toDual hB).bijective

/-- The Casimir tensor of the multiple `c • B`, `c ≠ 0`, of a form `B` that induces a bijection
onto the dual is `c⁻¹` times the Casimir tensor of `B`. -/
theorem casimirTensor_smul_of_ne_zero {B : LinearMap.BilinForm K g} (hB : Function.Bijective B)
    {c : K} (hc : c ≠ 0) : casimirTensor (c • B) = c⁻¹ • casimirTensor B := by
  have hcB : Function.Bijective (c • B) := bijective_units_smul hB (Units.mk0 c hc)
  refine tensor_ext_of_lid_rTensor_flip (c • B) hcB fun z => ?_
  have hz : (c • B).flip z = c • B.flip z := by
    ext y
    simp
  rw [lid_rTensor_flip_casimirTensor _ hcB, hz, LinearMap.rTensor_smul, LinearMap.smul_apply,
    map_smul, map_smul, map_smul, lid_rTensor_flip_casimirTensor B hB, smul_smul,
    mul_inv_cancel₀ hc, one_smul]

end Field

namespace Sl2Chevalley

open SpecialLinear

attribute [local instance] LieRing.ofAssociativeRing

variable (K : Type*) [Field K] [CharZero K]

/-- The Casimir tensor of the trace form of `sl₂` is `e ⊗ f + f ⊗ e + (1 / 2) h ⊗ h`. -/
theorem casimirTensor_traceForm :
    casimirTensor (traceForm K) =
      e K ⊗ₜ[K] f K + f K ⊗ₜ[K] e K + (2 : K)⁻¹ • (h K ⊗ₜ[K] h K) := by
  have hB := bijective_of_nondegenerate (nondegenerate_traceForm K)
  refine tensor_ext_of_lid_rTensor_flip (traceForm K) hB fun z => ?_
  have he : (traceForm K).flip z (e K) = z.val 1 0 := by
    change traceForm K (e K) z = _
    rw [traceForm_apply]
    simp [e, val_single]
  have hf : (traceForm K).flip z (f K) = z.val 0 1 := by
    change traceForm K (f K) z = _
    rw [traceForm_apply]
    simp [f, val_single]
  have hh : (traceForm K).flip z (h K) = 2 * z.val 0 0 := by
    change traceForm K (h K) z = _
    rw [traceForm_apply]
    simp [h, val_singleSubSingle]
  rw [lid_rTensor_flip_casimirTensor _ hB]
  simp only [map_add, map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, he, hf, hh]
  conv_lhs => rw [decomp K z]
  rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ (two_ne_zero' K), one_mul]

omit [CharZero K] in
/-- The linear form of `sl₂ ⊗ sl₂` that the trace form induces has the value `3` on the tensor
`e ⊗ f + f ⊗ e + (1 / 2) h ⊗ h`. -/
theorem lift_traceForm_casimir (h2 : (2 : K) ≠ 0) :
    TensorProduct.lift (traceForm K)
      (e K ⊗ₜ[K] f K + f K ⊗ₜ[K] e K + (2 : K)⁻¹ • (h K ⊗ₜ[K] h K)) = 3 := by
  simp only [map_add, map_smul, TensorProduct.lift.tmul, traceForm_e_f, traceForm_f_e,
    traceForm_h_h, smul_eq_mul]
  rw [inv_mul_cancel₀ h2]
  norm_num

/-- A multiple `c • (e ⊗ f + f ⊗ e + (1 / 2) h ⊗ h)` of the Casimir tensor of `sl₂` is equal to
it only for `c = 1`. -/
theorem smul_casimir_eq_iff (c : K) :
    c • (e K ⊗ₜ[K] f K + f K ⊗ₜ[K] e K + (2 : K)⁻¹ • (h K ⊗ₜ[K] h K)) =
      e K ⊗ₜ[K] f K + f K ⊗ₜ[K] e K + (2 : K)⁻¹ • (h K ⊗ₜ[K] h K) ↔ c = 1 := by
  constructor
  · intro hc
    have h1 := congrArg (TensorProduct.lift (traceForm K)) hc
    rw [map_smul, lift_traceForm_casimir K (two_ne_zero' K), smul_eq_mul] at h1
    have h3 : (3 : K) ≠ 0 := by norm_num
    exact mul_right_cancel₀ h3 (by rw [h1, one_mul])
  · rintro rfl
    rw [one_smul]

omit [CharZero K] in
/-- The Killing form of `sl₂` is four times the trace form. -/
theorem killingForm_eq : killingForm K (sl (Fin 2) K) = (4 : K) • traceForm K := by
  ext x y
  rw [killingForm_apply_apply, trace_ad_comp_ad_sl_two, LinearMap.smul_apply,
    LinearMap.smul_apply, traceForm_apply, smul_eq_mul]
  ring

/-- The Casimir tensor of the Killing form of `sl₂` is a quarter of the Casimir tensor of the
trace form. -/
theorem casimirTensor_killingForm :
    casimirTensor (killingForm K (sl (Fin 2) K)) =
      (4 : K)⁻¹ • (e K ⊗ₜ[K] f K + f K ⊗ₜ[K] e K + (2 : K)⁻¹ • (h K ⊗ₜ[K] h K)) := by
  rw [killingForm_eq, casimirTensor_smul_of_ne_zero
    (bijective_of_nondegenerate (nondegenerate_traceForm K)) (by norm_num),
    casimirTensor_traceForm]

end Sl2Chevalley

end LieAlgebra
