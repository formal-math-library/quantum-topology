/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.ZigzagTrace

/-!
# The value of a zigzag

A tensor of two spaces is read in the other order by a map to a line.  When it satisfies the zigzag
identity, the value is a multiple of the dimension.
-/

open scoped TensorProduct

namespace TensorProduct

variable {K P Q B T W X Y : Type*} [Field K] [AddCommGroup P] [Module K P] [AddCommGroup Q]
  [Module K Q] [AddCommGroup B] [Module K B]

/-- If `R` contracts `C ⊗ u` to `z u ⊗ b` for all `u`, its value at `C` with the factors exchanged
is `z` times the dimension times `b`. -/
theorem apply_comm_eq_smul [FiniteDimensional K P] (C : P ⊗[K] Q) (R : Q ⊗[K] P →ₗ[K] B) {b : B}
    (hb : ∀ w : B, ∃ c : K, w = c • b) (hb0 : b ≠ 0) {z : K}
    (h : ∀ u : P, R.lTensor P (TensorProduct.assoc K P Q P (C ⊗ₜ[K] u)) = z • u ⊗ₜ[K] b) :
    R (TensorProduct.comm K P Q C) = (z * Module.finrank K P) • b := by
  let i : B ≃ₗ[K] K := (LinearEquiv.ofBijective (LinearMap.toSpanSingleton K B b)
    ⟨fun c d h => smul_left_injective K hb0 h, fun w => (hb w).imp fun c h => h.symm⟩).symm
  have hi (c : K) : i (c • b) = c := LinearEquiv.symm_apply_apply _ c
  have hib (w : B) : w = i w • b := by
    obtain ⟨c, rfl⟩ := hb w
    rw [hi]
  rw [hib (R _)]
  congr 1
  refine apply_comm_eq_mul_finrank C (i.toLinearMap ∘ₗ R) z fun u => ?_
  rw [LinearMap.lTensor_comp_apply, h, map_smul, map_smul, LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe, ← one_smul K b, hi, rid_tmul, one_smul]

variable [AddCommGroup T] [Module K T] [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

/-- A linear form on the last of three factors commutes with maps of the others. -/
theorem lTensor_rid_assoc (τ : T →ₗ[K] K) (g : X →ₗ[K] P ⊗[K] B) (s : X ⊗[K] T) :
    ((TensorProduct.rid K B).toLinearMap ∘ₗ τ.lTensor B).lTensor P
        (TensorProduct.assoc K P B T (g.rTensor T s)) =
      g (TensorProduct.rid K X (τ.lTensor X s)) := by
  induction s with
  | zero => simp
  | add s s' h h' => simp only [map_add, h, h']
  | tmul x t =>
    rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, rid_tmul, map_smul]
    induction g x with
    | zero => simp
    | add v w h h' => simp only [add_tmul, map_add, h, h', smul_add]
    | tmul p b => simp

end TensorProduct
