/-
Nichols' Hopf algebra `E(2)` over a power series ring: completeness, and the formulas for the
ribbon element and its inverse on the completed tensor square.
-/
import Canon.Lemmas.Hopf.NicholsTwoTwist
import Canon.Lemmas.Hadic.Linear
import Canon.Lemmas.Hadic.PowerSeries
import Canon.Lemmas.Hadic.Sum

/-!
# `E(2)` over `k⟦X⟧`

Nichols' Hopf algebra `E(2)` over the power series ring `k⟦X⟧` is free of rank eight, hence
separated and complete for the `h`-adic topology, `h = X`.  Its R-matrix `R_s`, for a parameter
`s` in `k⟦X⟧` such as `s = X`, lies in the algebraic tensor square; the extensions to the
completed tensor square of the maps `a ⊗ b ↦ S(a) c b` and `a ⊗ b ↦ b c a` send its image to
`1 - s xy` and `1 + s xy`, and the maps with misplaced factors exchange the two values.
-/

open PowerSeries TensorProduct

namespace Hadic

open Hopf Hopf.NicholsTwo

variable (k : Type*) [CommRing k]

/-- `E(2)` over `k⟦X⟧` is separated and complete for the `h`-adic topology. -/
theorem isAdicComplete_nicholsTwo :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (NicholsTwo k⟦X⟧) :=
  have := isAdicComplete_pi (X : k⟦X⟧) (M := k⟦X⟧) (Fin 8)
  isAdicComplete_of_linearEquiv (X : k⟦X⟧) (NicholsTwo.equivFun (R := k⟦X⟧)).symm

attribute [local instance] isAdicComplete_nicholsTwo

variable {k} {h : k⟦X⟧}

/-- The extension of `a ⊗ b ↦ S(a) c b` sends the image of `R_s` to `1 - s xy`. -/
theorem completionLinearLift_antipode_mul_c_mul_rMatrix (hh : 2 * h = 1) (s : k⟦X⟧) :
    completionLinearLift k (TensorProduct.lift ((LinearMap.mul k⟦X⟧ (NicholsTwo k⟦X⟧)).compl₁₂
        (LinearMap.mulRight k⟦X⟧ (c : NicholsTwo k⟦X⟧) ∘ₗ HopfAlgebra.antipode k⟦X⟧)
        LinearMap.id)) (toCompletion k _ (rMatrix h s)) = 1 - s • xy := by
  rw [completionLinearLift_toCompletion]
  exact apply_rMatrix_of_apply_rTensor hh _ (lift_antipode_mul_c_mul_rTensor s)

/-- The extension of `a ⊗ b ↦ b c a` sends the image of `R_s` to `1 + s xy`. -/
theorem completionLinearLift_flip_mul_c_mul_rMatrix (hh : 2 * h = 1) (s : k⟦X⟧) :
    completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ (NicholsTwo k⟦X⟧)).flip.compl₁₂ LinearMap.id
          (LinearMap.mulRight k⟦X⟧ (c : NicholsTwo k⟦X⟧)))) (toCompletion k _ (rMatrix h s)) =
      1 + s • xy := by
  rw [completionLinearLift_toCompletion]
  exact apply_rMatrix_of_apply_rTensor hh _ (lift_flip_mul_c_mul_rTensor s)

/-- The extension of `a ⊗ b ↦ a c S(b)` sends the image of `R_s` to `1 + s xy`. -/
theorem completionLinearLift_mul_c_mul_antipode_rMatrix (hh : 2 * h = 1) (s : k⟦X⟧) :
    completionLinearLift k (TensorProduct.lift ((LinearMap.mul k⟦X⟧ (NicholsTwo k⟦X⟧)).compl₁₂
        (LinearMap.mulRight k⟦X⟧ (c : NicholsTwo k⟦X⟧)) (HopfAlgebra.antipode k⟦X⟧)))
      (toCompletion k _ (rMatrix h s)) = 1 + s • xy := by
  rw [completionLinearLift_toCompletion]
  exact apply_rMatrix_of_apply_rTensor hh _ (lift_mul_c_mul_antipode_rTensor s)

/-- The extension of `a ⊗ b ↦ c S(a) b` sends the image of `R_s` to `1 + s xy`. -/
theorem completionLinearLift_c_mul_antipode_mul_rMatrix (hh : 2 * h = 1) (s : k⟦X⟧) :
    completionLinearLift k (TensorProduct.lift ((LinearMap.mul k⟦X⟧ (NicholsTwo k⟦X⟧)).compl₁₂
        (LinearMap.mulLeft k⟦X⟧ (c : NicholsTwo k⟦X⟧) ∘ₗ HopfAlgebra.antipode k⟦X⟧)
        LinearMap.id)) (toCompletion k _ (rMatrix h s)) = 1 + s • xy := by
  rw [completionLinearLift_toCompletion]
  exact apply_rMatrix_of_apply_rTensor hh _ (lift_c_mul_antipode_mul_rTensor s)

/-- The extension of `a ⊗ b ↦ S(b) c a` sends the image of `R_s` to `1 + s xy`. -/
theorem completionLinearLift_flip_antipode_mul_c_mul_rMatrix (hh : 2 * h = 1) (s : k⟦X⟧) :
    completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ (NicholsTwo k⟦X⟧)).flip.compl₁₂ LinearMap.id
          (LinearMap.mulRight k⟦X⟧ (c : NicholsTwo k⟦X⟧) ∘ₗ HopfAlgebra.antipode k⟦X⟧)))
      (toCompletion k _ (rMatrix h s)) = 1 + s • xy := by
  rw [completionLinearLift_toCompletion]
  exact apply_rMatrix_of_apply_rTensor hh _ (lift_flip_antipode_mul_c_mul_rTensor s)

/-- The extension of `a ⊗ b ↦ b a c` sends the image of `R_s` to `1 - s xy`. -/
theorem completionLinearLift_flip_mul_mul_c_rMatrix (hh : 2 * h = 1) (s : k⟦X⟧) :
    completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ (NicholsTwo k⟦X⟧)).flip.compl₁₂
          (LinearMap.mulRight k⟦X⟧ (c : NicholsTwo k⟦X⟧)) LinearMap.id))
      (toCompletion k _ (rMatrix h s)) = 1 - s • xy := by
  rw [completionLinearLift_toCompletion]
  exact apply_rMatrix_of_apply_rTensor hh _ (lift_flip_mul_mul_c_rTensor s)

/-- Over `ℚ⟦X⟧` the elements `1 - X xy` and `1 + X xy` of `E(2)` differ. -/
theorem one_sub_X_smul_xy_ne :
    (1 : NicholsTwo ℚ⟦X⟧) - (X : ℚ⟦X⟧) • xy ≠ 1 + (X : ℚ⟦X⟧) • xy :=
  one_sub_smul_xy_ne_one_add fun h0 => by
    have h1 := congrArg (PowerSeries.coeff (R := ℚ) 1) h0
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm, coeff_C_mul, coeff_one_X,
      map_zero] at h1
    norm_num at h1

/-- Over `ℚ⟦X⟧` the element `1 - X xy` of `E(2)` is not its own negative. -/
theorem neg_one_sub_X_smul_xy_ne :
    -((1 : NicholsTwo ℚ⟦X⟧) - (X : ℚ⟦X⟧) • xy) ≠ 1 - (X : ℚ⟦X⟧) • xy := fun h0 => by
  have h1 := congrArg (fun a : NicholsTwo ℚ⟦X⟧ => constantCoeff a.coeffOne) h0
  simp at h1
  norm_num at h1

/-- The constant power series `1/2` over `ℚ` is an inverse of `2`. -/
theorem two_mul_C_half : 2 * (C (2⁻¹ : ℚ) : ℚ⟦X⟧) = 1 := by
  rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm, ← map_mul]
  norm_num

end Hadic
