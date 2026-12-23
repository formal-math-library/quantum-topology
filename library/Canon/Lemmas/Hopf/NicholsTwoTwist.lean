/-
The ribbon element of Nichols' Hopf algebra `E(2)` and its inverse, from the R-matrix `R_s` and
the balancing element `c`, and what the formulas give when their factors are misplaced.
-/
import Canon.Lemmas.Hopf.NicholsTwo

/-!
# The formulas `∑ S(R₁) g R₂` and `∑ R₂ g R₁` in `E(2)`

Nichols' Hopf algebra `E(2)`, of rank eight, is not commutative, its antipode is not an
involution, and its balancing element `c` for the R-matrix `R_s` is not central.  The ribbon
element `1 - s xy` and its inverse `1 + s xy` are the images of `R_s = ∑ R₁ ⊗ R₂` under
`a ⊗ b ↦ S(a) c b` and `a ⊗ b ↦ b c a`.  The order of the factors matters: each of the maps
`a ⊗ b ↦ a c S(b)`, `a ⊗ b ↦ c S(a) b` and `a ⊗ b ↦ S(b) c a` sends `R_s` to `1 + s xy` instead
of `1 - s xy`, and `a ⊗ b ↦ b a c` sends it to `1 - s xy` instead of `1 + s xy`.
-/

namespace Hopf

namespace NicholsTwo

open TensorProduct

variable {R : Type*} [CommRing R]

/-- A bilinear map `φ` sends the two-tensor `T_s` to `∑ φ(αⱼ, βⱼ)`, the sum over the eight pure
tensors `αⱼ ⊗ βⱼ` of `T_s`. -/
theorem lift_rTensor (φ : NicholsTwo R →ₗ[R] NicholsTwo R →ₗ[R] NicholsTwo R) (s : R) :
    TensorProduct.lift φ (rTensor s) = ∑ j, φ (rLegFst s j) (rLegSnd j) := by
  rw [rTensor_eq_sum, map_sum]
  simp only [TensorProduct.lift.tmul]

/-- If a linear map sends `T_s` to `2 v`, it sends `R_s = h T_s` to `v` when `2 h = 1`. -/
theorem apply_rMatrix_of_apply_rTensor {h : R} (hh : 2 * h = 1)
    (F : NicholsTwo R ⊗[R] NicholsTwo R →ₗ[R] NicholsTwo R) {s : R} {v : NicholsTwo R}
    (hF : F (rTensor s) = (2 : R) • v) : F (rMatrix h s) = v := by
  have h2 : h * 2 = 1 := by linear_combination hh
  rw [rMatrix, map_smul, hF, smul_smul, h2, one_smul]

/-- The map `a ⊗ b ↦ S(a) c b` sends `T_s` to `2 (1 - s xy)`. -/
theorem lift_antipode_mul_c_mul_rTensor (s : R) :
    TensorProduct.lift ((LinearMap.mul R (NicholsTwo R)).compl₁₂
        (LinearMap.mulRight R (c : NicholsTwo R) ∘ₗ HopfAlgebra.antipode R) LinearMap.id)
      (rTensor s) = (2 : R) • (1 - s • xy) := by
  rw [lift_rTensor]
  simp only [Fin.sum_univ_eight, rLegFst, rLegSnd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply,
    LinearMap.mulRight_apply, LinearMap.id_apply]
  ext <;> simp <;> ring

/-- The map `a ⊗ b ↦ b c a` sends `T_s` to `2 (1 + s xy)`. -/
theorem lift_flip_mul_c_mul_rTensor (s : R) :
    TensorProduct.lift ((LinearMap.mul R (NicholsTwo R)).flip.compl₁₂ LinearMap.id
        (LinearMap.mulRight R (c : NicholsTwo R))) (rTensor s) = (2 : R) • (1 + s • xy) := by
  rw [lift_rTensor]
  simp only [Fin.sum_univ_eight, rLegFst, rLegSnd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply',
    LinearMap.mulRight_apply, LinearMap.id_apply]
  ext <;> simp <;> ring

/-- The map `a ⊗ b ↦ a c S(b)`, with the antipode on the second factor, sends `T_s` to
`2 (1 + s xy)`. -/
theorem lift_mul_c_mul_antipode_rTensor (s : R) :
    TensorProduct.lift ((LinearMap.mul R (NicholsTwo R)).compl₁₂
        (LinearMap.mulRight R (c : NicholsTwo R)) (HopfAlgebra.antipode R))
      (rTensor s) = (2 : R) • (1 + s • xy) := by
  rw [lift_rTensor]
  simp only [Fin.sum_univ_eight, rLegFst, rLegSnd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.mulRight_apply]
  ext <;> simp <;> ring

/-- The map `a ⊗ b ↦ c S(a) b`, with the balancing element on the left, sends `T_s` to
`2 (1 + s xy)`. -/
theorem lift_c_mul_antipode_mul_rTensor (s : R) :
    TensorProduct.lift ((LinearMap.mul R (NicholsTwo R)).compl₁₂
        (LinearMap.mulLeft R (c : NicholsTwo R) ∘ₗ HopfAlgebra.antipode R) LinearMap.id)
      (rTensor s) = (2 : R) • (1 + s • xy) := by
  rw [lift_rTensor]
  simp only [Fin.sum_univ_eight, rLegFst, rLegSnd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.id_apply]
  ext <;> simp <;> ring

/-- The map `a ⊗ b ↦ S(b) c a`, with the two factors exchanged, sends `T_s` to
`2 (1 + s xy)`. -/
theorem lift_flip_antipode_mul_c_mul_rTensor (s : R) :
    TensorProduct.lift ((LinearMap.mul R (NicholsTwo R)).flip.compl₁₂ LinearMap.id
        (LinearMap.mulRight R (c : NicholsTwo R) ∘ₗ HopfAlgebra.antipode R))
      (rTensor s) = (2 : R) • (1 + s • xy) := by
  rw [lift_rTensor]
  simp only [Fin.sum_univ_eight, rLegFst, rLegSnd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply',
    LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.id_apply]
  ext <;> simp <;> ring

/-- The map `a ⊗ b ↦ b a c`, with the balancing element on the right, sends `T_s` to
`2 (1 - s xy)`. -/
theorem lift_flip_mul_mul_c_rTensor (s : R) :
    TensorProduct.lift ((LinearMap.mul R (NicholsTwo R)).flip.compl₁₂
        (LinearMap.mulRight R (c : NicholsTwo R)) LinearMap.id) (rTensor s) =
      (2 : R) • (1 - s • xy) := by
  rw [lift_rTensor]
  simp only [Fin.sum_univ_eight, rLegFst, rLegSnd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply',
    LinearMap.mulRight_apply, LinearMap.id_apply]
  ext <;> simp <;> ring

/-- The elements `1 - s xy` and `1 + s xy` differ when `2 s ≠ 0`: their coefficients of `xy`
are `-s` and `s`. -/
theorem one_sub_smul_xy_ne_one_add {s : R} (hs : 2 * s ≠ 0) :
    (1 : NicholsTwo R) - s • xy ≠ 1 + s • xy := by
  intro h
  have h1 := congrArg coeffXYLin h
  simp at h1
  exact hs (by linear_combination -h1)

end NicholsTwo

end Hopf
