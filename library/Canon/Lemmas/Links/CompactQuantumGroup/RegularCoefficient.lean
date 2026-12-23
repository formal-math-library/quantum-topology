import Canon.Lemmas.Links.CompactQuantumGroup.HaarGNSMap
import Canon.Published.CompactQuantumGroup.RegularCorepresentation

/-!
# Coefficients of the right regular corepresentation

For the GNS map `Λ` of the Haar state `h` the coefficient of the right regular corepresentation at
`Λ y` and `Λ x` is `(h ⊗ id) ((y* ⊗ 1) Δ x)`.

## Main results

* `Published.CompactQuantumGroup.IsHaarGNSMap.isMatrixCoefficient_regularCoeff`: the coefficients
  are those of the corepresentation.
* `Published.CompactQuantumGroup.IsHaarGNSMap.regularCoeff_map_map`: their values.
-/

noncomputable section

open scoped InnerProductSpace
open CompactMatrixQuantumGroup CStarMinTensor StandardForms.CompactQuantumGroup

universe u

namespace Published.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {h : A →ₗ[ℂ] ℂ} {Λ : A →L[ℂ] H}

namespace IsHaarGNSMap

variable (hΔ : IsCompactQuantumGroup Δ) (hΛ : IsHaarGNSMap Δ h Λ)

/-- The coefficients in the sense of the notion of a matrix coefficient. -/
theorem isMatrixCoefficient_regularCoeff (ξ η : H) :
    IsMatrixCoefficient (regularCorepresentation hΔ hΛ) ξ η (regularCoeff hΔ hΛ ξ η) :=
  QuantumCorep.isMatrixCoefficient_coeff hΛ.norm_map_one ξ η

/-- The coefficient at `ξ` and `Λ a` is `(⟪ξ, Λ ·⟫ ⊗ id) (Δ a)`. -/
theorem regularCoeff_map (ξ : H) (a : A) :
    regularCoeff hΔ hΛ ξ (Λ a) = leftConv Δ ((innerSL ℂ ξ).comp Λ) a :=
  (QuantumCorep.eq_coeff_of_isMatrixCoefficient hΛ.norm_map_one
    ((existsUnique_isMatrixCoefficient hΔ hΛ).choose_spec.1 ξ a)).symm

/-- The coefficient at `Λ y` and `Λ x` is `(h ⊗ id) ((y* ⊗ 1) Δ x)`. -/
theorem regularCoeff_map_map {h : StrongDual ℂ A} (hΛ : IsHaarGNSMap Δ h.toLinearMap Λ) (x y : A) :
    regularCoeff hΔ hΛ (Λ y) (Λ x) = sliceLeft h (tmul (star y) 1 * Δ x) := by
  rw [regularCoeff_map]
  refine DFunLike.congr_fun (CStarMinTensor.clm_ext (S := sliceLeft ((innerSL ℂ (Λ y)).comp Λ))
    (T := (sliceLeft h).comp (ContinuousLinearMap.mul ℂ _ (tmul (star y) 1))) fun a b => ?_) (Δ x)
  have h' : (innerSL ℂ (Λ y)).comp Λ a = h (star y * a) := hΛ.inner_apply y a
  rw [sliceLeft_tmul, h', ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    tmul_mul_tmul, one_mul, sliceLeft_tmul]

end IsHaarGNSMap

end Published.CompactQuantumGroup

end
