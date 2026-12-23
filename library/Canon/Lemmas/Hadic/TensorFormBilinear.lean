/-
The value of the tensor product of two linear forms on an element of a completed tensor product
is bilinear in the two forms.
-/
import Canon.Lemmas.Hadic.Linear

/-!
# Bilinearity of `φ ⊗̂ ψ` in the two forms

* `Hadic.completedTensorForm_add_left`, `Hadic.completedTensorForm_smul_left`,
  `Hadic.completedTensorForm_add_right`, `Hadic.completedTensorForm_smul_right`: the form
  `φ ⊗̂ ψ` is additive and homogeneous in `φ` and in `ψ`.
* `Hadic.completedTensorFormBilin k w`: the bilinear map `(φ, ψ) ↦ (φ ⊗̂ ψ)(w)`.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B]

/-- The form `φ ⊗̂ ψ` is additive in `φ`. -/
theorem completedTensorForm_add_left (φ φ' : A →ₗ[k⟦X⟧] k⟦X⟧) (ψ : B →ₗ[k⟦X⟧] k⟦X⟧) :
    completedTensorForm k (φ + φ') ψ = completedTensorForm k φ ψ + completedTensorForm k φ' ψ :=
  completedTensor_linearMap_ext k fun a b => by
    rw [LinearMap.add_apply, completedTensorForm_tmul, completedTensorForm_tmul,
      completedTensorForm_tmul, LinearMap.add_apply, add_mul]

/-- The form `φ ⊗̂ ψ` is homogeneous in `φ`. -/
theorem completedTensorForm_smul_left (c : k⟦X⟧) (φ : A →ₗ[k⟦X⟧] k⟦X⟧) (ψ : B →ₗ[k⟦X⟧] k⟦X⟧) :
    completedTensorForm k (c • φ) ψ = c • completedTensorForm k φ ψ :=
  completedTensor_linearMap_ext k fun a b => by
    rw [LinearMap.smul_apply, completedTensorForm_tmul, completedTensorForm_tmul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The form `φ ⊗̂ ψ` is additive in `ψ`. -/
theorem completedTensorForm_add_right (φ : A →ₗ[k⟦X⟧] k⟦X⟧) (ψ ψ' : B →ₗ[k⟦X⟧] k⟦X⟧) :
    completedTensorForm k φ (ψ + ψ') = completedTensorForm k φ ψ + completedTensorForm k φ ψ' :=
  completedTensor_linearMap_ext k fun a b => by
    rw [LinearMap.add_apply, completedTensorForm_tmul, completedTensorForm_tmul,
      completedTensorForm_tmul, LinearMap.add_apply, mul_add]

/-- The form `φ ⊗̂ ψ` is homogeneous in `ψ`. -/
theorem completedTensorForm_smul_right (c : k⟦X⟧) (φ : A →ₗ[k⟦X⟧] k⟦X⟧) (ψ : B →ₗ[k⟦X⟧] k⟦X⟧) :
    completedTensorForm k φ (c • ψ) = c • completedTensorForm k φ ψ :=
  completedTensor_linearMap_ext k fun a b => by
    rw [LinearMap.smul_apply, completedTensorForm_tmul, completedTensorForm_tmul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The value `(φ ⊗̂ ψ)(w)` on an element `w` of a completed tensor product, as a bilinear map
in the two linear forms. -/
noncomputable def completedTensorFormBilin (w : completedTensor k A B) :
    (A →ₗ[k⟦X⟧] k⟦X⟧) →ₗ[k⟦X⟧] (B →ₗ[k⟦X⟧] k⟦X⟧) →ₗ[k⟦X⟧] k⟦X⟧ :=
  LinearMap.mk₂ k⟦X⟧ (fun φ ψ => completedTensorForm k φ ψ w)
    (fun φ φ' ψ => by rw [completedTensorForm_add_left, LinearMap.add_apply])
    (fun c φ ψ => by rw [completedTensorForm_smul_left, LinearMap.smul_apply])
    (fun φ ψ ψ' => by rw [completedTensorForm_add_right, LinearMap.add_apply])
    (fun c φ ψ => by rw [completedTensorForm_smul_right, LinearMap.smul_apply])

/-- The value of the bilinear map `completedTensorFormBilin k w` at two linear forms `φ` and `ψ` is
`completedTensorForm k φ ψ w`. -/
theorem completedTensorFormBilin_apply (w : completedTensor k A B) (φ : A →ₗ[k⟦X⟧] k⟦X⟧)
    (ψ : B →ₗ[k⟦X⟧] k⟦X⟧) :
    completedTensorFormBilin k w φ ψ = completedTensorForm k φ ψ w :=
  rfl

end Hadic
