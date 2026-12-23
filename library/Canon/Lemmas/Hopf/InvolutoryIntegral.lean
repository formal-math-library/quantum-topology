/-
Integrals of a finite-dimensional involutory Hopf algebra whose dimension is not zero in the
field: the Hopf algebra and its dual are unimodular.
-/
import Canon.Lemmas.Hopf.DualIntegral
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.Hopf.Maschke

/-!
# Integrals of involutory Hopf algebras

Let `H` be a finite-dimensional Hopf algebra over a field `k` whose antipode is an involution
and whose dimension is not zero in `k`. The trace element and the trace form of
`Canon.Lemmas.Hopf.Maschke` are two-sided integrals, and integrals are unique up to a scalar, so

* `H` is unimodular: the left integrals in `H` are the right integrals in `H`;
* the dual of `H` is unimodular: the left integrals on `H` are the right integrals on `H`.

Let moreover `Λ` be a left integral in `H` and `μ` a left integral on `H` with `μ Λ = 1`. Then

* `Hopf.IsLeftIntegralOn.comp_antipode_eq_of_isInvolutory`: `μ ∘ S = μ`;
* `Hopf.rid_lTensor_lTensor_antipode_comul_mul`: the legs `Λ₁` and the forms `μ (S Λ₂ ·)` are
  dual bases, `∑ μ(S(Λ₂) h) Λ₁ = h` for every `h`;
* `Hopf.trace_eq_apply_mul'_map_antipode`: Radford's trace formula
  `tr f = ∑ μ(S(Λ₂) f(Λ₁))` for every linear endomorphism `f` of `H`;
* `Hopf.apply_mul'_comul_eq_trace_antipode`: `∑ μ(Λ₁ Λ₂) = tr S`.
-/

namespace Hopf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- A finite-dimensional involutory Hopf algebra whose dimension is not zero in the field is
unimodular. -/
theorem isUnimodular_of_isInvolutory (hS : IsInvolutory k H)
    (hd : (Module.finrank k H : k) ≠ 0) : IsUnimodular k H := by
  obtain ⟨Λ, φ, hΛ, hΛ', -, -, -, -, h1⟩ := exists_integral_pair_of_involutive hS hd
  have hΛ0 : Λ ≠ 0 := by
    rintro rfl
    simp at h1
  exact isUnimodular_iff_exists.2 ⟨Λ, hΛ0, hΛ, hΛ'⟩

/-- The dual of a finite-dimensional involutory Hopf algebra whose dimension is not zero in the
field is unimodular. -/
theorem Dual.isUnimodular_of_isInvolutory (hS : IsInvolutory k H)
    (hd : (Module.finrank k H : k) ≠ 0) : IsUnimodular k (Dual k H) := by
  obtain ⟨Λ, φ, -, -, hφ, hφ', -, -, h1⟩ := exists_integral_pair_of_involutive hS hd
  have hφ0 : WithConv.toConv φ ≠ (0 : Dual k H) := by
    intro h
    have h2 : φ = 0 := congrArg WithConv.ofConv h
    rw [h2] at h1
    simp at h1
  exact isUnimodular_iff_exists.2 ⟨WithConv.toConv φ, hφ0,
    (Dual.isLeftIntegral_toConv_iff φ).2 hφ, (Dual.isRightIntegral_toConv_iff φ).2 hφ'⟩

/-- In a finite-dimensional involutory Hopf algebra whose dimension is not zero in the field,
the left integrals are the right integrals. -/
theorem isLeftIntegral_iff_isRightIntegral_of_isInvolutory (hS : IsInvolutory k H)
    (hd : (Module.finrank k H : k) ≠ 0) (Λ : H) : IsLeftIntegral k Λ ↔ IsRightIntegral k Λ :=
  isUnimodular_of_isInvolutory hS hd Λ

/-- On a finite-dimensional involutory Hopf algebra whose dimension is not zero in the field,
the left integrals are the right integrals. -/
theorem isLeftIntegralOn_iff_isRightIntegralOn_of_isInvolutory (hS : IsInvolutory k H)
    (hd : (Module.finrank k H : k) ≠ 0) (μ : H →ₗ[k] k) :
    IsLeftIntegralOn k μ ↔ IsRightIntegralOn k μ :=
  Dual.isUnimodular_iff.1 (Dual.isUnimodular_of_isInvolutory hS hd) μ

section TraceFormula

open Coalgebra HopfAlgebra TensorProduct

section CommRing

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- `(id ⊗ φ) ((h ⊗ 1) * w) = h * (id ⊗ φ) w` for a linear form `φ` and `w` in `H ⊗ H`. -/
theorem rid_lTensor_left_mul (φ : H →ₗ[k] k) (h : H) (w : H ⊗[k] H) :
    TensorProduct.rid k H (φ.lTensor H ((h ⊗ₜ[k] (1 : H)) * w)) =
      h * TensorProduct.rid k H (φ.lTensor H w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add w₁ w₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]

/-- `(id ⊗ φ) ((id ⊗ S) w) = (id ⊗ φ ∘ S) w`. -/
theorem lTensor_lTensor_antipode (φ : H →ₗ[k] k) (w : H ⊗[k] H) :
    φ.lTensor H ((antipode k).lTensor H w) = (φ ∘ₗ antipode k).lTensor H w := by
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]

end CommRing

/-- On a finite-dimensional involutory Hopf algebra whose dimension is not zero in the field,
a left integral which takes the value `1` at a left integral of the algebra does not vanish at
the unit. -/
theorem IsLeftIntegralOn.apply_one_ne_zero_of_isInvolutory (hS : IsInvolutory k H)
    (hd : (Module.finrank k H : k) ≠ 0) {Λ : H} {μ : H →ₗ[k] k} (hΛ : IsLeftIntegral k Λ)
    (hμ : IsLeftIntegralOn k μ) (h1 : μ Λ = 1) : μ 1 ≠ 0 := by
  have hμr : IsRightIntegralOn k μ :=
    (isLeftIntegralOn_iff_isRightIntegralOn_of_isInvolutory hS hd μ).1 hμ
  have h := finrank_mul_apply_of_involutive hS hΛ hμr
  intro h0
  rw [h1, h0, mul_one, mul_zero] at h
  exact hd h

/-- On a finite-dimensional involutory Hopf algebra whose dimension is not zero in the field,
a left integral which takes the value `1` at a left integral of the algebra is invariant under
the antipode. -/
theorem IsLeftIntegralOn.comp_antipode_eq_of_isInvolutory (hS : IsInvolutory k H)
    (hd : (Module.finrank k H : k) ≠ 0) {Λ : H} {μ : H →ₗ[k] k} (hΛ : IsLeftIntegral k Λ)
    (hμ : IsLeftIntegralOn k μ) (h1 : μ Λ = 1) : μ ∘ₗ antipode k = μ := by
  have hμr : IsRightIntegralOn k μ :=
    (isLeftIntegralOn_iff_isRightIntegralOn_of_isInvolutory hS hd μ).1 hμ
  have hl : IsLeftIntegralOn k (μ ∘ₗ antipode k) := hμr.comp_antipode hS.bijective.1
  have hne := hμ.apply_one_ne_zero_of_isInvolutory hS hd hΛ h1
  ext x
  have h := left_integralOn_mul_right_integralOn hl hμr x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, antipode_one] at h
  exact mul_right_cancel₀ hne h

/-- **Dual bases from integrals.** In a finite-dimensional involutory Hopf algebra whose
dimension is not zero in the field, let `Λ` be a left integral and `μ` a left integral on the
algebra with `μ Λ = 1`. Then `∑ μ(S(Λ₂) h) Λ₁ = h` for every `h`. -/
theorem rid_lTensor_lTensor_antipode_comul_mul (hS : IsInvolutory k H)
    (hd : (Module.finrank k H : k) ≠ 0) {Λ : H} {μ : H →ₗ[k] k} (hΛ : IsLeftIntegral k Λ)
    (hμ : IsLeftIntegralOn k μ) (h1 : μ Λ = 1) (h : H) :
    TensorProduct.rid k H (μ.lTensor H ((antipode k).lTensor H (comul Λ) * ((1 : H) ⊗ₜ[k] h))) =
      h := by
  rw [← tmul_one_mul_lTensor_antipode_comul hΛ h, rid_lTensor_left_mul,
    lTensor_lTensor_antipode, hμ.comp_antipode_eq_of_isInvolutory hS hd hΛ h1, hμ Λ, h1,
    one_smul, mul_one]

/-- **Radford's trace formula**, for involutory Hopf algebras. In a finite-dimensional
involutory Hopf algebra whose dimension is not zero in the field, let `Λ` be a left integral
and `μ` a left integral on the algebra with `μ Λ = 1`. Then the trace of a linear endomorphism
`f` is `∑ μ(S(Λ₂) f(Λ₁))`. -/
theorem trace_eq_apply_mul'_map_antipode (hS : IsInvolutory k H)
    (hd : (Module.finrank k H : k) ≠ 0) {Λ : H} {μ : H →ₗ[k] k} (hΛ : IsLeftIntegral k Λ)
    (hμ : IsLeftIntegralOn k μ) (h1 : μ Λ = 1) (f : H →ₗ[k] H) :
    LinearMap.trace k H f = μ (LinearMap.mul' k H
      (TensorProduct.map (antipode k) f (TensorProduct.comm k H H (comul Λ)))) := by
  have hf : f = ∑ i ∈ (ℛ k Λ).index, dualTensorHom k H H
      ((μ ∘ₗ LinearMap.mulLeft k (antipode k ((ℛ k Λ).right i))) ⊗ₜ[k] f ((ℛ k Λ).left i)) := by
    ext h
    have h2 := rid_lTensor_lTensor_antipode_comul_mul hS hd hΛ hμ h1 h
    rw [← (ℛ k Λ).eq] at h2
    simp only [map_sum, LinearMap.lTensor_tmul, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, TensorProduct.rid_tmul] at h2
    conv_lhs => rw [← h2]
    simp
  conv_lhs => rw [hf]
  rw [map_sum]
  simp only [LinearMap.trace_eq_contract_apply, contractLeft_apply]
  rw [← (ℛ k Λ).eq]
  simp

/-- In a finite-dimensional involutory Hopf algebra whose dimension is not zero in the field,
let `Λ` be a left integral and `μ` a left integral on the algebra with `μ Λ = 1`. Then
`∑ μ(Λ₁ Λ₂)` is the trace of the antipode. -/
theorem apply_mul'_comul_eq_trace_antipode (hS : IsInvolutory k H)
    (hd : (Module.finrank k H : k) ≠ 0) {Λ : H} {μ : H →ₗ[k] k} (hΛ : IsLeftIntegral k Λ)
    (hμ : IsLeftIntegralOn k μ) (h1 : μ Λ = 1) :
    μ (LinearMap.mul' k H (comul Λ)) = LinearMap.trace k H (antipode k) := by
  rw [trace_eq_apply_mul'_map_antipode hS hd hΛ hμ h1]
  conv_lhs => rw [← hμ.comp_antipode_eq_of_isInvolutory hS hd hΛ h1]
  rw [← (ℛ k Λ).eq]
  simp [antipode_mul_antidistrib]

end TraceFormula

end Hopf
