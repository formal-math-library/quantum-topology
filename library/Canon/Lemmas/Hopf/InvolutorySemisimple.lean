/-
The normalised integral of an involutory Hopf algebra: it is two-sided and cocommutative, and its
values are traces.
-/
import Canon.Lemmas.Hopf.InvolutoryIntegral
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The normalised integral of an involutory Hopf algebra

Let `H` be a finite-dimensional Hopf algebra over a field `k` whose antipode is an involution and
whose dimension `n` is not zero in `k`, and let `Λ` be a left integral with `ε Λ = 1`.

* `Hopf.smul_eq_traceElement`: `n • Λ` is the trace element of `H`.
* `Hopf.comm_comul_eq_of_isLeftIntegral`: `Δ Λ` is invariant under the flip, so evaluation at `Λ`
  is a trace on the dual algebra.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Hopf

section CommRing

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Module.Free k H] [Module.Finite k H]

/-- `(ψ ⊗ φ) (Δ Λ) = tr (E φ ∘ E ψ)` for the trace element `Λ` of a Hopf algebra whose antipode is
an involution, with `E φ` the map `a ↦ ∑ φ(a₁) a₂`. -/
theorem dualDistrib_comul_traceElement (hS : IsInvolutory k H) (ψ φ : H →ₗ[k] k) :
    TensorProduct.dualDistrib k H H (ψ ⊗ₜ[k] φ) (comul (traceElement k H)) =
      LinearMap.trace k H (evalLeft φ ∘ₗ evalLeft ψ) := by
  have h : TensorProduct.dualDistrib k H H (ψ ⊗ₜ[k] φ) (comul (traceElement k H)) =
      (φ ∘ₗ evalLeft ψ) (traceElement k H) := by
    rw [LinearMap.comp_apply, evalLeft_apply]
    generalize comul (R := k) (traceElement k H) = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [h, apply_traceElement, antipode_comp_antipode_of_involutive hS, LinearMap.comp_id,
    evalLeft_comp_evalLeft]

/-- The coproduct of the trace element of an involutory Hopf algebra is invariant under the
flip. -/
theorem comm_comul_traceElement (hS : IsInvolutory k H) :
    TensorProduct.comm k H H (comul (traceElement k H)) = comul (traceElement k H) := by
  apply (Module.evalEquiv k (H ⊗[k] H)).injective
  refine LinearMap.ext fun F => ?_
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply]
  obtain ⟨t, rfl⟩ := (TensorProduct.dualDistribEquiv k H H).surjective F
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul ψ φ =>
    have e : TensorProduct.dualDistribEquiv k H H (ψ ⊗ₜ[k] φ) =
        TensorProduct.dualDistrib k H H (ψ ⊗ₜ[k] φ) := rfl
    have h : ∀ w : H ⊗[k] H, TensorProduct.dualDistrib k H H (ψ ⊗ₜ[k] φ)
        (TensorProduct.comm k H H w) = TensorProduct.dualDistrib k H H (φ ⊗ₜ[k] ψ) w := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [mul_comm]
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [e, h, dualDistrib_comul_traceElement hS, dualDistrib_comul_traceElement hS,
      LinearMap.trace_comp_comm']

end CommRing

section Field

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

variable [FiniteDimensional k H]

/-- If `S ∘ S = id` and `Λ` is a left integral with `ε Λ = 1`, the trace element is `dim H`
times `Λ`. -/
theorem smul_eq_traceElement (hS : IsInvolutory k H) {Λ : H} (hΛ : IsLeftIntegral k Λ)
    (h1 : counit (R := k) Λ = 1) :
    (Module.finrank k H : k) • Λ = traceElement k H := by
  have h0 : Λ ≠ 0 := by
    rintro rfl
    simp at h1
  obtain ⟨c, hc⟩ := leftIntegral_eq_smul h0 hΛ (mul_traceElement_of_field (k := k) (H := H))
  have h2 := counit_traceElement_of_involutive (k := k) (H := H) hS
  rw [hc, map_smul, h1, smul_eq_mul, mul_one] at h2
  rw [hc, h2]

/-- In an involutory Hopf algebra whose dimension is not zero in the field, the coproduct of the
normalised left integral is invariant under the flip. -/
theorem comm_comul_eq_of_isLeftIntegral (hS : IsInvolutory k H)
    (hd : (Module.finrank k H : k) ≠ 0) {Λ : H} (hΛ : IsLeftIntegral k Λ)
    (h1 : counit (R := k) Λ = 1) :
    TensorProduct.comm k H H (comul Λ) = comul Λ := by
  have h := comm_comul_traceElement (k := k) (H := H) hS
  rw [← smul_eq_traceElement hS hΛ h1, map_smul, map_smul] at h
  exact smul_right_injective _ hd h

end Field

end Hopf
