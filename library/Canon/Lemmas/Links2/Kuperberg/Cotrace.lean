/-
Properties of the cotrace of a Hopf algebra.
-/
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.LarsonRadford.RegularElement
import Canon.Published2.Kuperberg.Cotrace

/-!
# Properties of the cotrace

The cotrace of a finite-dimensional Hopf algebra is the trace of the dual algebra, so that
convolution products of linear forms commute at it. For an involutory Hopf algebra of dimension not
zero in the field it is a two-sided integral fixed by the antipode, and it spans the left integrals.

* `Published2.Kuperberg.apply_cotrace`: the value of a linear form at the cotrace.
* `Published2.Kuperberg.cotrace_eq_regularElement`: the cotrace is `Hopf.regularElement`.
* `Published2.Kuperberg.exists_eq_smul_cotrace_iff`: the multiples of the cotrace are the two-sided
  integrals fixed by the antipode at which convolution products commute.
-/

open Coalgebra HopfAlgebra WithConv
open scoped TensorProduct

namespace Published2.Kuperberg

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The value of a linear form at the cotrace is its trace in the dual algebra. -/
theorem apply_cotrace (f : WithConv (H →ₗ[k] k)) :
    f (cotrace k H) = LinearMap.trace k _ (LinearMap.mulLeft k f) :=
  Module.apply_evalEquiv_symm_apply k H f.ofConv _

/-- Convolution products of linear forms commute at the cotrace. -/
theorem convMul_comm_cotrace (f g : WithConv (H →ₗ[k] k)) :
    (f * g) (cotrace k H) = (g * f) (cotrace k H) := by
  rw [apply_cotrace, apply_cotrace, LinearMap.mulLeft_mul, LinearMap.mulLeft_mul]
  exact LinearMap.trace_mul_comm k _ _

/-- The cotrace is the regular element. -/
theorem cotrace_eq_regularElement : cotrace k H = Hopf.regularElement k H := by
  refine Hopf.eq_of_forall_dual_apply_eq (k := k) fun f => ?_
  have h : (WithConv.linearEquiv k (H →ₗ[k] k)).conj (LinearMap.mulLeft k (toConv f)) =
      Module.Dual.transpose (R := k) (Hopf.evalLeft f) := by
    refine LinearMap.ext fun g => LinearMap.ext fun x => ?_
    change (toConv f * toConv g) x = g (Hopf.evalLeft f x)
    rw [Hopf.evalLeft_eq_sum f _ _ _ (ℛ k x).eq, (ℛ k x).convMul_apply, map_sum]
    simp
  rw [Hopf.apply_regularElement, ← LinearMap.trace_transpose' (Hopf.evalLeft f), ← h,
    LinearMap.trace_conj']
  exact apply_cotrace (toConv f)

/-- In an involutory Hopf algebra the cotrace is the trace element. -/
theorem cotrace_eq_traceElement (hS : Hopf.IsInvolutory k H) : cotrace k H = Hopf.traceElement k H := by
  rw [cotrace_eq_regularElement]
  exact Hopf.eq_of_forall_dual_apply_eq fun f => by
    rw [Hopf.apply_regularElement, Hopf.apply_traceElement,
      Hopf.antipode_comp_antipode_of_involutive hS, LinearMap.comp_id]

/-- The cotrace of an involutory Hopf algebra is a left integral. -/
theorem isLeftIntegral_cotrace (hS : Hopf.IsInvolutory k H) :
    Hopf.IsLeftIntegral k (cotrace k H) :=
  cotrace_eq_traceElement hS ▸ Hopf.mul_traceElement_of_field (k := k) (H := H)

/-- The counit of the cotrace of an involutory Hopf algebra is the dimension. -/
theorem counit_cotrace (hS : Hopf.IsInvolutory k H) :
    counit (R := k) (cotrace k H) = (Module.finrank k H : k) :=
  cotrace_eq_traceElement hS ▸ Hopf.counit_traceElement_of_involutive (k := k) (H := H) hS

section

variable (hS : Hopf.IsInvolutory k H) (hd : (Module.finrank k H : k) ≠ 0)
include hS hd

/-- The cotrace of an involutory Hopf algebra of dimension not zero in the field is a right
integral. -/
theorem isRightIntegral_cotrace : Hopf.IsRightIntegral k (cotrace k H) :=
  cotrace_eq_traceElement hS ▸ Hopf.traceElement_mul_of_involutive hS hd

/-- The antipode fixes the cotrace of an involutory Hopf algebra of dimension not zero in the
field. -/
theorem antipode_cotrace : antipode k (cotrace k H) = cotrace k H := by
  have h1 : antipode k (cotrace k H) * cotrace k H =
      counit (R := k) (cotrace k H) • antipode k (cotrace k H) := by
    conv_lhs => rw [← hS (cotrace k H), ← antipode_mul_antidistrib]
    rw [hS (cotrace k H), isLeftIntegral_cotrace hS, map_smul, counit_antipode]
  rw [isLeftIntegral_cotrace hS, counit_antipode, counit_cotrace hS] at h1
  exact (smul_right_injective H hd h1).symm

/-- The left integrals of an involutory Hopf algebra of dimension not zero in the field are the
multiples of the cotrace. -/
theorem isLeftIntegral_iff_exists_eq_smul_cotrace (C : H) :
    Hopf.IsLeftIntegral k C ↔ ∃ c : k, C = c • cotrace k H := by
  refine ⟨fun h => ⟨(Module.finrank k H : k)⁻¹ * counit (R := k) C, ?_⟩, ?_⟩
  · have h1 := isRightIntegral_cotrace hS hd C
    rw [h, counit_cotrace hS] at h1
    rw [mul_smul, ← h1, inv_smul_smul₀ hd]
  · rintro ⟨c, rfl⟩ x
    rw [mul_smul_comm, isLeftIntegral_cotrace hS, smul_comm]

/-- The multiples of the cotrace of an involutory Hopf algebra of dimension not zero in the field
are the two-sided integrals fixed by the antipode at which convolution products of linear forms
commute. -/
theorem exists_eq_smul_cotrace_iff (C : H) :
    (∃ c : k, C = c • cotrace k H) ↔
      Hopf.IsLeftIntegral k C ∧ Hopf.IsRightIntegral k C ∧
        (∀ f g : WithConv (H →ₗ[k] k), (f * g) C = (g * f) C) ∧ antipode k C = C := by
  refine ⟨?_, fun h => (isLeftIntegral_iff_exists_eq_smul_cotrace hS hd C).1 h.1⟩
  rintro ⟨c, rfl⟩
  refine ⟨(isLeftIntegral_iff_exists_eq_smul_cotrace hS hd _).2 ⟨c, rfl⟩, fun x => ?_, fun f g => ?_, ?_⟩
  · rw [smul_mul_assoc, isRightIntegral_cotrace hS hd, smul_comm]
  · exact (map_smul (f * g).ofConv _ _).trans ((congrArg _ (convMul_comm_cotrace f g)).trans
      (map_smul (g * f).ofConv _ _).symm)
  · rw [map_smul, antipode_cotrace hS hd]

end

end Published2.Kuperberg
