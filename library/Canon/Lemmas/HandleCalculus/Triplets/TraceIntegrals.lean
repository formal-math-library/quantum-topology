/-
Traces as integrals on a semisimple Hopf algebra, and the trace of an idempotent element.
-/
import Canon.Hopf.Integral
import Canon.Lemmas.HandleCalculus.TripletDichromatic.RepRibbon
import Canon.Lemmas.Hopf.Dual
import Canon.Lemmas.Hopf.DualIntegral
import Canon.Lemmas.Hopf.Integral
import Canon.Lemmas.Hopf.LarsonRadford
import Canon.Lemmas.Hopf.Maschke
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Trace forms of semisimple Hopf algebras

Let the field be algebraically closed with `k ⊇ ℚ` and let `H` be semisimple of finite dimension.
Then the trace `μ` of left multiplication is an integral on `H` from both sides, there is one
normalised integral `e` in `H`, and `μ e = 1`, `μ 1 = dim H`.

## Main results

* `HandleCalculus.existsUnique_integral`: the normalised two-sided integral.
* `HandleCalculus.isIntegralOn_mulTrace`: the trace form is a two-sided integral.
* `HandleCalculus.exists_pos_natCast_eq_mulTrace`: the trace form is a positive integer at a
  non-zero idempotent.
-/

noncomputable section

open Coalgebra TensorProduct

namespace HandleCalculus

universe u

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] [IsSemisimpleRing H]

variable (k H) in
/-- The dual of a semisimple Hopf algebra is semisimple. -/
theorem isSemisimpleRing_dual : IsSemisimpleRing (Hopf.Dual k H) := by
  have hd : (Module.finrank k (Hopf.Dual k H) : k) ≠ 0 := by
    rw [(Hopf.Dual.linearEquiv k H).finrank_eq, Subspace.dual_finrank_eq]
    exact finrank_ne_zero k H
  exact Hopf.isSemisimpleRing_of_involutive
    (Hopf.Dual.isInvolutory (Hopf.isInvolutory_of_isSemisimpleRing k H)) hd

variable (k H) in
/-- The trace form is the trace functional of the involutory Hopf algebra. -/
theorem mulTrace_eq_traceFunctional :
    LinearMap.trace k H ∘ₗ LinearMap.mul k H = Hopf.traceFunctional k H := by
  refine LinearMap.ext fun x => ?_
  rw [Hopf.traceFunctional_apply,
    Hopf.antipode_comp_antipode_of_involutive (Hopf.isInvolutory_of_isSemisimpleRing k H),
    LinearMap.comp_id]
  rfl

variable (k H) in
/-- The trace of left multiplication is a two-sided integral on a semisimple Hopf algebra. -/
theorem isIntegralOn_mulTrace :
    Hopf.IsLeftIntegralOn k (LinearMap.trace k H ∘ₗ LinearMap.mul k H) ∧
      Hopf.IsRightIntegralOn k (LinearMap.trace k H ∘ₗ LinearMap.mul k H) := by
  rw [mulTrace_eq_traceFunctional]
  exact ⟨Hopf.rid_lTensor_traceFunctional_comul_of_field,
    Hopf.lid_rTensor_traceFunctional_comul_of_involutive
      (Hopf.isInvolutory_of_isSemisimpleRing k H) (finrank_ne_zero k H)⟩

omit [IsAlgClosed k] [CharZero k] in
variable (k H) in
omit [FiniteDimensional k H] in
/-- A semisimple Hopf algebra has exactly one two-sided integral of counit one. -/
theorem existsUnique_integral :
    ∃! e : H, Hopf.IsLeftIntegral k e ∧ Hopf.IsRightIntegral k e ∧
      counit (R := k) e = 1 := by
  obtain ⟨e, hl, hr, (hε : counit (R := k) e = 1)⟩ :=
    Hopf.exists_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  refine ⟨e, ⟨hl, hr, hε⟩, fun y hy => ?_⟩
  calc y = counit (R := k) e • y := by rw [hε, one_smul]
    _ = e * y := (hy.1 e).symm
    _ = counit (R := k) y • e := hr y
    _ = e := by rw [hy.2.2, one_smul]

omit [IsAlgClosed k] [CharZero k] [FiniteDimensional k H] [IsSemisimpleRing H] in
/-- The trace of left multiplication is cyclic. -/
theorem mulTrace_mul_comm (x y : H) :
    (LinearMap.trace k H ∘ₗ LinearMap.mul k H) (x * y) =
      (LinearMap.trace k H ∘ₗ LinearMap.mul k H) (y * x) := by
  have h : ∀ a b : H, LinearMap.mul k H (a * b) = LinearMap.mulLeft k a * LinearMap.mulLeft k b :=
    fun a b => LinearMap.ext fun z => mul_assoc a b z
  simp only [LinearMap.comp_apply, h]
  exact LinearMap.trace_mul_comm k _ _

omit [IsAlgClosed k] [CharZero k] [IsSemisimpleRing H] in
/-- The trace form takes the value `dim H` at the unit. -/
theorem mulTrace_one :
    (LinearMap.trace k H ∘ₗ LinearMap.mul k H) 1 = (Module.finrank k H : k) := by
  have h : LinearMap.mul k H 1 = LinearMap.id := LinearMap.ext fun z => one_mul z
  rw [LinearMap.comp_apply, h, LinearMap.trace_id]

/-- The trace form takes the value one at the normalised integral. -/
theorem mulTrace_integral {e : H} (he : Hopf.IsRightIntegral k e)
    (hε : counit (R := k) e = 1) : (LinearMap.trace k H ∘ₗ LinearMap.mul k H) e = 1 := by
  rw [mulTrace_eq_traceFunctional, Hopf.traceFunctional_apply_of_right_integral he, hε]

omit [IsAlgClosed k] [IsSemisimpleRing H] in
omit [CharZero k] in
/-- The trace of left multiplication by a non-zero idempotent is a positive integer. -/
theorem exists_pos_natCast_eq_mulTrace {a : H} (ha : a * a = a) (ha0 : a ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ LinearMap.trace k H (LinearMap.mulLeft k a) = (n : k) := by
  have h : IsIdempotentElem (LinearMap.mulLeft k a) := LinearMap.ext fun z => by
    show a * (a * z) = a * z
    rw [← mul_assoc, ha]
  refine ⟨Module.finrank k (LinearMap.range (LinearMap.mulLeft k a)), ?_,
    (LinearMap.IsIdempotentElem.isProj_range _ h).trace⟩
  refine Nat.pos_of_ne_zero fun h0 => ha0 ?_
  have hm : a * 1 ∈ LinearMap.range (LinearMap.mulLeft k a) := ⟨1, rfl⟩
  rw [Submodule.finrank_eq_zero.1 h0, Submodule.mem_bot, mul_one] at hm
  exact hm

end HandleCalculus
