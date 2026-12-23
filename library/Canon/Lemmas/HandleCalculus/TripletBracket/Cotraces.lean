/-
The cotraces of the three Hopf algebras of the triplet of a morphism out of a Drinfeld double.
-/
import Canon.Hopf.DoubleTriplet
import Canon.Hopf.Integral
import Canon.Lemmas.HandleCalculus.Triplets.TraceIntegrals
import Canon.Lemmas.Hopf.DualIntegral
import Canon.Lemmas.Hopf.InvolutoryIntegral
import Canon.Lemmas.Hopf.LarsonRadford
import Canon.Lemmas.Hopf.LarsonRadford.RegularElement

/-!
# Cotraces of `H*cop,op`, `Hcop` and `K*`

The trisection bracket puts the cotrace of its colour on every curve.  For semisimple `H` and `K`
these are integrals: the trace form `μ_H`, the multiple `dim H • e` of the integral of counit
`1`, and the trace form `μ_K`.

## Main results

* `HandleCalculus.regularElement_eq_of_isRightIntegral`.
* `HandleCalculus.isCotrace_regularElement`: it is a cocommutative two-sided integral fixed by
  the antipode.
* `HandleCalculus.regularElement_dual`, `HandleCalculus.regularElement_opCop_dual`,
  `HandleCalculus.regularElement_cop`.
-/

open Coalgebra HopfAlgebra WithConv

noncomputable section

namespace HandleCalculus

universe u

variable {k X : Type u} [Field k] [CharZero k] [Ring X] [HopfAlgebra k X] [FiniteDimensional k X]

/-- The regular element of an involutory Hopf algebra is every right integral of counit the
dimension. -/
theorem regularElement_eq_of_isRightIntegral (hS : Hopf.IsInvolutory k X) {e : X}
    (he : Hopf.IsRightIntegral k e) (hc : counit (R := k) e = (Module.finrank k X : k)) :
    Hopf.regularElement k X = e := by
  have hreg : Hopf.regularElement k X = Hopf.traceElement k X :=
    Hopf.eq_of_forall_dual_apply_eq fun φ => by
      rw [Hopf.apply_regularElement, Hopf.apply_traceElement,
        Hopf.antipode_comp_antipode_of_involutive hS, LinearMap.comp_id]
  have h : e * Hopf.traceElement k X = (Module.finrank k X : k) • e := by
    rw [he (Hopf.traceElement k X), Hopf.counit_traceElement_of_involutive hS]
  rw [Hopf.mul_traceElement_of_field, hc] at h
  rw [hreg]
  exact (isUnit_iff_ne_zero.2 (finrank_ne_zero k X)).smul_left_cancel.1 h

omit [CharZero k] in
/-- The antipode of the co-opposite of an involutory Hopf algebra is the antipode. -/
theorem cop_antipode_eq (hS : Hopf.IsInvolutory k X) (x : X) :
    antipode k (A := Hopf.Cop k X) x = (antipode k x : X) := by
  refine (Hopf.Cop.antipode_def k X x).trans ?_
  conv_lhs => rw [← hS x]
  exact Hopf.DrinfeldDouble.antipodeInv_antipode k X _

omit [CharZero k] in
/-- The co-opposite of an involutory Hopf algebra is involutory. -/
theorem isInvolutory_cop (hS : Hopf.IsInvolutory k X) : Hopf.IsInvolutory k (Hopf.Cop k X) :=
  fun x => ((congrArg (antipode k (A := Hopf.Cop k X)) (cop_antipode_eq hS x)).trans
    (cop_antipode_eq hS _)).trans (hS x)

omit [CharZero k] [FiniteDimensional k X] in
/-- The dual has the dimension of the algebra. -/
theorem finrank_dual : Module.finrank k (Hopf.Dual k X) = Module.finrank k X :=
  (Hopf.Dual.linearEquiv k X).finrank_eq.trans Subspace.dual_finrank_eq

/-- The element `Λ` has the properties of a cotrace: it is a two-sided integral, its iterated
coproducts are cyclic, and the antipode fixes it. -/
structure IsCotrace (k : Type*) {A : Type*} [Field k] [Ring A] [HopfAlgebra k A] (Λ : A) :
    Prop where
  /-- It is a left integral. -/
  left : Hopf.IsLeftIntegral k Λ
  /-- It is a right integral. -/
  right : Hopf.IsRightIntegral k Λ
  /-- Convolution products of forms can be exchanged at it. -/
  comm : ∀ φ ψ : WithConv (A →ₗ[k] k), (φ * ψ) Λ = (ψ * φ) Λ
  /-- The antipode fixes it. -/
  antipode_eq : antipode k Λ = Λ

omit [CharZero k] in
/-- Convolution products of forms can be exchanged at the regular element. -/
theorem regularElement_convMul_comm (φ ψ : WithConv (X →ₗ[k] k)) :
    (φ * ψ) (Hopf.regularElement k X) = (ψ * φ) (Hopf.regularElement k X) := by
  have h : ∀ φ ψ : WithConv (X →ₗ[k] k),
      Hopf.evalLeft (φ * ψ).ofConv = Hopf.evalLeft ψ.ofConv ∘ₗ Hopf.evalLeft φ.ofConv := by
    intro φ ψ
    rw [Hopf.evalLeft_comp_evalLeft]
    refine congrArg _ (LinearMap.ext fun x => ?_)
    rw [LinearMap.convMul_apply, LinearMap.comp_apply, Hopf.evalLeft_apply]
    induction comul (R := k) x with
    | zero => simp
    | tmul a b => simp
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [Hopf.apply_regularElement, Hopf.apply_regularElement, h, h]
  exact LinearMap.trace_comp_comm' _ _

/-- The regular element of an involutory Hopf algebra has the properties of a cotrace. -/
theorem isCotrace_regularElement (hS : Hopf.IsInvolutory k X) :
    IsCotrace k (Hopf.regularElement k X) := by
  have hreg : Hopf.regularElement k X = Hopf.traceElement k X :=
    Hopf.eq_of_forall_dual_apply_eq fun φ => by
      rw [Hopf.apply_regularElement, Hopf.apply_traceElement,
        Hopf.antipode_comp_antipode_of_involutive hS, LinearMap.comp_id]
  have hl : Hopf.IsLeftIntegral k (Hopf.regularElement k X) := fun x => by
    rw [hreg]; exact Hopf.mul_traceElement_of_field x
  have hr : Hopf.IsRightIntegral k (Hopf.regularElement k X) := fun x => by
    rw [hreg]; exact Hopf.traceElement_mul_of_involutive hS (finrank_ne_zero k X) x
  have hc : counit (R := k) (Hopf.regularElement k X) = (Module.finrank k X : k) := by
    rw [hreg, Hopf.counit_traceElement_of_involutive hS]
  refine ⟨hl, hr, regularElement_convMul_comm, ?_⟩
  refine (regularElement_eq_of_isRightIntegral hS (fun x => ?_)
    (by rw [HopfAlgebra.counit_antipode, hc])).symm
  conv_lhs => rw [← hS x]
  rw [← antipode_mul_antidistrib, hl (antipode k x), map_smul, HopfAlgebra.counit_antipode]

variable [IsAlgClosed k] [IsSemisimpleRing X]

/-- The cotrace of `K*` is the trace form of `K`. -/
theorem regularElement_dual :
    Hopf.regularElement k (Hopf.Dual k X) = toConv (LinearMap.trace k X ∘ₗ LinearMap.mul k X) := by
  have hS := Hopf.isInvolutory_of_isSemisimpleRing k X
  refine regularElement_eq_of_isRightIntegral (Hopf.Dual.isInvolutory hS)
    ((Hopf.Dual.isRightIntegral_toConv_iff _).2 (isIntegralOn_mulTrace k X).2) ?_
  rw [finrank_dual]
  exact (Hopf.Dual.counit_apply k X _).trans mulTrace_one

/-- The cotrace of `H*cop,op` is the trace form of `H`. -/
theorem regularElement_opCop_dual :
    Hopf.regularElement k (Hopf.OpCop k (Hopf.Dual k X)) =
      Hopf.OpCop.of k (Hopf.Dual k X) (toConv (LinearMap.trace k X ∘ₗ LinearMap.mul k X)) := by
  have hS := Hopf.isInvolutory_of_isSemisimpleRing k X
  refine regularElement_eq_of_isRightIntegral (X := Hopf.OpCop k (Hopf.Dual k X))
    (fun x => Hopf.Dual.isInvolutory hS x) (fun f => ?_) ?_
  · have h := (Hopf.Dual.isLeftIntegral_toConv_iff _).2 (isIntegralOn_mulTrace k X).1
      ((Hopf.OpCop.of k (Hopf.Dual k X)).symm f)
    exact h
  · refine (Hopf.Dual.counit_apply k X _).trans (mulTrace_one.trans ?_)
    exact congrArg (fun n : ℕ => (n : k)) (finrank_dual (k := k) (X := X)).symm

omit [IsAlgClosed k] [IsSemisimpleRing X] in
/-- The cotrace of `Hcop` is `dim H` times the integral of counit `1`. -/
theorem regularElement_cop (hS : Hopf.IsInvolutory k X) {e : X} (he : Hopf.IsRightIntegral k e)
    (hc : counit (R := k) e = 1) :
    Hopf.regularElement k (Hopf.Cop k X) = ((Module.finrank k X : k) • e : X) := by
  refine regularElement_eq_of_isRightIntegral (isInvolutory_cop hS)
    (e := ((Module.finrank k X : k) • e : X)) (fun x => ?_) ?_
  · exact (smul_mul_assoc (Module.finrank k X : k) e x).trans
      ((congrArg ((Module.finrank k X : k) • ·) (he x)).trans (smul_comm _ _ _))
  · change counit (R := k) (A := X) _ = _
    rw [map_smul, hc, smul_eq_mul, mul_one]
    rfl

end HandleCalculus

end
