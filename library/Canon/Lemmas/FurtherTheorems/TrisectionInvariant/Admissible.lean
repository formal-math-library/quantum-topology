/-
The dimensions of the three algebras of an admissible Hopf triplet.
-/
import Canon.Lemmas.HandleCalculus.CCC.AlgebraStabilisingContraction
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Doublet
import Canon.Lemmas.HandleCalculus.TripletBracket.Cotraces
import Canon.Lemmas.Kuperberg.AntipodeIntegrals

/-!
# Admissible triplets over any field

The bracket of the standard stabilising diagram is a product of three numbers, one for each
colour.  The number of a colour is the trace of its regular element on a tensor product of two
modules, and the square of the regular element is the dimension times the element.  So when the
bracket is not zero, the dimensions of the three algebras are not zero in the field, and the regular
elements of involutory algebras have the properties of a cotrace.

## Main results

* `FurtherTheorems.TrisectionInvariant.finrank_ne_zero_of_stabilising_bracket_ne_zero`
* `FurtherTheorems.TrisectionInvariant.isCotrace_regularElement`
-/

open Coalgebra HopfAlgebra TensorProduct WithConv HandleCalculus

noncomputable section

namespace FurtherTheorems.TrisectionInvariant

section Trace

variable {k X Y Z : Type*} [Field k] [Ring X] [HopfAlgebra k X] [Ring Y] [HopfAlgebra k Y]
  [FiniteDimensional k Y] [Ring Z] [HopfAlgebra k Z] [FiniteDimensional k Z]

omit [FiniteDimensional k Y] in
/-- Convolution products of forms act in the opposite order. -/
theorem evalLeft_convMul (φ ψ : WithConv (Y →ₗ[k] k)) :
    Hopf.evalLeft (φ * ψ).ofConv = Hopf.evalLeft ψ.ofConv ∘ₗ Hopf.evalLeft φ.ofConv := by
  rw [Hopf.evalLeft_comp_evalLeft]
  refine congrArg _ (LinearMap.ext fun x => ?_)
  rw [LinearMap.convMul_apply, LinearMap.comp_apply, Hopf.evalLeft_apply]
  induction comul (R := k) x with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Let `f` and `g` be morphisms of algebras from `X` to the duals of `Y` and `Z`.  At an element of
square zero the product of their characters vanishes. -/
theorem convMul_regularElement_eq_zero (f : X →ₗ[k] Y →ₗ[k] k) (g : X →ₗ[k] Z →ₗ[k] k)
    (hf : ∀ x y, toConv (f (x * y)) = toConv (f x) * toConv (f y))
    (hg : ∀ x y, toConv (g (x * y)) = toConv (g x) * toConv (g y)) {x : X} (hx : x * x = 0) :
    (toConv (f.flip (Hopf.regularElement k Y)) * toConv (g.flip (Hopf.regularElement k Z))) x =
      0 := by
  let L : X ⊗[k] X →ₗ[k] Y ⊗[k] Z →ₗ[k] Y ⊗[k] Z :=
    TensorProduct.homTensorHomMap (RingHom.id k) Y Z Y Z ∘ₗ
      TensorProduct.map (Hopf.evalLeft ∘ₗ f) (Hopf.evalLeft ∘ₗ g)
  have hL : ∀ s t : X ⊗[k] X, L (s * t) = L t ∘ₗ L s := by
    intro s t
    induction s with
    | zero => simp
    | add s s' hs hs' => rw [add_mul, map_add, map_add, hs, hs', LinearMap.comp_add]
    | tmul a b =>
      induction t with
      | zero => simp
      | add t t' ht ht' => rw [mul_add, map_add, map_add, ht, ht', LinearMap.add_comp]
      | tmul c d =>
        have e₁ : Hopf.evalLeft (f (a * c)) = Hopf.evalLeft (f c) ∘ₗ Hopf.evalLeft (f a) :=
          (congrArg (fun φ : WithConv (Y →ₗ[k] k) => Hopf.evalLeft φ.ofConv) (hf a c)).trans
            (evalLeft_convMul _ _)
        have e₂ : Hopf.evalLeft (g (b * d)) = Hopf.evalLeft (g d) ∘ₗ Hopf.evalLeft (g b) :=
          (congrArg (fun φ : WithConv (Z →ₗ[k] k) => Hopf.evalLeft φ.ofConv) (hg b d)).trans
            (evalLeft_convMul _ _)
        simp only [L, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.comp_apply,
          TensorProduct.map_tmul, TensorProduct.homTensorHomMap_apply, e₁, e₂,
          TensorProduct.map_comp]
  have htr : ∀ t : X ⊗[k] X, LinearMap.trace k _ (L t) =
      LinearMap.mul' k k (TensorProduct.map (f.flip (Hopf.regularElement k Y))
        (g.flip (Hopf.regularElement k Z)) t) := by
    intro t
    induction t with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul a b =>
      simp only [L, LinearMap.comp_apply, TensorProduct.map_tmul,
        TensorProduct.homTensorHomMap_apply, LinearMap.trace_tensorProduct',
        LinearMap.flip_apply, LinearMap.mul'_apply, Hopf.apply_regularElement]
  have hnil : IsNilpotent (L (comul x)) := ⟨2, by
    rw [pow_two, Module.End.mul_eq_comp, ← hL, ← Bialgebra.comul_mul, hx, map_zero, map_zero]⟩
  rw [LinearMap.convMul_apply]
  exact (htr _).symm.trans (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero

end Trace

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]

omit [FiniteDimensional k A] [FiniteDimensional k C] in
/-- The forms `R (S ·, a)` of a doublet multiply as the elements `a` do. -/
theorem toConv_flip_comp_antipode_mul {R : C →ₗ[k] A →ₗ[k] k} (h : Hopf.IsDoubletPairing R)
    (x y : A) :
    toConv ((R ∘ₗ antipode k).flip (x * y)) =
      toConv ((R ∘ₗ antipode k).flip x) * toConv ((R ∘ₗ antipode k).flip y) :=
  (congrArg (fun φ : WithConv (C →ₗ[k] k) => toConv (φ.ofConv ∘ₗ antipode k))
    (toConv_flip_mul h x y)).trans (Kuperberg.toConv_convMul_comp_antipode _ _)

/-- The number of the handle of a colour in the bracket of the stabilising datum vanishes when the
dimension of the algebra of this colour is zero in the field. -/
theorem convMul_regularElement_eq_zero_of_finrank_eq_zero {P : A →ₗ[k] B →ₗ[k] k}
    {R : C →ₗ[k] A →ₗ[k] k} (hP : Hopf.IsDoubletPairing P) (hR : Hopf.IsDoubletPairing R)
    (h : (Module.finrank k A : k) = 0) :
    (toConv (P.flip (Hopf.regularElement k B)) *
      toConv (R (antipode k (Hopf.regularElement k C)))) (Hopf.regularElement k A) = 0 :=
  convMul_regularElement_eq_zero P (R ∘ₗ antipode k).flip (toConv_apply_mul hP)
    (toConv_flip_comp_antipode_mul hR) (by rw [Hopf.regularElement_mul_self, h, zero_smul])

/-- Convolution products of forms can be exchanged at the regular element. -/
theorem convMul_regularElement_comm (φ ψ : WithConv (A →ₗ[k] k)) :
    (φ * ψ) (Hopf.regularElement k A) = (ψ * φ) (Hopf.regularElement k A) := by
  rw [Hopf.apply_regularElement, Hopf.apply_regularElement, evalLeft_convMul, evalLeft_convMul]
  exact LinearMap.trace_comp_comm' _ _

/-- When the bracket of the standard stabilising datum of a Hopf triplet is not zero, the dimensions
of the three algebras are not zero in the field. -/
theorem finrank_ne_zero_of_stabilising_bracket_ne_zero {P : A →ₗ[k] B →ₗ[k] k}
    {Q : B →ₗ[k] C →ₗ[k] k} {R : C →ₗ[k] A →ₗ[k] k} (h : Hopf.IsTriplet P Q R)
    (h0 : Trisection.Code.stabilising.bracket P Q R ≠ 0) :
    (Module.finrank k A : k) ≠ 0 ∧ (Module.finrank k B : k) ≠ 0 ∧ (Module.finrank k C : k) ≠ 0 := by
  rw [show Trisection.Code.stabilising.bracket P Q R = _ from
    stabilising_contraction_eq P Q R _ _ _] at h0
  refine ⟨fun hA => h0 ?_, fun hB => h0 ?_, fun hC => h0 ?_⟩
  · rw [convMul_regularElement_eq_zero_of_finrank_eq_zero h.isDoubletPairing_fst
      h.isDoubletPairing_trd hA, zero_mul, zero_mul]
  · rw [convMul_regularElement_comm (A := B),
      convMul_regularElement_eq_zero_of_finrank_eq_zero h.isDoubletPairing_snd
        h.isDoubletPairing_fst hB, mul_zero, zero_mul]
  · rw [convMul_regularElement_comm (A := C),
      convMul_regularElement_eq_zero_of_finrank_eq_zero h.isDoubletPairing_trd
        h.isDoubletPairing_snd hC, mul_zero]

/-- The counit of the regular element is the dimension. -/
theorem counit_regularElement :
    counit (R := k) (Hopf.regularElement k A) = (Module.finrank k A : k) := by
  rw [Hopf.apply_regularElement, Hopf.evalLeft_counit, LinearMap.trace_id]

/-- The regular element of an involutory Hopf algebra whose dimension is not zero in the field has
the properties of a cotrace. -/
theorem isCotrace_regularElement (hS : Hopf.IsInvolutory k A)
    (h0 : (Module.finrank k A : k) ≠ 0) : IsCotrace k (Hopf.regularElement k A) := by
  have hreg : Hopf.regularElement k A = Hopf.traceElement k A :=
    Hopf.eq_of_forall_dual_apply_eq fun φ => by
      rw [Hopf.apply_regularElement, Hopf.apply_traceElement,
        Hopf.antipode_comp_antipode_of_involutive hS, LinearMap.comp_id]
  have hl : Hopf.IsLeftIntegral k (Hopf.regularElement k A) := fun x => by
    rw [hreg]; exact Hopf.mul_traceElement_of_field x
  have hr : Hopf.IsRightIntegral k (Hopf.regularElement k A) := fun x => by
    rw [hreg]; exact Hopf.traceElement_mul_of_involutive hS h0 x
  refine ⟨hl, hr, convMul_regularElement_comm, ?_⟩
  have h : antipode k (Hopf.regularElement k A) * Hopf.regularElement k A =
      (Module.finrank k A : k) • antipode k (Hopf.regularElement k A) := by
    conv_lhs => rw [← hS (Hopf.regularElement k A), hS (antipode k _), ← antipode_mul_antidistrib]
    rw [hl, map_smul, HopfAlgebra.counit_antipode, counit_regularElement]
  rw [hl, HopfAlgebra.counit_antipode, counit_regularElement] at h
  exact ((isUnit_iff_ne_zero.2 h0).smul_left_cancel.1 h).symm

end FurtherTheorems.TrisectionInvariant

end
