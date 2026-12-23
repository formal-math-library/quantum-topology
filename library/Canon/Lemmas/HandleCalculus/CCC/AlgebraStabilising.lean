/-
The bracket of the standard stabilising datum for the triplet of a morphism out of a Drinfeld
double.
-/
import Canon.Lemmas.HandleCalculus.CCC.AlgebraStabilisingContraction
import Canon.Lemmas.HandleCalculus.TripletBracket.Cotraces
import Canon.Lemmas.HandleCalculus.Triplets.DoubleMorphisms

/-!
# The stabilising bracket

For semisimple Hopf algebras `H`, `K` and `φ : D(H) → K` the bracket of the standard stabilising
datum for the triplet of `φ` is `(dim H)⁴ (dim K)² m`, with `m` the trace of left multiplication by
the image of the normalised integral of the double.

## Main results

* `HandleCalculus.stabilising_bracket_doubleTriplet`: the value.
-/

open Coalgebra HopfAlgebra WithConv TensorProduct

noncomputable section

namespace HandleCalculus

universe u

variable {k H K : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] [IsSemisimpleRing H] [Ring K] [HopfAlgebra k K] [FiniteDimensional k K]
  [IsSemisimpleRing K]

/-- The bracket of the standard stabilising datum for the triplet of `φ : D(H) → K`. -/
theorem stabilising_bracket_doubleTriplet (φ : Hopf.DrinfeldDouble k H →ₐc[k] K) {e : H}
    (hl : Hopf.IsLeftIntegral k e) (hr : Hopf.IsRightIntegral k e)
    (hε : counit (R := k) e = 1) :
    Trisection.Code.stabilising.bracket (Hopf.doubleTriplet φ).pairAB
        (Hopf.doubleTriplet φ).pairBC (Hopf.doubleTriplet φ).pairCA =
      (Module.finrank k H : k) ^ 4 * (Module.finrank k K : k) ^ 2 *
        LinearMap.trace k K (LinearMap.mulLeft k ((Module.finrank k H : k)⁻¹ •
          φ (Hopf.DrinfeldDouble.dualInclusion k H (LinearMap.trace k H ∘ₗ LinearMap.mul k H) *
            Hopf.DrinfeldDouble.inrBialgHom k H e))) := by
  have hSH := Hopf.isInvolutory_of_isSemisimpleRing k H
  have hSK := Hopf.isInvolutory_of_isSemisimpleRing k K
  set D : k := (Module.finrank k H : k) with hD
  set d : k := (Module.finrank k K : k)
  set μH := LinearMap.trace k H ∘ₗ LinearMap.mul k H with hμH
  set μK := LinearMap.trace k K ∘ₗ LinearMap.mul k K with hμK
  let ΛA : Hopf.OpCop k (Hopf.Dual k H) := Hopf.OpCop.of k (Hopf.Dual k H) (toConv μH)
  let ΛB : Hopf.Cop k H := (D • e : H)
  let ΛC : Hopf.Dual k K := toConv μK
  let f₁ : Hopf.Dual k H →ₗ[k] K :=
    (φ : Hopf.DrinfeldDouble k H →ₗ[k] K) ∘ₗ Hopf.DrinfeldDouble.inl k H
  let f₂ : H →ₗ[k] K := (φ : Hopf.DrinfeldDouble k H →ₗ[k] K) ∘ₗ Hopf.DrinfeldDouble.inr k H
  have hA : antipode k ΛA = ΛA := by
    have h := (isCotrace_regularElement (X := Hopf.OpCop k (Hopf.Dual k H))
      fun x => Hopf.Dual.isInvolutory hSH x).antipode_eq
    rwa [regularElement_opCop_dual] at h
  have hB : antipode k ΛB = ΛB := by
    have h := (isCotrace_regularElement (isInvolutory_cop hSH)).antipode_eq
    rwa [regularElement_cop hSH hr hε] at h
  have hC : antipode k ΛC = ΛC := by
    have h := (isCotrace_regularElement (Hopf.Dual.isInvolutory hSK)).antipode_eq
    rwa [regularElement_dual] at h
  change Trisection.Code.stabilising.stateSum (Hopf.evalPairing (k := k) (H := H))
    (Hopf.rightPairing f₂) (Hopf.leftPairing f₁) (Hopf.regularElement k _)
    (Hopf.regularElement k _) (Hopf.regularElement k _) = _
  rw [regularElement_opCop_dual, regularElement_dual, regularElement_cop hSH hr hε]
  refine (stabilising_contraction_eq _ _ _ ΛA ΛB ΛC).trans ?_
  change (toConv ((Hopf.evalPairing (k := k) (H := H)).flip ΛB) *
        toConv (Hopf.leftPairing f₁ (antipode k ΛC))) ΛA *
      (toConv (Hopf.evalPairing (k := k) (H := H) (antipode k ΛA)) *
        toConv ((Hopf.rightPairing f₂).flip ΛC)) ΛB *
      (toConv (Hopf.rightPairing f₂ (antipode k ΛB)) *
        toConv ((Hopf.leftPairing f₁).flip ΛA)) ΛC = _
  rw [hA, hB, hC]
  have h0 : (toConv ((Hopf.evalPairing (k := k) (H := H)).flip ΛB) *
      toConv (Hopf.leftPairing f₁ ΛC)) ΛA = D * d := by
    obtain ⟨x, hx⟩ := Hopf.Dual.exists_eq_eval k H (Hopf.leftPairing f₁ ΛC)
    have hx1 : counit (R := k) x = d := by
      have h := LinearMap.congr_fun hx (1 : Hopf.Dual k H)
      change μK (φ (Hopf.DrinfeldDouble.inl k H 1)) = (1 : Hopf.Dual k H) x at h
      rw [Hopf.DrinfeldDouble.inl_one, map_one, Hopf.Dual.one_apply, mulTrace_one] at h
      exact h.symm
    have h1 : μH (x * (D • e)) = D * d := by
      rw [(hl.smul D) x, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx1,
        mulTrace_integral hr hε]
      ring
    refine Eq.trans ?_ h1
    rw [hx]
    change LinearMap.mul' k k (TensorProduct.map (Hopf.Dual.eval k H (D • e))
      (Hopf.Dual.eval k H x) (TensorProduct.comm k _ _ (Coalgebra.comul (R := k) (toConv μH)))) = _
    rw [Hopf.mul'_map_comm, Hopf.Dual.mul'_map_eval]
    exact Hopf.Dual.dualDistrib_comul_tmul k H (toConv μH) x (D • e)
  have h1 : (toConv (Hopf.evalPairing (k := k) (H := H) ΛA) *
      toConv ((Hopf.rightPairing f₂).flip ΛC)) ΛB = D * d := by
    change LinearMap.mul' k k (TensorProduct.map μH (μK ∘ₗ f₂)
      (TensorProduct.comm k H H (comul (R := k) (D • e)))) = _
    rw [Hopf.mul'_map_comm]
    have key : ∀ t : H ⊗[k] H, LinearMap.mul' k k (TensorProduct.map (μK ∘ₗ f₂) μH t) =
        μK (f₂ (TensorProduct.rid k H (μH.lTensor H t))) := fun t => by
      induction t with
      | zero => simp
      | tmul a b => simp [mul_comm]
      | add s t hs ht => simp only [map_add, hs, ht]
    rw [key, (isIntegralOn_mulTrace k H).1, map_smul, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, mulTrace_integral hr hε, mul_one]
    change D * μK (φ (Hopf.DrinfeldDouble.inr k H 1)) = _
    rw [Hopf.DrinfeldDouble.inr_one, map_one, mulTrace_one]
  have h2 : (toConv (Hopf.rightPairing f₂ ΛB) * toConv ((Hopf.leftPairing f₁).flip ΛA)) ΛC =
      D * μK (f₁ (toConv μH) * f₂ e) := by
    change LinearMap.mul' k k (TensorProduct.map (Hopf.Dual.eval k K (f₂ (D • e)))
      (Hopf.Dual.eval k K (f₁ (toConv μH))) (Coalgebra.comul (R := k) (toConv μK))) = _
    rw [Hopf.Dual.mul'_map_eval]
    refine (Hopf.Dual.dualDistrib_comul_tmul k K (toConv μK) _ _).trans ?_
    change μK (f₂ (D • e) * f₁ (toConv μH)) = _
    rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul, hμK, mulTrace_mul_comm]
  rw [h0, h1, h2]
  have hm : f₁ (toConv μH) * f₂ e = φ (Hopf.DrinfeldDouble.dualInclusion k H μH *
      Hopf.DrinfeldDouble.inrBialgHom k H e) := (map_mul φ _ _).symm
  rw [hm]
  change _ = D ^ 4 * d ^ 2 * μK (D⁻¹ • _)
  rw [map_smul, smul_eq_mul]
  have hD0 : D ≠ 0 := finrank_ne_zero k H
  field_simp

end HandleCalculus
