/-
The weights of a dual and of a dotted handle for the triplet of a morphism out of a Drinfeld
double.
-/
import Canon.Lemmas.HandleCalculus.CCC.AlgebraLegExpansion
import Canon.Lemmas.HandleCalculus.CCC.AlgebraStabilisingContraction
import Canon.Lemmas.HandleCalculus.TripletBracket.Cotraces
import Canon.Lemmas.Hopf.DoubleIntegral
import Canon.Lemmas.Hopf.DoubleInvolutory
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Kuperberg.BasisContraction

/-!
# Weights of handles

On a dual handle the cotraces of `H*cop,op` and `Hcop` contract, with their first crossing, to
`dim H` times the legs of the canonical tensor of `H` for every pair of an `α`- and a
`β`-crossing.  On a dotted handle the two cotraces give the trace form of the double at the
product of the legs passing there.

## Main results

* `HandleCalculus.mulTrace_double_inl_mul_inr`: the trace form of the double.
* `HandleCalculus.dualHandle_weight`, `HandleCalculus.dottedHandle_weight`: the two weights.
-/

open Coalgebra HopfAlgebra WithConv TensorProduct

noncomputable section

namespace HandleCalculus

universe u

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- Evaluations multiply in `H*cop,op` to the evaluation at the reversed product. -/
theorem prod_eval_opCop_apply {n : ℕ} (h : Fin n → H) (p : Hopf.Dual k H) :
    (List.ofFn fun t => (toConv (Hopf.Dual.eval k H (h t)) :
        WithConv (Hopf.OpCop k (Hopf.Dual k H) →ₗ[k] k))).prod p =
      p (List.ofFn h).reverse.prod := by
  induction n generalizing p with
  | zero =>
    simp only [List.ofFn_zero, List.reverse_nil, List.prod_nil]
    simp [LinearMap.convOne_def]
    rfl
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, List.reverse_cons, List.prod_append,
      List.prod_nil, mul_one]
    have h1 : (List.ofFn fun t : Fin n => (toConv (Hopf.Dual.eval k H (h t.succ)) :
        WithConv (Hopf.OpCop k (Hopf.Dual k H) →ₗ[k] k))).prod.ofConv =
        Hopf.Dual.eval k H (List.ofFn fun t => h t.succ).reverse.prod :=
      LinearMap.ext fun q => ih (fun t => h t.succ) q
    refine Eq.trans ?_ (Hopf.Dual.dualDistrib_comul_tmul k H p _ (h 0))
    rw [← Hopf.Dual.mul'_map_eval, ← h1]
    exact Hopf.mul'_map_comm _ _ (Hopf.Dual.comul k H p)

/-- In `H*cop,op` a form times the evaluation at `U` is the form at the translate by `U`. -/
theorem opCop_convMul_eval_apply (c : Hopf.OpCop k (Hopf.Dual k H) →ₗ[k] k)
    (P : WithConv (Hopf.OpCop k (Hopf.Dual k H) →ₗ[k] k)) (U : H)
    (hP : P = toConv (Hopf.Dual.eval k H U)) (p : Hopf.Dual k H) :
    (toConv c * P) p = c (toConv (p.ofConv ∘ₗ LinearMap.mulLeft k U) : Hopf.Dual k H) := by
  obtain ⟨v, hv⟩ := Hopf.Dual.exists_eq_eval k H c
  subst hv hP
  refine Eq.trans ?_ (Hopf.Dual.dualDistrib_comul_tmul k H p U v)
  rw [← Hopf.Dual.mul'_map_eval]
  exact Hopf.mul'_map_comm _ _ (Hopf.Dual.comul k H p)

omit [FiniteDimensional k H] in
/-- A product of forms on `Hcop` at an image of the antipode is the product on `H` of the forms
behind the antipode. -/
theorem prod_cop_apply_antipode {n : ℕ} (p : Fin n → WithConv (Hopf.Cop k H →ₗ[k] k)) (x : H) :
    (List.ofFn p).prod (antipode k x : H) =
      (List.ofFn fun j => (toConv ((p j).ofConv ∘ₗ antipode k) :
        WithConv (H →ₗ[k] k))).prod x := by
  induction n generalizing x with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil]
    exact congrArg (algebraMap k k) (HopfAlgebra.counit_antipode x)
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    change LinearMap.mul' k k (TensorProduct.map ((p 0).ofConv : H →ₗ[k] k)
      ((List.ofFn fun i => p i.succ).prod.ofConv : H →ₗ[k] k)
      (TensorProduct.comm k H H (comul (R := k) (antipode k x)))) = LinearMap.mul' k k
      (TensorProduct.map ((p 0).ofConv ∘ₗ antipode k : H →ₗ[k] k)
        ((List.ofFn fun i : Fin n => (toConv ((p i.succ).ofConv ∘ₗ antipode k) :
          WithConv (H →ₗ[k] k))).prod.ofConv) (comul (R := k) x))
    have key : ∀ (P Q : H →ₗ[k] k) (t : H ⊗[k] H),
        LinearMap.mul' k k (TensorProduct.map P Q (TensorProduct.comm k H H
          (TensorProduct.map (antipode k) (antipode k) (TensorProduct.comm k H H t)))) =
          LinearMap.mul' k k (TensorProduct.map (P ∘ₗ antipode k) (Q ∘ₗ antipode k) t) :=
      fun P Q t => by
        induction t with
        | zero => simp
        | tmul a c => simp
        | add s t hs ht => simp only [map_add, hs, ht]
    rw [Hopf.comul_antipode]
    refine (key _ _ _).trans ?_
    congr 3
    exact LinearMap.ext fun c => ih (fun i => p i.succ) c

omit [FiniteDimensional k H] in
/-- A product of two forms on `Hcop` is the second form at the contraction by the first. -/
theorem cop_convMul_apply (p Q : WithConv (Hopf.Cop k H →ₗ[k] k)) (x : H) :
    (p * Q) x = Q (TensorProduct.rid k H
      ((p.ofConv : H →ₗ[k] k).lTensor H (comul (R := k) (A := H) x)) : H) := by
  refine (Hopf.mul'_map_comm p.ofConv Q.ofConv (comul (R := k) (A := H) x)).trans ?_
  have key : ∀ (P Q : H →ₗ[k] k) (t : H ⊗[k] H), LinearMap.mul' k k (TensorProduct.map Q P t) =
      Q (TensorProduct.rid k H (P.lTensor H t)) := fun P Q t => by
    induction t with
    | zero => simp
    | tmul a c => simp [mul_comm]
    | add s t hs ht => simp only [map_add, hs, ht]
  exact key _ _ _

variable [CharZero k] [IsAlgClosed k] [IsSemisimpleRing H]

/-- The trace form is the only right integral on a semisimple Hopf algebra with value the
dimension at the unit. -/
theorem eq_mulTrace_of_isRightIntegralOn {ψ : H →ₗ[k] k} (hψ : Hopf.IsRightIntegralOn k ψ)
    (h1 : ψ 1 = (Module.finrank k H : k)) : LinearMap.trace k H ∘ₗ LinearMap.mul k H = ψ := by
  have hS := Hopf.isInvolutory_of_isSemisimpleRing k H
  have key : Hopf.regularElement k (Hopf.Dual k H) = toConv ψ := by
    refine regularElement_eq_of_isRightIntegral (Hopf.Dual.isInvolutory hS)
      ((Hopf.Dual.isRightIntegral_toConv_iff ψ).2 hψ) ?_
    rw [finrank_dual]
    exact (Hopf.Dual.counit_apply k _ _).trans h1
  exact congrArg WithConv.ofConv ((regularElement_dual (X := H)).symm.trans key)

/-- The trace form of the double takes the product of a form `f` and an element `h` to
`dim H • f e` times the trace form at `h`. -/
theorem mulTrace_double_inl_mul_inr {e : H} (hl : Hopf.IsLeftIntegral k e)
    (hε : counit (R := k) e = 1) (f : Hopf.Dual k H) (h : H) :
    (LinearMap.trace k (Hopf.DrinfeldDouble k H) ∘ₗ LinearMap.mul k (Hopf.DrinfeldDouble k H))
        (Hopf.DrinfeldDouble.inl k H f * Hopf.DrinfeldDouble.inr k H h) =
      (Module.finrank k H : k) * f e * (LinearMap.trace k H ∘ₗ LinearMap.mul k H) h := by
  have hS := Hopf.isInvolutory_of_isSemisimpleRing k H
  have := Hopf.DrinfeldDouble.isSemisimpleRing_of_isInvolutory k H hS (finrank_ne_zero k H)
  set D : k := (Module.finrank k H : k)
  set ψ := Hopf.DrinfeldDouble.pairingForm k H (LinearMap.trace k H ∘ₗ LinearMap.mul k H) e
  have hψ : Hopf.IsRightIntegralOn k ψ :=
    Hopf.DrinfeldDouble.isRightIntegralOn_pairingForm (isIntegralOn_mulTrace k H).2 hl
  have h1 : ψ 1 = D := by
    have h1' := Hopf.DrinfeldDouble.pairingForm_inl_mul_inr
      (LinearMap.trace k H ∘ₗ LinearMap.mul k H) e (1 : Hopf.Dual k H) (1 : H)
    rw [Hopf.DrinfeldDouble.inl_one, Hopf.DrinfeldDouble.inr_one, one_mul] at h1'
    refine h1'.trans ?_
    rw [Hopf.Dual.one_apply, hε, mulTrace_one, one_mul]
  have h2 : (D • ψ) 1 = (Module.finrank k (Hopf.DrinfeldDouble k H) : k) := by
    rw [LinearMap.smul_apply, h1, Hopf.DrinfeldDouble.finrank_eq_sq, Nat.cast_pow, sq, smul_eq_mul]
  have h4 : (D • ψ) (Hopf.DrinfeldDouble.inl k H f * Hopf.DrinfeldDouble.inr k H h) =
      D * f e * (LinearMap.trace k H ∘ₗ LinearMap.mul k H) h := by
    rw [LinearMap.smul_apply, Hopf.DrinfeldDouble.pairingForm_inl_mul_inr, smul_eq_mul]
    ring
  have h3 : LinearMap.trace k (Hopf.DrinfeldDouble k H) ∘ₗ
      LinearMap.mul k (Hopf.DrinfeldDouble k H) = D • ψ :=
    eq_mulTrace_of_isRightIntegralOn (H := Hopf.DrinfeldDouble k H) (hψ.smul D) h2
  rw [h3]
  exact h4

variable {e : H} {ι : Type*} [Fintype ι] (b : Module.Basis ι k H)

/-- The weight of a dual handle. -/
theorem dualHandle_weight (hl : Hopf.IsLeftIntegral k e) (hr : Hopf.IsRightIntegral k e)
    (hε : counit (R := k) e = 1) {n m : ℕ}
    (X : Fin n → WithConv (Hopf.OpCop k (Hopf.Dual k H) →ₗ[k] k))
    (Y : Fin m → WithConv (Hopf.Cop k H →ₗ[k] k)) :
    ∑ a, (toConv ((Module.finBasis k (Hopf.OpCop k (Hopf.Dual k H))).coord a) *
          (List.ofFn X).prod)
        (Hopf.OpCop.of k (Hopf.Dual k H) (toConv (LinearMap.trace k H ∘ₗ LinearMap.mul k H))) *
      (toConv (Hopf.evalPairing (Module.finBasis k (Hopf.OpCop k (Hopf.Dual k H)) a)) *
          (List.ofFn Y).prod) ((Module.finrank k H : k) • e : H) =
      (Module.finrank k H : k) * ∑ f : Fin n × Fin m → ι,
        (∏ j, Y j ((List.ofFn fun t => antipode k (b (f (t, j)))).prod : H)) *
          ∏ t, X t ((List.ofFn fun j =>
            (Hopf.Dual.linearEquiv k H).symm (b.coord (f (t, j)))).prod : Hopf.Dual k H) := by
  classical
  set D : k := (Module.finrank k H : k)
  set μ := LinearMap.trace k H ∘ₗ LinearMap.mul k H with hμ
  choose u hu using fun t => Hopf.Dual.exists_eq_eval k H (X t).ofConv
  have hX : (List.ofFn X).prod.ofConv = Hopf.Dual.eval k H (List.ofFn u).reverse.prod := by
    refine LinearMap.ext fun p => Eq.trans ?_ (prod_eval_opCop_apply u p)
    rw [show X = fun t => toConv (Hopf.Dual.eval k H (u t)) from
      funext fun t => congrArg toConv (hu t)]
    rfl
  set U := (List.ofFn u).reverse.prod with hU
  let q₀ : Hopf.OpCop k (Hopf.Dual k H) :=
    Hopf.OpCop.of k (Hopf.Dual k H) (toConv (μ ∘ₗ LinearMap.mulLeft k U))
  have hA : ∀ c : Hopf.OpCop k (Hopf.Dual k H) →ₗ[k] k,
      (toConv c * (List.ofFn X).prod) (Hopf.OpCop.of k (Hopf.Dual k H) (toConv μ)) = c q₀ :=
    fun c => opCop_convMul_eval_apply c _ U (WithConv.ext hX) (toConv μ)
  simp only [hA]
  refine (Finset.sum_congr rfl fun a _ => mul_comm _ _).trans
    ((sum_apply_convMul_mul_coord (Module.finBasis k (Hopf.OpCop k (Hopf.Dual k H)))
      (List.ofFn Y).prod Hopf.evalPairing _ q₀).trans ?_)
  rw [cop_convMul_apply, map_smul]
  have hS : TensorProduct.rid k H
      ((μ ∘ₗ LinearMap.mulLeft k U).lTensor H (comul (R := k) e)) = antipode k U :=
    lid_integralOn_mul_left (isIntegralOn_mulTrace k H).1 hl (mulTrace_integral hr hε) U
  change (List.ofFn Y).prod (TensorProduct.rid k H
    ((μ ∘ₗ LinearMap.mulLeft k U).lTensor H (D • comul (R := k) e)) : H) = _
  rw [map_smul, map_smul, hS]
  refine ((List.ofFn Y).prod.ofConv.map_smul D _).trans ?_
  rw [smul_eq_mul]
  refine congrArg (D * ·) ?_
  rw [prod_cop_apply_antipode, hU, ← ofFn_comp_rev, convProd_prod_eq_sum b]
  let E : (Fin n × Fin m → ι) ≃ (Fin n × Fin m → ι) :=
    (Equiv.prodCongr Fin.revPerm (Equiv.refl _)).arrowCongr (Equiv.refl _)
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl fun f _ => congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_) ?_
  · change Y j (antipode k (List.ofFn fun t => b (f (t.rev, j))).prod : H) = _
    rw [antipode_prod, List.map_ofFn, ← ofFn_comp_rev]
    simp only [Function.comp_def, Fin.rev_rev]
  · refine (Equiv.prod_comp Fin.revPerm _).symm.trans (Finset.prod_congr rfl fun t _ => ?_)
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    refine Eq.trans ?_ (LinearMap.congr_fun (hu t) _).symm
    simp only [E, Equiv.arrowCongr_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
      Function.comp_apply, Equiv.coe_refl, id_eq, Equiv.prodCongr_apply, Prod.map,
      Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_rev]
    rfl

/-- The weight of a dotted handle. -/
theorem dottedHandle_weight (hl : Hopf.IsLeftIntegral k e) (hr : Hopf.IsRightIntegral k e)
    (hε : counit (R := k) e = 1) {r : ℕ}
    (X : Fin r → WithConv (Hopf.OpCop k (Hopf.Dual k H) →ₗ[k] k))
    (Y : Fin r → WithConv (Hopf.Cop k H →ₗ[k] k)) :
    (List.ofFn X).prod
        (Hopf.OpCop.of k (Hopf.Dual k H) (toConv (LinearMap.trace k H ∘ₗ LinearMap.mul k H))) *
      (List.ofFn Y).prod ((Module.finrank k H : k) • e : H) =
      ∑ g : Fin r → ι, ∑ h : Fin r → ι,
        ((∏ t, Y t (antipode k (b (h t)) : H)) *
          ∏ t, X t ((Hopf.Dual.linearEquiv k H).symm (b.coord (g t)) : Hopf.Dual k H)) *
        (LinearMap.trace k (Hopf.DrinfeldDouble k H) ∘ₗ
            LinearMap.mul k (Hopf.DrinfeldDouble k H))
          (Hopf.DrinfeldDouble.inl k H ((List.ofFn fun t =>
              (Hopf.Dual.linearEquiv k H).symm (b.coord (h t))).prod : Hopf.Dual k H) *
            Hopf.DrinfeldDouble.inr k H (List.ofFn fun t => b (g t)).reverse.prod) := by
  classical
  set D : k := (Module.finrank k H : k)
  set μ := LinearMap.trace k H ∘ₗ LinearMap.mul k H with hμ
  choose u hu using fun t => Hopf.Dual.exists_eq_eval k H (X t).ofConv
  have hX : (List.ofFn X).prod (Hopf.OpCop.of k (Hopf.Dual k H) (toConv μ)) =
      μ (List.ofFn u).reverse.prod := by
    refine Eq.trans ?_ (prod_eval_opCop_apply u (toConv μ))
    rw [show X = fun t => toConv (Hopf.Dual.eval k H (u t)) from
      funext fun t => congrArg toConv (hu t)]
    rfl
  have hU : μ (List.ofFn u).reverse.prod = ∑ g : Fin r → ι,
      (∏ t, b.coord (g t) (u t)) * μ (List.ofFn fun t => b (g t)).reverse.prod := by
    let M : MultilinearMap k (fun _ : Fin r => H) k :=
      μ.compMultilinearMap ((MultilinearMap.mkPiAlgebraFin k r H).domDomCongr Fin.revPerm)
    have hM : ∀ v : Fin r → H, M v = μ (List.ofFn v).reverse.prod := fun v => by
      rw [← ofFn_comp_rev]
      rfl
    rw [← hM]
    refine (Kuperberg.multilinear_eq_sum_coord b M u).trans ?_
    simp only [hM]
  have hS : antipode k (D • e : H) = D • e := by
    have h := (isCotrace_regularElement
      (isInvolutory_cop (Hopf.isInvolutory_of_isSemisimpleRing k H))).antipode_eq
    rw [regularElement_cop (Hopf.isInvolutory_of_isSemisimpleRing k H) hr hε,
      cop_antipode_eq (Hopf.isInvolutory_of_isSemisimpleRing k H)] at h
    exact h
  have hY : (List.ofFn Y).prod (D • e : H) = D * ∑ h : Fin r → ι,
      (∏ t, Y t (antipode k (b (h t)) : H)) *
        ((List.ofFn fun t => (Hopf.Dual.linearEquiv k H).symm (b.coord (h t))).prod :
          Hopf.Dual k H) e := by
    conv_lhs => rw [← hS]
    rw [prod_cop_apply_antipode, LinearMap.map_smul, smul_eq_mul]
    refine congrArg (D * ·) ?_
    conv_lhs => rw [show e = (List.ofFn fun _ : Fin 1 => e).prod by simp]
    rw [convProd_prod_eq_sum b]
    let E : (Fin r → ι) ≃ (Fin 1 × Fin r → ι) :=
      (Equiv.uniqueProd (Fin r) (Fin 1)).symm.arrowCongr (Equiv.refl ι)
    rw [← E.sum_comp]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp [E, Equiv.uniqueProd]
    rfl
  rw [hX, hU, hY, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mulTrace_double_inl_mul_inr hl hε]
  have hg : ∀ t, X t ((Hopf.Dual.linearEquiv k H).symm (b.coord (g t)) : Hopf.Dual k H) =
      b.coord (g t) (u t) := fun t => LinearMap.congr_fun (hu t) _
  rw [Finset.prod_congr rfl fun t _ => hg t]
  ring

end HandleCalculus

end
