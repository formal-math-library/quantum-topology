/-
Absorption of further legs at an integral.
-/
import Canon.Lemmas.HandleCalculus.CCC.AlgebraLegExpansion

/-!
# Absorption at an integral

The legs of a left integral on a Hopf algebra that are paired with further forms give these
forms at the unit: `(P * μ) U = P 1 μ U`.  In a basis this removes the pairs of indices between a
bundle of elements and any number of further ones.

## Main results

* `HandleCalculus.sum_bundle_absorb`: the removal in coordinates.
-/

open Coalgebra WithConv HopfAlgebra TensorProduct

noncomputable section

namespace HandleCalculus

variable {k C : Type*} [Field k] [Ring C] [HopfAlgebra k C] {ι : Type*} [Fintype ι]

/-- A product of a form and a left integral on the algebra is the integral times the value of the
form at the unit. -/
theorem convMul_integralOn_apply {μ : C →ₗ[k] k}
    (hμ : ∀ x, TensorProduct.rid k C (μ.lTensor C (comul x)) = μ x • 1)
    (P : WithConv (C →ₗ[k] k)) (x : C) : (P * toConv μ) x = P 1 * μ x := by
  rw [LinearMap.convMul_apply]
  have h : ∀ t : C ⊗[k] C, LinearMap.mul' k k (TensorProduct.map P.ofConv μ t) =
      P (TensorProduct.rid k C (μ.lTensor C t)) := fun t => by
    induction t with
    | zero => simp
    | tmul a c => simp [mul_comm]
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [h, hμ, map_smul, smul_eq_mul, mul_comm]

/-- Elements met by further forms and a left integral on the algebra: the further forms drop out
with their values at the unit. -/
theorem sum_bundle_absorb (b : Module.Basis ι k C) {μ : C →ₗ[k] k}
    (hμ : ∀ x, TensorProduct.rid k C (μ.lTensor C (comul x)) = μ x • 1) {r m : ℕ}
    (u : Fin r → C) (χ : Fin m → C →ₗ[k] k) :
    ∑ g : Fin r → ι, ∑ f : Fin r × Fin m → ι,
      μ (List.ofFn fun t => b (g t)).reverse.prod *
        ((∏ x, χ x (List.ofFn fun t => antipode k (b (f (t, x)))).prod) *
          ∏ t, ((List.ofFn fun x => toConv (b.coord (f (t, x)))).prod *
            toConv (b.coord (g t))) (u t)) =
      ∑ g : Fin r → ι, μ (List.ofFn fun t => b (g t)).reverse.prod *
        ((∏ x, χ x 1) * ∏ t, b.coord (g t) (u t)) := by
  classical
  let P : Fin m → WithConv (C →ₗ[k] k) := fun x => toConv (χ x ∘ₗ antipode k)
  let U := (List.ofFn fun t => u t.rev).prod
  have h1 : ∑ g : Fin r → ι, μ (List.ofFn fun t => b (g t)).reverse.prod *
      ∏ t, b.coord (g t) (u t) = μ U := by
    have h := convProd_prod_eq_sum b (fun _ : Fin 1 => toConv μ) fun t => u t.rev
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Fin.prod_univ_one] at h
    rw [show μ U = (toConv μ) U from rfl, h]
    refine Fintype.sum_equiv ((Fin.revPerm.trans (Equiv.prodUnique (Fin r) (Fin 1)).symm).arrowCongr
      (Equiv.refl ι)) _ _ fun g => ?_
    rw [← ofFn_comp_rev, ← Equiv.prod_comp Fin.revPerm]
    rfl
  have hone : (List.ofFn P).prod (1 : C) = ∏ x, χ x 1 := by
    have h := convProd_prod_eq_sum b P (fun t : Fin 0 => t.elim0)
    simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one] at h
    rw [h, Fintype.sum_subsingleton _ (fun q : Fin 0 × Fin m => q.1.elim0)]
    exact Finset.prod_congr rfl fun x _ => congrArg (χ x) HopfAlgebra.antipode_one
  have h2 := convProd_prod_eq_sum b (Fin.snoc (α := fun _ => WithConv (C →ₗ[k] k)) P (toConv μ))
    fun t => u t.rev
  simp only [List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.prod_concat,
    convMul_integralOn_apply hμ, Fin.prod_univ_castSucc] at h2
  rw [hone] at h2
  refine Eq.trans ?_ ((h2.symm).trans ?_)
  · rw [← Fintype.sum_prod_type']
    let E : (Fin r → ι) × (Fin r × Fin m → ι) ≃ (Fin r × Fin (m + 1) → ι) :=
      { toFun := fun w q => Fin.snoc (α := fun _ => ι) (fun x => w.2 (q.1.rev, x)) (w.1 q.1.rev) q.2
        invFun := fun f => (fun t => f (t.rev, Fin.last m), fun q => f (q.1.rev, q.2.castSucc))
        left_inv := fun w => by ext <;> simp
        right_inv := fun f => by
          funext q
          obtain ⟨t, j⟩ := q
          refine Fin.lastCases ?_ (fun j => ?_) j <;> simp }
    refine Fintype.sum_equiv E _ _ fun w => ?_
    have e₁ : ∀ t x, E w (t, Fin.castSucc x) = w.2 (t.rev, x) := fun t x => by simp [E]
    have e₂ : ∀ t, E w (t, Fin.last m) = w.1 t.rev := fun t => by simp [E]
    simp only [e₁, e₂]
    rw [← ofFn_comp_rev]
    refine (mul_left_comm _ _ _).trans ((mul_assoc _ _ _).symm.trans (congrArg₂ (· * ·)
      (congrArg (· * _) (Finset.prod_congr rfl fun x _ => ?_))
      (Equiv.prod_comp Fin.revPerm _).symm))
    change _ = χ x (antipode k (List.ofFn fun t => b (w.2 (t.rev, x))).prod)
    rw [antipode_prod, List.map_ofFn, ← ofFn_comp_rev]
    simp only [Function.comp_def, Fin.rev_rev]
  · rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => mul_left_comm _ _ _

end HandleCalculus

end
