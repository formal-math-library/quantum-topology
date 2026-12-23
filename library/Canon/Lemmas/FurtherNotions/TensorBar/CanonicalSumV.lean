/-
Values of the operators `∑ b⁻ (b*)⁺` for Lusztig's form in his variable.
-/
import Canon.Lemmas.QuantumGroup.CanonicalSumV
import Canon.Lemmas.QuantumGroup.CanonicalUnit
import Canon.Lemmas.QuantumGroup.IdempotentedBar
import Canon.Lemmas.QuantumGroup.TensorPure

/-!
# Values of the operators `canonicalSumV`

Let `canonicalSumV C lam m a = ∑_ν a_ν ∑ b⁻ (b*)⁺` be the operator between the first factors and
the factor `m` of a tensor product `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` of integrable highest weight modules.  For
the first factor it is the scalar `a_0`, and so it is on the pure tensors with the highest weight
vector `v` at `m`.  A pure tensor with `F_i v` at `m` goes to its multiple by `a_0` plus a multiple
of `F_i` on the first factors.

## Main results

* `FurtherNotions.TensorBar.canonicalSumV_of_val_eq_zero`, `canonicalSumV_tprod_of_vector`: the
  cases with the value `a_0`.
* `FurtherNotions.TensorBar.canonicalSumV_tprod_update_opF`: the pure tensors with `F_i v` at `m`;
  `piTensorBar_lowerGen_one_tprod`, `piTensorBar_lowerGen_two_tprod` give `F_i` on the first factor
  and on the first two; `prod_canonicalSumV_tprod_update_opF` gives the product of the operators
  of two factors.
* `FurtherNotions.TensorBar.isUnit_canonicalSumV`: the operators with `a_0 = 1` are invertible.
-/

open scoped TensorProduct

namespace FurtherNotions.TensorBar

open QuantumGroup QuantumGroup.IntegrableModule QuantumGroup.IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- For the first factor, which has no factors on its left, the operator `∑_ν a_ν ∑ b⁻ (b*)⁺` is the
scalar `a_0`. -/
theorem canonicalSumV_of_val_eq_zero (m : Fin l) (a : (I →₀ ℕ) → RatFunc ℚ) (hm : (m : ℕ) = 0) :
    canonicalSumV C lam m a = a 0 • 1 := by
  refine LinearMap.ext fun x => ?_
  rw [canonicalSumV_apply, canonicalSum_of_val_eq_zero C lam m _ hm, LinearMap.smul_apply, Module.End.one_apply,
    map_smulₛₗ, piTensorBar_piTensorBar, ratFuncBar_ratFuncBar, LinearMap.smul_apply,
    Module.End.one_apply]

/-- On a pure tensor with the highest weight vector at the factor `m`, the operator
`∑_ν a_ν ∑ b⁻ (b*)⁺` is the scalar `a_0`. -/
theorem canonicalSumV_tprod_of_vector (m : Fin l) (a : (I →₀ ℕ) → RatFunc ℚ)
    (x : ∀ m : Fin l, IntegrableModule.RootForm C (lam m)) (hx : x m = vector C (lam m)) :
    canonicalSumV C lam m a (PiTensorProduct.tprod (RatFunc ℚ) x) =
      a 0 • PiTensorProduct.tprod (RatFunc ℚ) x := by
  rw [canonicalSumV_apply, piTensorBar_tprod, canonicalSum_tprod_of_mem_zero C lam m _ _
      (by rw [hx, bar_vector]; exact vector_mem_weightSpace C (lam m)),
    map_smulₛₗ, ← piTensorBar_tprod, piTensorBar_piTensorBar, ratFuncBar_ratFuncBar]

/-- On a pure tensor with `F_i v` at the factor `m`, for the highest weight vector `v`, the operator
`∑_ν a_ν ∑ b⁻ (b*)⁺` has only the terms of weight `0` and `α_i`. -/
theorem canonicalSumV_tprod_update_opF (m : Fin l) (a : (I →₀ ℕ) → RatFunc ℚ) (i : I)
    (x : ∀ m : Fin l, IntegrableModule.RootForm C (lam m)) (hx : x m = vector C (lam m)) :
    canonicalSumV C lam m a (PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update x m (opF C (lam m) i (vector C (lam m))))) =
      a 0 • PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update x m (opF C (lam m) i (vector C (lam m)))) +
        (a (Finsupp.single i 1) * (1 - (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) *
            qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (lam m i)) •
          piTensorBar C lam (lowerGen C lam m i
            (PiTensorProduct.tprod (RatFunc ℚ) fun m => bar C (lam m) (x m))) := by
  have hb : (fun m' => bar C (lam m')
      (Function.update x m (opF C (lam m) i (vector C (lam m))) m')) =
      Function.update (fun m' => bar C (lam m') (x m')) m (opF C (lam m) i (vector C (lam m))) := by
    funext m'
    by_cases hm : m' = m
    · subst hm
      rw [Function.update_self, Function.update_self, bar_opF, bar_vector]
    · rw [Function.update_of_ne hm, Function.update_of_ne hm]
  have hq : ratFuncBar (qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (lam m i)) =
        qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (lam m i) :=
    Udot.ratFuncBar_qInt (C.d i) (lam m i)
  rw [canonicalSumV_apply, piTensorBar_tprod, hb, canonicalSum_tprod_update_opF C lam m _ i _
      (by rw [hx, bar_vector]), map_add, map_smulₛₗ, map_smulₛₗ, ← hb, ← piTensorBar_tprod,
    piTensorBar_piTensorBar, ratFuncBar_ratFuncBar, map_mul, map_mul, hq, ratFuncBar_ratFuncBar,
    map_sub, map_one, map_pow, map_pow, ratFuncBar_X, inv_pow, inv_pow]

/-- The bar-conjugate of `F_i` on the first factor of a pure tensor is `F_i` on that factor. -/
theorem piTensorBar_lowerGen_one_tprod (h : 0 < l) (i : I)
    (x : ∀ m : Fin l, IntegrableModule.RootForm C (lam m)) :
    piTensorBar C lam (lowerGen C lam 1 i
        (PiTensorProduct.tprod (RatFunc ℚ) fun m => bar C (lam m) (x m))) =
      PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update x ⟨0, h⟩ (opF C (lam ⟨0, h⟩) i (x ⟨0, h⟩))) := by
  rw [lowerGen_one_tprod C lam h, piTensorBar_tprod]
  refine congrArg _ (funext fun m => ?_)
  by_cases hm : m = ⟨0, h⟩
  · subst hm
    rw [Function.update_self, Function.update_self, bar_opF, bar_bar]
  · rw [Function.update_of_ne hm, Function.update_of_ne hm, bar_bar]

/-- The bar-conjugate of `F_i` on the first two factors of a pure tensor with the highest weight
vector `v` at the second one: `F_i (x ⊗ v) = q_i^(λ₂(i)) F_i x ⊗ v + x ⊗ F_i v`. -/
theorem piTensorBar_lowerGen_two_tprod (h : 1 < l) (i : I)
    (x : ∀ m : Fin l, IntegrableModule.RootForm C (lam m))
    (hx : x ⟨1, h⟩ = vector C (lam ⟨1, h⟩)) :
    piTensorBar C lam (lowerGen C lam 2 i
        (PiTensorProduct.tprod (RatFunc ℚ) fun m => bar C (lam m) (x m))) =
      (RatFunc.X : RatFunc ℚ) ^ (C.d i * lam ⟨1, h⟩ i) •
          PiTensorProduct.tprod (RatFunc ℚ)
            (Function.update x ⟨0, Nat.zero_lt_of_lt h⟩
              (opF C (lam ⟨0, Nat.zero_lt_of_lt h⟩) i (x ⟨0, Nat.zero_lt_of_lt h⟩))) +
        PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update x ⟨1, h⟩ (opF C (lam ⟨1, h⟩) i (x ⟨1, h⟩))) := by
  have hu : ∀ k : Fin l, (fun m => bar C (lam m) (Function.update
      (fun m => bar C (lam m) (x m)) k (opF C (lam k) i (bar C (lam k) (x k))) m)) =
      Function.update x k (opF C (lam k) i (x k)) := fun k => by
    funext m
    by_cases hm : m = k
    · subst hm
      rw [Function.update_self, Function.update_self, bar_opF, bar_bar]
    · rw [Function.update_of_ne hm, Function.update_of_ne hm, bar_bar]
  rw [lowerGen_two_tprod C lam h i _ (by rw [hx, bar_vector]), map_add, map_smulₛₗ,
    piTensorBar_tprod, piTensorBar_tprod, hu, hu, map_inv₀, map_pow, ratFuncBar_X, inv_pow, inv_inv]

/-- The product of the operators `∑_ν a_ν ∑ b⁻ (b*)⁺` of two factors, with `a_0 = 1`, on a pure
tensor with `F_i v` at the second factor, for the highest weight vector `v`. -/
theorem prod_canonicalSumV_tprod_update_opF (lam : Fin 2 → I → ℕ) (a : (I →₀ ℕ) → RatFunc ℚ)
    (h0 : a 0 = 1) (i : I) (x : ∀ m : Fin 2, IntegrableModule.RootForm C (lam m))
    (hx : x 1 = vector C (lam 1)) :
    (List.ofFn fun m : Fin 2 => canonicalSumV C lam m a).prod (PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update x 1 (opF C (lam 1) i (vector C (lam 1))))) =
      PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update x 1 (opF C (lam 1) i (vector C (lam 1)))) +
        (a (Finsupp.single i 1) * (1 - (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) *
            qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (lam 1 i)) •
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update x 0 (opF C (lam 0) i (x 0))) := by
  have h2 : (List.ofFn fun m : Fin 2 => canonicalSumV C lam m a).prod =
      canonicalSumV C lam 0 a * canonicalSumV C lam 1 a := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one]
    rfl
  rw [h2, canonicalSumV_of_val_eq_zero C lam 0 _ rfl, h0, one_smul, one_mul,
    canonicalSumV_tprod_update_opF C lam 1 _ i x hx, h0, one_smul]
  exact congrArg _ (congrArg _ (piTensorBar_lowerGen_one_tprod C lam (Nat.zero_lt_two) i x))

/-- The coefficient `a_{α_i}` can be read off from the value at `v ⊗ F_i v` of the product of the
operators `∑_ν a_ν ∑ b⁻ (b*)⁺` of two factors. -/
theorem coeff_eq_neg_of_prod_canonicalSumV_eq (lam : Fin 2 → I → ℕ) (a : (I →₀ ℕ) → RatFunc ℚ)
    (h0 : a 0 = 1) (i : I) (hi : 1 ≤ lam 0 i) {c : RatFunc ℚ}
    (h : (List.ofFn fun m : Fin 2 => canonicalSumV C lam m a).prod
        (PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update (fun m => vector C (lam m)) 1 (opF C (lam 1) i (vector C (lam 1))))) =
      PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update (fun m => vector C (lam m)) 1 (opF C (lam 1) i (vector C (lam 1)))) -
        c • PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update (fun m => vector C (lam m)) 0 (opF C (lam 0) i (vector C (lam 0))))) :
    a (Finsupp.single i 1) * (1 - (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) *
      qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (lam 1 i) = -c := by
  obtain ⟨φ, hφ, -, -⟩ := exists_dual_tprod_update_opF C lam i 0 hi
  have h' := congrArg φ h
  rw [prod_canonicalSumV_tprod_update_opF C lam a h0 i _ rfl, map_add, map_sub, map_smul,
    map_smul, hφ, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h'
  linear_combination h'

/-- The operators `∑_ν a_ν ∑ b⁻ (b*)⁺` with `a_0 = 1` are invertible. -/
theorem isUnit_canonicalSumV (m : Fin l) (a : (I →₀ ℕ) → RatFunc ℚ) (h0 : a 0 = 1) :
    IsUnit (canonicalSumV C lam m a) := by
  have h := (Module.End.isUnit_iff _).1
    (isUnit_canonicalSum C lam m (fun ν => ratFuncBar (a ν)) (by rw [h0, map_one]))
  have hc : Function.Involutive (piTensorBar C lam) := piTensorBar_piTensorBar C lam
  refine (Module.End.isUnit_iff _).2 ?_
  rw [show ⇑(canonicalSumV C lam m a) = _ from funext (canonicalSumV_apply C lam m a)]
  exact hc.bijective.comp (h.comp hc.bijective)

end FurtherNotions.TensorBar
