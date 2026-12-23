/-
The generators of the quantum group on a tensor product of integrable highest weight modules,
through the bar-conjugate coproduct.
-/
import Canon.Lemmas.FurtherNotions.TensorBar
import Canon.Lemmas.QuantumGroup.BarCoproduct
import Canon.Lemmas.QuantumGroup.TorusTensor

/-!
# The bar-conjugate coproduct on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`

Let `c` be the tensor product of the bar involutions of the modules `V(λ_m)`. It turns the action of
the `E_i` and the `F_i` through the coproduct `E_i ⊗ 1 + K_i ⊗ E_i`, `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` into
their action through the bar-conjugate coproduct `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, `F_i ⊗ K_i + 1 ⊗ F_i`. The
second half of the file states this coproduct for the modules of a weight lattice `W`, on which the
quantum group with torus `P*` acts.

## Main definitions

* `FurtherNotions.TensorBar.actE W lam hlam i`, `actF W lam hlam i`: the operators `E_i` and `F_i` of
  the tensor product through the bar-conjugate coproduct.
* `FurtherNotions.TensorBar.actK W lam hlam i`, `actKInv W lam hlam i`: the operators `K_i ⊗ ⋯ ⊗ K_i`
  and `K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹`, with `K_i = q ^ (d_i h_i)`.
-/

open scoped TensorProduct

namespace FurtherNotions.TensorBar

open QuantumGroup QuantumGroup.IntegrableModule QuantumGroup.IntegrableModule.RootForm

section RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The tensor product of the bar involutions turns `F_i` through the coproduct
`F_i ⊗ K_i + 1 ⊗ F_i` into `F_i` through the coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem piTensorBar_piTensorFBar (i : I)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    piTensorBar C lam (piTensorFBar C lam i x) =
      Carrier.piTensorF C lam i (piTensorBar C lam x) := by
  rw [piTensorFBar, piTensorF_eq_sum_ite, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => piTensorBar_map C lam (fun m' x => ?_) x
  split_ifs
  · rfl
  · exact bar_opF C (lam m') i x
  · exact bar_opK C (lam m') i x

/-- The tensor product of the bar involutions turns `E_i` through the coproduct
`E_i ⊗ 1 + K_i⁻¹ ⊗ E_i` into `E_i` through the coproduct `E_i ⊗ 1 + K_i ⊗ E_i`. -/
theorem piTensorBar_piTensorEBar (i : I)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    piTensorBar C lam (piTensorEBar C lam i x) =
      Carrier.piTensorE C lam i (piTensorBar C lam x) := by
  rw [piTensorEBar, piTensorE_eq_sum_ite, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => piTensorBar_map C lam (fun m' x => ?_) x
  split_ifs
  · exact bar_opKInv C (lam m') i x
  · exact bar_opE C (lam m') i x
  · rfl

/-- The tensor product of the bar involutions turns `F_i` through the coproduct
`F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` into `F_i` through the coproduct `F_i ⊗ K_i + 1 ⊗ F_i`. -/
theorem piTensorBar_piTensorF (i : I)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    piTensorBar C lam (Carrier.piTensorF C lam i x) =
      piTensorFBar C lam i (piTensorBar C lam x) := by
  have hc : Function.Involutive (piTensorBar C lam) := piTensorBar_piTensorBar C lam
  rw [hc.eq_iff, piTensorBar_piTensorFBar, hc]

/-- The tensor product of the bar involutions turns `E_i` through the coproduct
`E_i ⊗ 1 + K_i ⊗ E_i` into `E_i` through the coproduct `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`. -/
theorem piTensorBar_piTensorE (i : I)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    piTensorBar C lam (Carrier.piTensorE C lam i x) =
      piTensorEBar C lam i (piTensorBar C lam x) := by
  have hc : Function.Involutive (piTensorBar C lam) := piTensorBar_piTensorBar C lam
  rw [hc.eq_iff, piTensorBar_piTensorEBar, hc]

/-- The tensor product of the bar involutions on `x ⊗ u`, for a vector `u` of the last factor. -/
theorem piTensorBar_snocTensor (lam : Fin (l + 1) → I → ℕ)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
    (u : IntegrableModule.RootForm C (lam (Fin.last l))) :
    piTensorBar C lam
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x u) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
        (piTensorBar C (fun m => lam m.castSucc) x) (bar C (lam (Fin.last l)) u) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod a x =>
    rw [map_smul, LinearMap.smul_apply, map_smulₛₗ, map_smulₛₗ, map_smul, LinearMap.smul_apply,
      PiTensorProduct.snocTensor_tprod, piTensorBar_tprod, piTensorBar_tprod,
      PiTensorProduct.snocTensor_tprod]
    congr 2
    funext m
    induction m using Fin.lastCases with
    | last => rw [Fin.snoc_last, Fin.snoc_last]
    | cast m => rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, map_add, map_add,
      LinearMap.add_apply]

/-- `F_i` on `x ⊗ u` through the coproduct `F_i ⊗ K_i + 1 ⊗ F_i`, for a vector `u` of the last
factor. -/
theorem piTensorFBar_snocTensor (lam : Fin (l + 1) → I → ℕ) (i : I)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
    (u : IntegrableModule.RootForm C (lam (Fin.last l))) :
    piTensorFBar C lam i
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x u) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
          (piTensorFBar C (fun m => lam m.castSucc) i x) (opK C (lam (Fin.last l)) i u) +
        PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x
          (opF C (lam (Fin.last l)) i u) := by
  have hc : Function.Involutive (piTensorBar C lam) := piTensorBar_piTensorBar C lam
  apply hc.injective
  rw [piTensorBar_piTensorFBar, piTensorBar_snocTensor, piTensorF_snocTensor, map_add,
    piTensorBar_snocTensor, piTensorBar_snocTensor, piTensorBar_piTensorFBar, bar_opK, bar_opF]

/-- The tensor product of the bar involutions fixes the pure tensor with `F_i v` at the factor `k`
and the highest weight vectors `v` elsewhere. -/
theorem piTensorBar_tprod_update_opF (k : Fin l) (i : I) :
    piTensorBar C lam (PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update (fun m => vector C (lam m)) k (opF C (lam k) i (vector C (lam k))))) =
      PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update (fun m => vector C (lam m)) k (opF C (lam k) i (vector C (lam k)))) := by
  rw [piTensorBar_tprod]
  refine congrArg _ (funext fun m => ?_)
  by_cases hm : m = k
  · subst hm
    rw [Function.update_self, bar_opF, bar_vector]
  · rw [Function.update_of_ne hm, bar_vector]

/-- On two factors, `F_i (v ⊗ v) = q_i^(λ₂(i)) F_i v ⊗ v + v ⊗ F_i v` through the coproduct
`F_i ⊗ K_i + 1 ⊗ F_i`, for the highest weight vectors `v`. -/
theorem piTensorFBar_tprod_vector_two (lam : Fin 2 → I → ℕ) (i : I) :
    piTensorFBar C lam i (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) =
      (RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i) •
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
            (opF C (lam 0) i (vector C (lam 0)))) +
        PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 1
          (opF C (lam 1) i (vector C (lam 1)))) := by
  have hc : Function.Involutive (piTensorBar C lam) := piTensorBar_piTensorBar C lam
  apply hc.injective
  rw [piTensorBar_piTensorFBar, piTensorBar_tprod_vector, piTensorF_tprod_vector_two, map_add,
    map_smulₛₗ, piTensorBar_tprod_update_opF, piTensorBar_tprod_update_opF, map_pow, ratFuncBar_X,
    inv_pow]

end RootForm

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- The generator `E_i` of the quantum group on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` through the bar-conjugate
coproduct `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`: the sum over the factors `m` of the operators that act by `E_i`
on the factor `m`, by `K_i⁻¹` on the factors on its left and by `1` on the others. -/
noncomputable def actE (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :=
  ∑ m : Fin l, PiTensorProduct.map fun m' =>
    Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m') (hlam m'))
      (if m' < m then
        Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
          (-W.torusDatum.root i)
      else if m' = m then
        Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i
      else 1)

/-- The generator `F_i` of the quantum group on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` through the bar-conjugate
coproduct `F_i ⊗ K_i + 1 ⊗ F_i`: the sum over the factors `m` of the operators that act by `F_i` on
the factor `m`, by `K_i` on the factors on its right and by `1` on the others. -/
noncomputable def actF (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :=
  ∑ m : Fin l, PiTensorProduct.map fun m' =>
    Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m') (hlam m'))
      (if m' < m then 1
      else if m' = m then
        Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i
      else
        Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
          (W.torusDatum.root i))

/-- The element `K_i = q ^ (d_i h_i)` of the quantum group on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`: the operator
`K_i ⊗ ⋯ ⊗ K_i`. -/
noncomputable def actK (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :=
  PiTensorProduct.map fun m =>
    Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
      (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (W.torusDatum.root i))

/-- The element `K_i⁻¹` of the quantum group on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`: the operator
`K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹`. -/
noncomputable def actKInv (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :=
  PiTensorProduct.map fun m =>
    Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
      (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (-W.torusDatum.root i))

/-- The operator `E_i` through the bar-conjugate coproduct, in terms of the spaces of the
factors. -/
theorem actE_eq (i : I) :
    actE W lam hlam i = piTensorEBar C (fun m => labels W (lam m)) i := by
  refine Finset.sum_congr rfl fun m _ => congrArg PiTensorProduct.map (funext fun m' => ?_)
  split_ifs
  · exact lsmul_uq_K_neg_root W (lam m') (hlam m') i
  · exact lsmul_uq_E W (lam m') (hlam m') i
  · exact map_one _

/-- The operator `F_i` through the bar-conjugate coproduct, in terms of the spaces of the
factors. -/
theorem actF_eq (i : I) :
    actF W lam hlam i = piTensorFBar C (fun m => labels W (lam m)) i := by
  refine Finset.sum_congr rfl fun m _ => congrArg PiTensorProduct.map (funext fun m' => ?_)
  split_ifs
  · exact map_one _
  · exact lsmul_uq_F W (lam m') (hlam m') i
  · exact lsmul_uq_K_root W (lam m') (hlam m') i

/-- The operator `K_i ⊗ ⋯ ⊗ K_i`, in terms of the spaces of the factors. -/
theorem actK_eq (i : I) :
    actK W lam hlam i = PiTensorProduct.map fun m => opK C (labels W (lam m)) i :=
  congrArg PiTensorProduct.map (funext fun m => lsmul_uq_K_root W (lam m) (hlam m) i)

/-- The operator `K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹`, in terms of the spaces of the factors. -/
theorem actKInv_eq (i : I) :
    actKInv W lam hlam i = PiTensorProduct.map fun m => opKInv C (labels W (lam m)) i :=
  congrArg PiTensorProduct.map (funext fun m => lsmul_uq_K_neg_root W (lam m) (hlam m) i)

/-- The integral form of the tensor product is stable under `F_i`. -/
theorem actF_mem_piTensorIntegralForm (i : I)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)}
    (hx : x ∈ piTensorIntegralForm W lam hlam) :
    actF W lam hlam i x ∈ piTensorIntegralForm W lam hlam := by
  have h : actF W lam hlam i x = tensorBar W lam hlam
      (Carrier.piTensorF C (fun m => labels W (lam m)) i (tensorBar W lam hlam x)) := by
    rw [actF_eq]
    exact ((piTensorBar_piTensorF C (fun m => labels W (lam m)) i _).trans
      (congrArg _ (piTensorBar_piTensorBar C (fun m => labels W (lam m)) x))).symm
  rw [h]
  exact tensorBar_mem_piTensorIntegralForm W lam hlam
    (piTensorF_mem_piTensorIntegralForm C (fun m => labels W (lam m)) i
      (tensorBar_mem_piTensorIntegralForm W lam hlam hx))

/-- The integral form of the tensor product is stable under `E_i`. -/
theorem actE_mem_piTensorIntegralForm (i : I)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)}
    (hx : x ∈ piTensorIntegralForm W lam hlam) :
    actE W lam hlam i x ∈ piTensorIntegralForm W lam hlam := by
  have h : actE W lam hlam i x = tensorBar W lam hlam
      (Carrier.piTensorE C (fun m => labels W (lam m)) i (tensorBar W lam hlam x)) := by
    rw [actE_eq]
    exact ((piTensorBar_piTensorE C (fun m => labels W (lam m)) i _).trans
      (congrArg _ (piTensorBar_piTensorBar C (fun m => labels W (lam m)) x))).symm
  rw [h]
  exact tensorBar_mem_piTensorIntegralForm W lam hlam
    (piTensorE_mem_piTensorIntegralForm C (fun m => labels W (lam m)) i
      (tensorBar_mem_piTensorIntegralForm W lam hlam hx))

end FurtherNotions.TensorBar
