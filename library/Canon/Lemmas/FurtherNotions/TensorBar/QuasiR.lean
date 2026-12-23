/-
The quasi-R-matrix on the spaces of integrable highest weight modules.
-/
import Canon.QuantumGroup.QuasiRMatrix
import Canon.Lemmas.QuantumGroup.HermitianUnique
import Canon.Lemmas.QuantumGroup.QuasiRIntertwineRaise
import Canon.Lemmas.QuantumGroup.QuasiRMatrix
import Canon.Lemmas.FurtherNotions.TensorBar.CanonicalSumV
import Canon.Lemmas.FurtherNotions.TensorBar.Generators

/-!
# The quasi-R-matrix `Θ^(ℓ)` on the spaces of the modules

Let `c` be the tensor product of the bar involutions of the modules `V(λ_m)`.  The `ℓ`-fold
quasi-R-matrix `Θ^(ℓ) = Carrier.quasiR C lam` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` is the operator
`Θ̄^(ℓ) = Carrier.quasiRBar C lam` conjugated by `c` (`quasiR_apply`), so it has the properties of
`Θ̄^(ℓ)` with `q` and the `K_i` inverted.

## Main results

* `FurtherNotions.TensorBar.quasiR_apply`: `Θ^(ℓ) x = c (Θ̄^(ℓ) (c x))`.
* `FurtherNotions.TensorBar.quasiR_mul_piTensorFBar`, `quasiR_mul_piTensorEBar`: `Θ^(ℓ)` conjugates the
  coproduct `F_i ⊗ K_i + 1 ⊗ F_i`, `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i` into its bar-conjugate.
* `FurtherNotions.TensorBar.quasiR_commute_map_opK`, `quasiR_commute_map_opKInv`: `Θ^(ℓ)` commutes with
  `K_i ⊗ ⋯ ⊗ K_i` and its inverse.
* `FurtherNotions.TensorBar.quasiR_snocTensor_vector`: `Θ^(ℓ+1) (x ⊗ v) = Θ^(ℓ) x ⊗ v`.
* `FurtherNotions.TensorBar.isUnit_quasiR`: `Θ^(ℓ)` is invertible.
-/

open scoped TensorProduct

namespace FurtherNotions.TensorBar

open QuantumGroup QuantumGroup.IntegrableModule QuantumGroup.IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The bar-conjugate of the coefficient `(-1)^(tr ν) q_ν` is `(-1)^(tr ν) q_ν⁻¹`. -/
theorem ratFuncBar_quasiRCoeff (ν : I →₀ ℕ) :
    ratFuncBar (Carrier.quasiRCoeff C ν) = Carrier.quasiRBarCoeff C ν := by
  rw [Carrier.quasiRCoeff, Carrier.quasiRBarCoeff, map_mul, map_pow, map_pow, map_neg, map_one,
    ratFuncBar_X, inv_pow]

/-- The coefficient of the term of weight `0` is `1`. -/
theorem quasiRCoeff_zero : Carrier.quasiRCoeff C 0 = 1 := by
  rw [Carrier.quasiRCoeff, Finsupp.sum_zero_index, Finsupp.sum_zero_index, pow_zero, pow_zero,
    one_mul]

/-- The coefficient of the term of weight `α_i` is `-q_i`, and the term is
`-(q_i - q_i⁻¹) F_i ⊗ E_i`. -/
theorem quasiRCoeff_single_mul (i : I) :
    Carrier.quasiRCoeff C (Finsupp.single i 1) * (1 - (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) =
      -((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹) := by
  have hX : ((RatFunc.X : RatFunc ℚ) ^ C.d i) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  rw [Carrier.quasiRCoeff, Finsupp.sum_single_index rfl, Finsupp.sum_single_index (zero_mul _),
    one_mul, pow_one]
  field_simp

/-- The `ℓ`-fold quasi-R-matrix is `Θ̄^(ℓ)` conjugated by the tensor product `c` of the bar
involutions of the factors. -/
theorem quasiR_apply (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.quasiR C lam x =
      piTensorBar C lam (Carrier.quasiRBar C lam (piTensorBar C lam x)) := by
  rw [Carrier.quasiR, Carrier.quasiRBar, List.ofFn_eq_map, List.ofFn_eq_map]
  induction List.finRange l generalizing x with
  | nil => exact (piTensorBar_piTensorBar C lam x).symm
  | cons m s ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_apply,
      Module.End.mul_apply, ih]
    rw [canonicalSumV_apply, piTensorBar_piTensorBar]
    simp only [ratFuncBar_quasiRCoeff]

/-- The quasi-R-matrix conjugates `F_i` through the coproduct `F_i ⊗ K_i + 1 ⊗ F_i` into `F_i`
through its bar-conjugate `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem quasiR_mul_piTensorFBar (i : I) :
    Carrier.quasiR C lam * piTensorFBar C lam i =
      Carrier.piTensorF C lam i * Carrier.quasiR C lam := by
  refine LinearMap.ext fun x => ?_
  have h := LinearMap.congr_fun (quasiRBar_mul_piTensorF C lam i) (piTensorBar C lam x)
  rw [Module.End.mul_apply, Module.End.mul_apply] at h
  rw [Module.End.mul_apply, Module.End.mul_apply, quasiR_apply, quasiR_apply,
    piTensorBar_piTensorFBar, h, piTensorBar_piTensorFBar]

/-- The quasi-R-matrix conjugates `E_i` through the coproduct `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i` into `E_i`
through its bar-conjugate `E_i ⊗ 1 + K_i ⊗ E_i`. -/
theorem quasiR_mul_piTensorEBar (i : I) :
    Carrier.quasiR C lam * piTensorEBar C lam i =
      Carrier.piTensorE C lam i * Carrier.quasiR C lam := by
  refine LinearMap.ext fun x => ?_
  have h := LinearMap.congr_fun (quasiRBar_mul_piTensorE C lam i) (piTensorBar C lam x)
  rw [Module.End.mul_apply, Module.End.mul_apply] at h
  rw [Module.End.mul_apply, Module.End.mul_apply, quasiR_apply, quasiR_apply,
    piTensorBar_piTensorEBar, h, piTensorBar_piTensorEBar]

/-- The quasi-R-matrix commutes with `K_i ⊗ ⋯ ⊗ K_i`. -/
theorem quasiR_commute_map_opK (i : I) :
    Commute (Carrier.quasiR C lam) (PiTensorProduct.map fun m => opK C (lam m) i) := by
  refine LinearMap.ext fun x => ?_
  have h := LinearMap.congr_fun (quasiRBar_commute_map_opKInv C lam i).eq (piTensorBar C lam x)
  rw [Module.End.mul_apply, Module.End.mul_apply] at h
  rw [Module.End.mul_apply, Module.End.mul_apply, quasiR_apply, quasiR_apply,
    piTensorBar_map C lam fun m => bar_opK C (lam m) i, h,
    piTensorBar_map C lam fun m => bar_opKInv C (lam m) i]

/-- The quasi-R-matrix commutes with `K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹`. -/
theorem quasiR_commute_map_opKInv (i : I) :
    Commute (Carrier.quasiR C lam) (PiTensorProduct.map fun m => opKInv C (lam m) i) := by
  refine LinearMap.ext fun x => ?_
  have h := LinearMap.congr_fun (quasiRBar_commute_map_opK C lam i).eq (piTensorBar C lam x)
  rw [Module.End.mul_apply, Module.End.mul_apply] at h
  rw [Module.End.mul_apply, Module.End.mul_apply, quasiR_apply, quasiR_apply,
    piTensorBar_map C lam fun m => bar_opKInv C (lam m) i, h,
    piTensorBar_map C lam fun m => bar_opK C (lam m) i]

/-- The quasi-R-matrix `Θ^(ℓ)` is invertible. -/
theorem isUnit_quasiR : IsUnit (Carrier.quasiR C lam) := by
  rw [Carrier.quasiR]
  refine List.prod_isUnit fun f hf => ?_
  obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hf
  exact isUnit_canonicalSumV C lam m _ (quasiRCoeff_zero C)

/-- With at most one tensor factor the quasi-R-matrix is the identity. -/
theorem quasiR_eq_one_of_le_one (hl : l ≤ 1) : Carrier.quasiR C lam = 1 := by
  have h : ∀ m : Fin l, canonicalSumV C lam m (Carrier.quasiRCoeff C) = 1 := fun m => by
    rw [canonicalSumV_of_val_eq_zero C lam m _ (by omega), quasiRCoeff_zero, one_smul]
  rw [Carrier.quasiR]
  simp only [h, List.ofFn_const, List.prod_replicate, one_pow]

/-- The quasi-R-matrix fixes the pure tensors `x ⊗ v ⊗ ⋯ ⊗ v` whose components after the first are
the highest weight vectors. -/
theorem quasiR_tprod_of_vector (x : ∀ m : Fin l, IntegrableModule.RootForm C (lam m))
    (hx : ∀ m : Fin l, (m : ℕ) ≠ 0 → x m = vector C (lam m)) :
    Carrier.quasiR C lam (PiTensorProduct.tprod (RatFunc ℚ) x) =
      PiTensorProduct.tprod (RatFunc ℚ) x := by
  rw [Carrier.quasiR]
  refine list_prod_apply_eq_self _ _ fun f hf => ?_
  obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hf
  by_cases hm : (m : ℕ) = 0
  · rw [canonicalSumV_of_val_eq_zero C lam m _ hm, quasiRCoeff_zero, one_smul,
      Module.End.one_apply]
  · rw [canonicalSumV_tprod_of_vector C lam m _ x (hx m hm), quasiRCoeff_zero, one_smul]

/-- The quasi-R-matrix of `l + 1` factors sends `x ⊗ v`, for the highest weight vector `v` of the
last factor, to `Θ^(l) x ⊗ v`. -/
theorem quasiR_snocTensor_vector (lam : Fin (l + 1) → I → ℕ)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc)) :
    Carrier.quasiR C lam
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x
          (vector C (lam (Fin.last l)))) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
        (Carrier.quasiR C (fun m => lam m.castSucc) x) (vector C (lam (Fin.last l))) := by
  rw [quasiR_apply, piTensorBar_snocTensor, bar_vector, quasiRBar_snocTensor_vector,
    piTensorBar_snocTensor, bar_vector, quasiR_apply]

/-- The quasi-R-matrix of `l + 1` factors is the only operator that commutes with the
`K_i ⊗ ⋯ ⊗ K_i`, conjugates the `F_i` through the coproduct `F_i ⊗ K_i + 1 ⊗ F_i` into the `F_i`
through its bar-conjugate, and sends `x ⊗ v` to `Θ^(l) x ⊗ v` for the highest weight vector `v` of
the last factor. -/
theorem eq_quasiR_of_mul_piTensorFBar (lam : Fin (l + 1) → I → ℕ)
    (T : Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin (l + 1), IntegrableModule.RootForm C (lam m)))
    (hK : ∀ i, Commute T (PiTensorProduct.map fun m => opK C (lam m) i))
    (hF : ∀ i, T * piTensorFBar C lam i = Carrier.piTensorF C lam i * T)
    (hv : ∀ x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc),
      T (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x
          (vector C (lam (Fin.last l)))) =
        PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
          (Carrier.quasiR C (fun m => lam m.castSucc) x) (vector C (lam (Fin.last l)))) :
    T = Carrier.quasiR C lam := by
  -- the vectors `u` of the last factor with `T (x ⊗ u) = Θ (x ⊗ u)` for all `x`
  let W : Submodule (RatFunc ℚ) (IntegrableModule.RootForm C (lam (Fin.last l))) :=
    { carrier := {u | ∀ x, T (PiTensorProduct.snocTensor
        (fun m => IntegrableModule.RootForm C (lam m)) x u) = Carrier.quasiR C lam
          (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x u)}
      add_mem' := fun {a b} ha hb x => by rw [map_add, map_add, map_add, ha x, hb x]
      zero_mem' := fun x => by rw [map_zero, map_zero, map_zero]
      smul_mem' := fun c a ha x => by rw [map_smul, map_smul, map_smul, ha x] }
  have hWK : ∀ i, ∀ u ∈ W, opK C (lam (Fin.last l)) i u ∈ W := fun i u hu x => by
    have hx : PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x
        (opK C (lam (Fin.last l)) i u) =
        PiTensorProduct.map (fun m => opK C (lam m) i)
          (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
            (PiTensorProduct.map (fun m : Fin l => opKInv C (lam m.castSucc) i) x) u) := by
      rw [PiTensorProduct.map_snocTensor]
      exact congrArg (fun z => PiTensorProduct.snocTensor _ z _) (LinearMap.congr_fun
        (map_opK_mul_map_opKInv C (fun m : Fin l => lam m.castSucc) i).1 x).symm
    have h1 := LinearMap.congr_fun (hK i).eq (PiTensorProduct.snocTensor
      (fun m => IntegrableModule.RootForm C (lam m))
      (PiTensorProduct.map (fun m : Fin l => opKInv C (lam m.castSucc) i) x) u)
    have h2 := LinearMap.congr_fun (quasiR_commute_map_opK C lam i).eq (PiTensorProduct.snocTensor
      (fun m => IntegrableModule.RootForm C (lam m))
      (PiTensorProduct.map (fun m : Fin l => opKInv C (lam m.castSucc) i) x) u)
    rw [Module.End.mul_apply, Module.End.mul_apply] at h1 h2
    rw [hx, h1, h2, hu]
  have hW : W = ⊤ := by
    refine eq_top_of_vector_mem_of_opF_mem C _ W (fun x => ?_) fun i u hu x => ?_
    · rw [hv, quasiR_snocTensor_vector]
    · have hx := piTensorFBar_snocTensor C lam i x u
      have h1 := LinearMap.congr_fun (hF i) (PiTensorProduct.snocTensor
        (fun m => IntegrableModule.RootForm C (lam m)) x u)
      have h2 := LinearMap.congr_fun (quasiR_mul_piTensorFBar C lam i) (PiTensorProduct.snocTensor
        (fun m => IntegrableModule.RootForm C (lam m)) x u)
      rw [Module.End.mul_apply, Module.End.mul_apply, hx, map_add] at h1 h2
      rw [hWK i u hu, hu, ← h2] at h1
      exact add_left_cancel h1
  refine LinearMap.ext fun z => ?_
  refine induction_snocTensor C lam (P := fun z => T z = Carrier.quasiR C lam z) (fun x u => ?_)
    (fun a b ha hb => by rw [map_add, map_add, ha, hb]) z
  have hu : u ∈ W := by rw [hW]; exact Submodule.mem_top
  exact hu x

/-- On two factors, `Θ (x ⊗ F_i v) = x ⊗ F_i v - (q_i - q_i⁻¹) [λ₂(i)]_i F_i x ⊗ v` for the highest
weight vector `v` of the second factor, with the quantum integer at `q_i`. -/
theorem quasiR_two_tprod_update_opF (lam : Fin 2 → I → ℕ) (i : I)
    (x : ∀ m : Fin 2, IntegrableModule.RootForm C (lam m)) (hx : x 1 = vector C (lam 1)) :
    Carrier.quasiR C lam (PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update x 1 (opF C (lam 1) i (vector C (lam 1))))) =
      PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update x 1 (opF C (lam 1) i (vector C (lam 1)))) -
        (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹) *
            qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (lam 1 i)) •
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update x 0 (opF C (lam 0) i (x 0))) := by
  rw [Carrier.quasiR, prod_canonicalSumV_tprod_update_opF C lam _ (quasiRCoeff_zero C) i x hx,
    quasiRCoeff_single_mul, neg_mul, neg_smul, ← sub_eq_add_neg]

/-- On two factors the quasi-R-matrix does not conjugate `F_i` through the coproduct
`F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` into `F_i` through `F_i ⊗ K_i + 1 ⊗ F_i`, when `F_i` kills neither highest
weight vector. -/
theorem quasiR_mul_piTensorF_ne (lam : Fin 2 → I → ℕ) (i : I) (h0 : 1 ≤ lam 0 i)
    (h1 : 1 ≤ lam 1 i) :
    Carrier.quasiR C lam * Carrier.piTensorF C lam i ≠
      piTensorFBar C lam i * Carrier.quasiR C lam := by
  intro h
  have hv := quasiR_tprod_of_vector C lam (fun m => vector C (lam m)) fun _ _ => rfl
  have ha := quasiR_tprod_of_vector C lam
    (Function.update (fun m => vector C (lam m)) 0 (opF C (lam 0) i (vector C (lam 0))))
    fun m hm => Function.update_of_ne (fun h => hm (by rw [h]; rfl)) _ _
  -- the values at `v ⊗ v`
  have e1 := LinearMap.congr_fun h (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m))
  have e2 := LinearMap.congr_fun (quasiR_mul_piTensorFBar C lam i)
    (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m))
  rw [Module.End.mul_apply, Module.End.mul_apply, hv, piTensorF_tprod_vector_two,
    piTensorFBar_tprod_vector_two, map_add, map_smul, ha] at e1 e2
  obtain ⟨φ, hφ, -, -⟩ := exists_dual_tprod_update_opF C lam i 0 h0
  have f1 := congrArg φ e1
  have f2 := congrArg φ e2
  rw [map_add, map_add, map_smul, map_smul, hφ, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    at f1 f2
  have hX : ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i)) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have h2 : ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i)) ^ 2 = 1 := by
    have h3 : ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i)) =
        ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹ := by
      linear_combination (f2 - f1) / 2
    rw [sq]
    nth_rewrite 1 [h3]
    exact inv_mul_cancel₀ hX
  rw [← pow_mul] at h2
  have hd := C.d_pos i
  exact LusztigFree.X_pow_ne_one
    (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) two_ne_zero) h2

/-- On three factors, `Θ (v ⊗ v ⊗ F_i v) = v ⊗ v ⊗ F_i v - (q_i - q_i⁻¹) [λ₃(i)]_i x` with
`x = q_i^(-λ₂(i)) F_i v ⊗ v ⊗ v + v ⊗ F_i v ⊗ v`: the coefficient `q_i^(-λ₂(i))` is the difference
of `q_i^(λ₂(i))`, from `K_i` in the coproduct of `F_i`, and of `(q_i - q_i⁻¹) [λ₂(i)]_i`, from
`Θ_{12}` applied after `Θ_{(12)3}`. -/
theorem quasiR_three_tprod_vector_opF (lam : Fin 3 → I → ℕ) (i : I) :
    Carrier.quasiR C lam (PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update (fun m => vector C (lam m)) 2 (opF C (lam 2) i (vector C (lam 2))))) =
      PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update (fun m => vector C (lam m)) 2 (opF C (lam 2) i (vector C (lam 2)))) -
        (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹) *
            qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (lam 2 i)) •
          (((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i))⁻¹ •
              PiTensorProduct.tprod (RatFunc ℚ)
                (Function.update (fun m => vector C (lam m)) 0
                  (opF C (lam 0) i (vector C (lam 0)))) +
            PiTensorProduct.tprod (RatFunc ℚ)
              (Function.update (fun m => vector C (lam m)) 1
                (opF C (lam 1) i (vector C (lam 1))))) := by
  have h3 : Carrier.quasiR C lam =
      canonicalSumV C lam 0 (Carrier.quasiRCoeff C) *
        (canonicalSumV C lam 1 (Carrier.quasiRCoeff C) *
          canonicalSumV C lam 2 (Carrier.quasiRCoeff C)) := by
    rw [Carrier.quasiR, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
    rfl
  have hS2 := canonicalSumV_tprod_update_opF C lam 2 (Carrier.quasiRCoeff C) i
    (fun m => vector C (lam m)) rfl
  have hL2 := piTensorBar_lowerGen_two_tprod C lam (by decide : 1 < 3) i
    (fun m => vector C (lam m)) rfl
  have hS1a := canonicalSumV_tprod_of_vector C lam 1 (Carrier.quasiRCoeff C)
    (Function.update (fun m => vector C (lam m)) 2 (opF C (lam 2) i (vector C (lam 2))))
    (Function.update_of_ne (by decide) _ _)
  have hS1b := canonicalSumV_tprod_of_vector C lam 1 (Carrier.quasiRCoeff C)
    (Function.update (fun m => vector C (lam m)) 0 (opF C (lam 0) i (vector C (lam 0))))
    (Function.update_of_ne (by decide) _ _)
  have hS1c := canonicalSumV_tprod_update_opF C lam 1 (Carrier.quasiRCoeff C) i
    (fun m => vector C (lam m)) rfl
  have hL1 := piTensorBar_lowerGen_one_tprod C lam (by decide : 0 < 3) i
    (fun m => vector C (lam m))
  have hid := X_pow_inv_add_sub_inv_mul_qInt C i (lam 1 i)
  rw [quasiRCoeff_zero, one_smul] at hS1a hS1b
  rw [quasiRCoeff_zero, one_smul, quasiRCoeff_single_mul] at hS2 hS1c
  change _ = _ + _ • piTensorBar C lam (lowerGen C lam 2 i _) at hS2
  change _ = _ + _ • piTensorBar C lam (lowerGen C lam 1 i _) at hS1c
  rw [hL2] at hS2
  rw [hL1] at hS1c
  rw [h3, canonicalSumV_of_val_eq_zero C lam 0 _ rfl, quasiRCoeff_zero, one_smul, one_mul,
    Module.End.mul_apply, hS2, map_add, map_smul, map_add, map_smul, hS1a]
  change _ + _ • (_ • canonicalSumV C lam 1 (Carrier.quasiRCoeff C)
      (PiTensorProduct.tprod (RatFunc ℚ)
        (Function.update (fun m => vector C (lam m)) 0 (opF C (lam 0) i (vector C (lam 0))))) +
    canonicalSumV C lam 1 (Carrier.quasiRCoeff C) (PiTensorProduct.tprod (RatFunc ℚ)
      (Function.update (fun m => vector C (lam m)) 1 (opF C (lam 1) i (vector C (lam 1)))))) = _
  rw [hS1b, hS1c]
  have key : ∀ {K V : Type _} [CommRing K] [AddCommGroup V] [Module K V] (u v w : V)
      {q p s r : K} (t : K), q + p * s = r →
        w + (-p * t) • (r • u + (v + (-p * s) • u)) = w - (p * t) • (q • u + v) := by
    rintro K V _ _ _ u v w q p s _ t rfl
    module
  exact key _ _ _ _ hid

end FurtherNotions.TensorBar
