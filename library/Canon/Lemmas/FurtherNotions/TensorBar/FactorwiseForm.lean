/-
The factor-wise q-Shapovalov form and the quasi-R-matrix.
-/
import Canon.Lemmas.FurtherNotions.TensorBar.QuasiR
import Canon.Lemmas.QuantumGroup.TensorShapovalovAdjoint

/-!
# The factor-wise q-Shapovalov form twisted by the quasi-R-matrix

Let `⟨-, -⟩_Ш` be the factor-wise q-Shapovalov form of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, antilinear in its first
variable, and let `Θ` be the quasi-R-matrix.  The generators of the quantum group act through the
coproduct `F_i ⊗ K_i + 1 ⊗ F_i`, `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, by `FurtherNotions.TensorBar.actF` and
`FurtherNotions.TensorBar.actE`.

## Main results

* `FurtherNotions.TensorBar.piTensorShapovalov_quasiR_actF`, `piTensorShapovalov_quasiR_actE`,
  `piTensorShapovalov_quasiR_actK`: the form `(x, y) ↦ ⟨Θ x, y⟩_Ш` is Hermitian for the
  antiautomorphism with `F_i ↦ q_i⁻¹ K_i E_i`, `E_i ↦ q_i⁻¹ K_i⁻¹ F_i`, `K_i ↦ K_i⁻¹`.
* `FurtherNotions.TensorBar.piTensorShapovalov_actF_quasiR_ne`: the form `(x, y) ↦ ⟨x, Θ y⟩_Ш` is not.
* `FurtherNotions.TensorBar.piTensorShapovalov_actF_ne`: the form `⟨-, -⟩_Ш` itself is not.
-/

open scoped TensorProduct

namespace FurtherNotions.TensorBar

open QuantumGroup QuantumGroup.IntegrableModule QuantumGroup.IntegrableModule.RootForm

section RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- In the form `⟨Θ x, y⟩_Ш` the generator `F_i` moves to the second variable as `q_i⁻¹ K_i E_i`. -/
theorem piTensorShapovalov_quasiR_piTensorFBar (i : I)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalov C lam (Carrier.quasiR C lam (piTensorFBar C lam i x)) y =
      Carrier.piTensorShapovalov C lam (Carrier.quasiR C lam x)
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          PiTensorProduct.map (fun m => opK C (lam m) i) (piTensorEBar C lam i y)) := by
  have h := LinearMap.congr_fun (quasiR_mul_piTensorFBar C lam i) x
  rw [Module.End.mul_apply, Module.End.mul_apply] at h
  rw [h, ← piTensorShapovalovFlip_eq_flip, ← piTensorShapovalovFlip_eq_flip,
    piTensorShapovalovFlip_piTensorF]

/-- In the form `⟨Θ x, y⟩_Ш` the generator `E_i` moves to the second variable as
`q_i⁻¹ K_i⁻¹ F_i`. -/
theorem piTensorShapovalov_quasiR_piTensorEBar (i : I)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalov C lam (Carrier.quasiR C lam (piTensorEBar C lam i x)) y =
      Carrier.piTensorShapovalov C lam (Carrier.quasiR C lam x)
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          PiTensorProduct.map (fun m => opKInv C (lam m) i) (piTensorFBar C lam i y)) := by
  have h := LinearMap.congr_fun (quasiR_mul_piTensorEBar C lam i) x
  rw [Module.End.mul_apply, Module.End.mul_apply] at h
  rw [h, ← piTensorShapovalovFlip_eq_flip, ← piTensorShapovalovFlip_eq_flip,
    piTensorShapovalovFlip_piTensorE]

/-- In the form `⟨Θ x, y⟩_Ш` the element `K_i` moves to the second variable as `K_i⁻¹`. -/
theorem piTensorShapovalov_quasiR_map_opK (i : I)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalov C lam
        (Carrier.quasiR C lam (PiTensorProduct.map (fun m => opK C (lam m) i) x)) y =
      Carrier.piTensorShapovalov C lam (Carrier.quasiR C lam x)
        (PiTensorProduct.map (fun m => opKInv C (lam m) i) y) := by
  have h := LinearMap.congr_fun (quasiR_commute_map_opK C lam i).eq x
  rw [Module.End.mul_apply, Module.End.mul_apply] at h
  rw [h, ← piTensorShapovalovFlip_eq_flip, ← piTensorShapovalovFlip_eq_flip,
    piTensorShapovalovFlip_map_opK]

/-- On two factors, for the highest weight vectors `v`: the values `⟨F_i (v ⊗ v), F_i v ⊗ v⟩_Ш`
for the two coproducts `F_i ⊗ K_i + 1 ⊗ F_i` and `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` differ, when `F_i` kills
neither highest weight vector. -/
theorem piTensorShapovalov_piTensorFBar_ne_piTensorF (lam : Fin 2 → I → ℕ) (i : I)
    (h0 : 1 ≤ lam 0 i) (h1 : 1 ≤ lam 1 i) :
    Carrier.piTensorShapovalov C lam
        (piTensorFBar C lam i (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)))
        (PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
          (opF C (lam 0) i (vector C (lam 0))))) ≠
      Carrier.piTensorShapovalov C lam
        (Carrier.piTensorF C lam i (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)))
        (PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
          (opF C (lam 0) i (vector C (lam 0))))) := by
  have hd := C.d_pos i
  have hvv := piTensorShapovalovFlip_update_opF_vector C lam 0 i
  have hvw := piTensorShapovalovFlip_update_opF_vector_of_ne C lam
    (by decide : (0 : Fin 2) ≠ 1) i i
  have hX : (RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  rw [← piTensorShapovalovFlip_eq_flip, ← piTensorShapovalovFlip_eq_flip,
    piTensorFBar_tprod_vector_two, piTensorF_tprod_vector_two, map_add, map_add, map_smulₛₗ,
    map_smulₛₗ, hvv, hvw, add_zero, add_zero, map_inv₀, map_pow, ratFuncBar_X, inv_pow, inv_inv,
    smul_eq_mul, smul_eq_mul]
  have hN := mul_geom_sum (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) (lam 0 i)
  simp only [← pow_mul] at hN ⊢
  intro h
  have hN0 : ∑ j ∈ Finset.range (lam 0 i), (RatFunc.X : RatFunc ℚ) ^ (C.d i * (2 * j)) ≠ 0 := by
    intro hz
    simp only [mul_assoc] at hN
    rw [hz, mul_zero] at hN
    exact LusztigFree.X_pow_ne_one (Nat.mul_ne_zero hd.ne' (by omega)) (sub_eq_zero.1 hN.symm)
  have h2 : ((RatFunc.X : RatFunc ℚ) ^ (C.d i * lam 1 i)) ^ 2 = 1 := by
    rw [sq]
    nth_rewrite 1 [← mul_right_cancel₀ hN0 h]
    exact inv_mul_cancel₀ hX
  rw [← pow_mul] at h2
  exact LusztigFree.X_pow_ne_one (Nat.mul_ne_zero (Nat.mul_ne_zero hd.ne' (by omega)) two_ne_zero)
    h2

/-- On two factors, for the highest weight vectors `v`: the form `⟨-, -⟩_Ш` takes different values
at `(F_i (v ⊗ v), F_i v ⊗ v)` and at `(v ⊗ v, q_i⁻¹ K_i E_i (F_i v ⊗ v))`, when `F_i` kills neither
highest weight vector. -/
theorem piTensorShapovalov_piTensorFBar_ne (lam : Fin 2 → I → ℕ) (i : I)
    (h0 : 1 ≤ lam 0 i) (h1 : 1 ≤ lam 1 i) :
    Carrier.piTensorShapovalov C lam
        (piTensorFBar C lam i (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)))
        (PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
          (opF C (lam 0) i (vector C (lam 0))))) ≠
      Carrier.piTensorShapovalov C lam
        (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m))
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • PiTensorProduct.map (fun m => opK C (lam m) i)
          (piTensorEBar C lam i (PiTensorProduct.tprod (RatFunc ℚ)
            (Function.update (fun m => vector C (lam m)) 0
              (opF C (lam 0) i (vector C (lam 0))))))) := by
  have h := piTensorShapovalov_piTensorFBar_ne_piTensorF C lam i h0 h1
  rwa [← piTensorShapovalovFlip_eq_flip, ← piTensorShapovalovFlip_eq_flip,
    piTensorShapovalovFlip_piTensorF, piTensorShapovalovFlip_eq_flip,
    piTensorShapovalovFlip_eq_flip] at h

/-- On two factors `q_i⁻¹ K_i E_i (F_i v ⊗ v)` is a multiple of `v ⊗ v`, for the highest weight
vectors `v`. -/
theorem exists_map_opK_piTensorEBar_eq_smul (lam : Fin 2 → I → ℕ) (i : I) :
    ∃ c : RatFunc ℚ, ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        PiTensorProduct.map (fun m => opK C (lam m) i) (piTensorEBar C lam i
          (PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
            (opF C (lam 0) i (vector C (lam 0)))))) =
      c • PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) := by
  have h1 : ∃ c : RatFunc ℚ, piTensorEBar C lam i
      (PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
        (opF C (lam 0) i (vector C (lam 0))))) =
      c • PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) := by
    have h := piTensorBar_piTensorEBar C lam i (PiTensorProduct.tprod (RatFunc ℚ)
      (Function.update (fun m => vector C (lam m)) 0 (opF C (lam 0) i (vector C (lam 0)))))
    rw [piTensorBar_tprod_update_opF, piTensorE_tprod_update_zero] at h
    have h' := congrArg (piTensorBar C lam) h
    rw [piTensorBar_piTensorBar, map_smulₛₗ, piTensorBar_tprod_vector] at h'
    exact ⟨_, h'⟩
  obtain ⟨c, hc1⟩ := h1
  have h2 : PiTensorProduct.map (fun m => opK C (lam m) i)
      (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) =
      (∏ m, (RatFunc.X : RatFunc ℚ) ^ (C.d i * lam m i)) •
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m) := by
    rw [PiTensorProduct.map_tprod, ← MultilinearMap.map_smul_univ]
    exact congrArg _ (funext fun m => opK_vector C (lam m) i)
  exact ⟨_, by rw [hc1, map_smul, h2, smul_smul, smul_smul]⟩

/-- On two factors, for the highest weight vectors `v`: the form `(x, y) ↦ ⟨x, Θ y⟩_Ш` takes
different values at `(F_i (v ⊗ v), F_i v ⊗ v)` and at `(v ⊗ v, q_i⁻¹ K_i E_i (F_i v ⊗ v))`, when
`F_i` kills neither highest weight vector. -/
theorem piTensorShapovalov_piTensorFBar_quasiR_ne (lam : Fin 2 → I → ℕ) (i : I)
    (h0 : 1 ≤ lam 0 i) (h1 : 1 ≤ lam 1 i) :
    Carrier.piTensorShapovalov C lam
        (piTensorFBar C lam i (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)))
        (Carrier.quasiR C lam (PiTensorProduct.tprod (RatFunc ℚ)
          (Function.update (fun m => vector C (lam m)) 0
            (opF C (lam 0) i (vector C (lam 0)))))) ≠
      Carrier.piTensorShapovalov C lam
        (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m))
        (Carrier.quasiR C lam (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          PiTensorProduct.map (fun m => opK C (lam m) i)
            (piTensorEBar C lam i (PiTensorProduct.tprod (RatFunc ℚ)
              (Function.update (fun m => vector C (lam m)) 0
                (opF C (lam 0) i (vector C (lam 0)))))))) := by
  have h := piTensorShapovalov_piTensorFBar_ne C lam i h0 h1
  have hb := quasiR_tprod_of_vector C lam
    (Function.update (fun m => vector C (lam m)) 0 (opF C (lam 0) i (vector C (lam 0))))
    fun m hm => Function.update_of_ne (fun h => hm (by rw [h]; rfl)) _ _
  have ha := quasiR_tprod_of_vector C lam (fun m => vector C (lam m)) fun _ _ => rfl
  obtain ⟨c, hc⟩ := exists_map_opK_piTensorEBar_eq_smul C lam i
  rw [hc] at h ⊢
  rwa [hb, map_smul (Carrier.quasiR C lam), ha]

end RootForm

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- In the form `⟨Θ x, y⟩_Ш` on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` the generator `F_i` moves to the second
variable as `q_i⁻¹ K_i E_i`. -/
theorem piTensorShapovalov_quasiR_actF (i : I)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) :
    piTensorShapovalov W lam hlam (quasiR W lam hlam (actF W lam hlam i x)) y =
      piTensorShapovalov W lam hlam (quasiR W lam hlam x)
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          actK W lam hlam i (actE W lam hlam i y)) := by
  rw [actF_eq, actE_eq, actK_eq]
  exact piTensorShapovalov_quasiR_piTensorFBar C (fun m => labels W (lam m)) i x y

/-- In the form `⟨Θ x, y⟩_Ш` on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` the generator `E_i` moves to the second
variable as `q_i⁻¹ K_i⁻¹ F_i`. -/
theorem piTensorShapovalov_quasiR_actE (i : I)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) :
    piTensorShapovalov W lam hlam (quasiR W lam hlam (actE W lam hlam i x)) y =
      piTensorShapovalov W lam hlam (quasiR W lam hlam x)
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          actKInv W lam hlam i (actF W lam hlam i y)) := by
  rw [actF_eq, actE_eq, actKInv_eq]
  exact piTensorShapovalov_quasiR_piTensorEBar C (fun m => labels W (lam m)) i x y

/-- In the form `⟨Θ x, y⟩_Ш` on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` the element `K_i` moves to the second
variable as `K_i⁻¹`. -/
theorem piTensorShapovalov_quasiR_actK (i : I)
    (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) :
    piTensorShapovalov W lam hlam (quasiR W lam hlam (actK W lam hlam i x)) y =
      piTensorShapovalov W lam hlam (quasiR W lam hlam x) (actKInv W lam hlam i y) := by
  rw [actK_eq, actKInv_eq]
  exact piTensorShapovalov_quasiR_map_opK C (fun m => labels W (lam m)) i x y

section TwoFactors

variable (lam : Fin 2 → P) (hlam : ∀ m, W.IsDominant (lam m)) (i : I)
  (h0 : 0 < W.coroot i (lam 0)) (h1 : 0 < W.coroot i (lam 1))
  (a b : ⨂[RatFunc ℚ] m : Fin 2, IntegrableModule W (lam m) (hlam m))
  (ha : a = PiTensorProduct.tprod (RatFunc ℚ) fun m => vector W (lam m) (hlam m))
  (hb : b = PiTensorProduct.tprod (RatFunc ℚ)
    (Function.update (fun m => vector W (lam m) (hlam m)) 0
      (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
        vector W (lam 0) (hlam 0))))

include h0 h1 ha hb

/-- In the factor-wise form itself `F_i` does not move to the second variable as `q_i⁻¹ K_i E_i`: on
two factors `⟨F_i a, b⟩_Ш` and `⟨a, q_i⁻¹ K_i E_i b⟩_Ш` differ for `a = v ⊗ v` and `b = F_i v ⊗ v`,
with the highest weight vectors `v`, when `F_i` kills neither of them. -/
theorem piTensorShapovalov_actF_ne :
    piTensorShapovalov W lam hlam (actF W lam hlam i a) b ≠
      piTensorShapovalov W lam hlam a (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        actK W lam hlam i (actE W lam hlam i b)) := by
  rw [uq_F_smul_eq_opF] at hb
  rw [actF_eq, actE_eq, actK_eq, ha, hb]
  exact piTensorShapovalov_piTensorFBar_ne C (fun m => labels W (lam m)) i (Int.lt_toNat.mpr h0)
    (Int.lt_toNat.mpr h1)

/-- In the form `⟨x, Θ y⟩_Ш` the generator `F_i` does not move to the second variable as
`q_i⁻¹ K_i E_i`: on two factors `⟨F_i a, Θ b⟩_Ш` and `⟨a, Θ (q_i⁻¹ K_i E_i b)⟩_Ш` differ for
`a = v ⊗ v` and `b = F_i v ⊗ v`, with the highest weight vectors `v`, when `F_i` kills neither of
them. -/
theorem piTensorShapovalov_actF_quasiR_ne :
    piTensorShapovalov W lam hlam (actF W lam hlam i a) (quasiR W lam hlam b) ≠
      piTensorShapovalov W lam hlam a (quasiR W lam hlam
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • actK W lam hlam i (actE W lam hlam i b))) := by
  rw [uq_F_smul_eq_opF] at hb
  rw [actF_eq, actE_eq, actK_eq, ha, hb]
  exact piTensorShapovalov_piTensorFBar_quasiR_ne C (fun m => labels W (lam m)) i
    (Int.lt_toNat.mpr h0) (Int.lt_toNat.mpr h1)

end TwoFactors

end FurtherNotions.TensorBar
