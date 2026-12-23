/-
The Shapovalov form of a tensor product of integrable highest weight modules is the only invariant
form that extends the one of the first factors.
-/
import Canon.Lemmas.FurtherNotions.TensorBar.ShapovalovForm
import Canon.Lemmas.QuantumGroup.TwistedShapovalovUnique

/-!
# The form `⟨Θ^(ℓ) v, w⟩_Ш` is determined by its invariance

The quantum group acts on `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` through the coproduct `F_i ⊗ K_i + 1 ⊗ F_i`,
`E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, and `τ` is its antiautomorphism with `τ(F_i) = q_i⁻¹ K_i E_i`,
`τ(E_i) = q_i⁻¹ K_i⁻¹ F_i` and `τ(K_i) = K_i⁻¹`.  A form of `l + 1` factors with
`⟨u v, w⟩ = ⟨v, τ(u) w⟩` that extends the form `⟨Θ^(l) v, w⟩_Ш` of the first `l` factors along
`x ↦ x ⊗ v`, for the highest weight vector `v` of the last factor, is the form `⟨Θ^(l+1) v, w⟩_Ш`
(`eq_piTensorShapovalov_quasiR_of_hermitian`).
-/

open scoped TensorProduct

namespace FurtherNotions.TensorBar

open QuantumGroup QuantumGroup.IntegrableModule QuantumGroup.IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The elements `K_i` and `E_i` satisfy `K_i E_i = q_i² E_i K_i` on the tensor product, through the
bar-conjugate coproduct. -/
theorem map_opK_piTensorEBar_map_opKInv (i : I)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    PiTensorProduct.map (fun m => opK C (lam m) i) (piTensorEBar C lam i
        (PiTensorProduct.map (fun m => opKInv C (lam m) i) x)) =
      (RatFunc.X : RatFunc ℚ) ^ C.pairing i i • piTensorEBar C lam i x := by
  have hc : Function.Involutive (piTensorBar C lam) := piTensorBar_piTensorBar C lam
  have hX : ((RatFunc.X : RatFunc ℚ) ^ C.pairing i i) ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
  have h := LinearMap.congr_fun (map_opK_mul_piTensorE C lam i i) (piTensorBar C lam x)
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply] at h
  apply hc.injective
  rw [piTensorBar_map C lam fun m => bar_opK C (lam m) i, piTensorBar_piTensorEBar,
    piTensorBar_map C lam fun m => bar_opKInv C (lam m) i, map_smulₛₗ, piTensorBar_piTensorEBar,
    ← inv_smul_eq_iff₀ hX |>.2 h, map_smul, map_zpow₀, ratFuncBar_X, inv_zpow]
  exact congrArg _ (LinearMap.congr_fun (map_opK_mul_map_opKInv C lam i).2 _)

/-- The elements `K_i` and `F_i` satisfy `F_i K_i = q_i² K_i F_i` on the tensor product, through the
bar-conjugate coproduct. -/
theorem map_opKInv_piTensorFBar_map_opK (i : I)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    PiTensorProduct.map (fun m => opKInv C (lam m) i) (piTensorFBar C lam i
        (PiTensorProduct.map (fun m => opK C (lam m) i) x)) =
      (RatFunc.X : RatFunc ℚ) ^ C.pairing i i • piTensorFBar C lam i x := by
  have hc : Function.Involutive (piTensorBar C lam) := piTensorBar_piTensorBar C lam
  have h := LinearMap.congr_fun (map_opK_mul_piTensorF C lam i i)
    (PiTensorProduct.map (fun m => opKInv C (lam m) i) (piTensorBar C lam x))
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply] at h
  apply hc.injective
  rw [piTensorBar_map C lam fun m => bar_opKInv C (lam m) i, piTensorBar_piTensorFBar,
    piTensorBar_map C lam fun m => bar_opK C (lam m) i, map_smulₛₗ, piTensorBar_piTensorFBar,
    h, map_zpow₀, ratFuncBar_X, inv_zpow, zpow_neg]
  exact congrArg _ (congrArg _ (LinearMap.congr_fun (map_opK_mul_map_opKInv C lam i).1 _))

/-- A form on `V(λ₁) ⊗ ⋯ ⊗ V(λ_{l+1})` that satisfies `⟨u x, y⟩ = ⟨x, τ(u) y⟩` and extends the form
of the first `l` factors along `x ↦ x ⊗ v`, for the highest weight vector `v` of the last factor, is
`(x, y) ↦ ⟨Θ x, y⟩_Ш`. -/
theorem eq_piTensorShapovalov_quasiR_of_hermitian (lam : Fin (l + 1) → I → ℕ)
    (B : (⨂[RatFunc ℚ] m : Fin (l + 1), IntegrableModule.RootForm C (lam m)) →ₛₗ[ratFuncBar]
      (⨂[RatFunc ℚ] m : Fin (l + 1), IntegrableModule.RootForm C (lam m)) →ₗ[RatFunc ℚ] RatFunc ℚ)
    (hK : ∀ i x y, B (PiTensorProduct.map (fun m => opK C (lam m) i) x) y =
      B x (PiTensorProduct.map (fun m => opKInv C (lam m) i) y))
    (hE : ∀ i x y, B (piTensorEBar C lam i x) y = B x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
      PiTensorProduct.map (fun m => opKInv C (lam m) i) (piTensorFBar C lam i y)))
    (hF : ∀ i x y, B (piTensorFBar C lam i x) y = B x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
      PiTensorProduct.map (fun m => opK C (lam m) i) (piTensorEBar C lam i y)))
    (hv : ∀ x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc),
      B (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x
          (vector C (lam (Fin.last l))))
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) y
          (vector C (lam (Fin.last l)))) =
      Carrier.piTensorShapovalov C _ (Carrier.quasiR C (fun m => lam m.castSucc) x) y)
    (x y : ⨂[RatFunc ℚ] m : Fin (l + 1), IntegrableModule.RootForm C (lam m)) :
    B x y = Carrier.piTensorShapovalov C lam (Carrier.quasiR C lam x) y := by
  let D : (⨂[RatFunc ℚ] m : Fin (l + 1), IntegrableModule.RootForm C (lam m)) →ₗ[RatFunc ℚ]
      (⨂[RatFunc ℚ] m : Fin (l + 1), IntegrableModule.RootForm C (lam m)) →ₛₗ[ratFuncBar]
        RatFunc ℚ :=
    LinearMap.mk₂'ₛₗ (RingHom.id _) ratFuncBar
      (fun x y => B (piTensorBar C lam x) (piTensorBar C lam y))
      (fun x x' y => by rw [map_add, map_add, LinearMap.add_apply])
      (fun a x y => by
        rw [map_smulₛₗ, map_smulₛₗ, LinearMap.smul_apply, ratFuncBar_ratFuncBar, RingHom.id_apply])
      (fun x y y' => by rw [map_add, map_add])
      (fun a x y => by rw [map_smulₛₗ, map_smul])
  have hD : D = Carrier.twistedShapovalov C lam := by
    have hp : ∀ i, (RatFunc.X : RatFunc ℚ) ^ C.pairing i i =
        (RatFunc.X : RatFunc ℚ) ^ C.d i * (RatFunc.X : RatFunc ℚ) ^ C.d i := fun i => by
      rw [CartanDatum.pairing, C.cartan_diag, mul_two, zpow_add₀ RatFunc.X_ne_zero, zpow_natCast]
    have ha : ∀ i, (RatFunc.X : RatFunc ℚ) ^ C.d i ≠ 0 := fun i => pow_ne_zero _ RatFunc.X_ne_zero
    have hp' : ∀ i, ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ * ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ *
        (RatFunc.X : RatFunc ℚ) ^ C.pairing i i = 1 := fun i => by
      rw [hp, mul_assoc, inv_mul_cancel_left₀ (ha i), inv_mul_cancel₀ (ha i)]
    have hK' : ∀ i x y, B (PiTensorProduct.map (fun m => opKInv C (lam m) i) x) y =
        B x (PiTensorProduct.map (fun m => opK C (lam m) i) y) := fun i x y => by
      have h := hK i (PiTensorProduct.map (fun m => opKInv C (lam m) i) x)
        (PiTensorProduct.map (fun m => opK C (lam m) i) y)
      have h1 := LinearMap.congr_fun (map_opK_mul_map_opKInv C lam i).1 x
      have h2 := LinearMap.congr_fun (map_opK_mul_map_opKInv C lam i).2 y
      rw [Module.End.mul_apply, Module.End.one_apply] at h1 h2
      rw [h1, h2] at h
      exact h.symm
    refine eq_twistedShapovalov_of_adjoint C lam D (fun i x y => ?_) (fun i x y => ?_)
      (fun i x y => ?_) fun x y => ?_
    · change B (piTensorBar C lam x) (piTensorBar C lam _) =
        B (piTensorBar C lam _) (piTensorBar C lam y)
      rw [piTensorBar_map C lam fun m => bar_opK C (lam m) i,
        piTensorBar_map C lam fun m => bar_opKInv C (lam m) i, hK]
    · change B (piTensorBar C lam x) (piTensorBar C lam _) =
        B (piTensorBar C lam _) (piTensorBar C lam y)
      rw [piTensorBar_piTensorE, map_smulₛₗ, piTensorBar_map C lam fun m => bar_opKInv C (lam m) i,
        piTensorBar_piTensorF, map_smulₛₗ, LinearMap.smul_apply, hK, hF,
        map_opK_piTensorEBar_map_opKInv, map_smul, map_smul, ratFuncBar_ratFuncBar, smul_smul,
        smul_smul, hp', one_smul]
    · change B (piTensorBar C lam x) (piTensorBar C lam _) =
        B (piTensorBar C lam _) (piTensorBar C lam y)
      rw [piTensorBar_piTensorF, map_smulₛₗ, piTensorBar_map C lam fun m => bar_opK C (lam m) i,
        piTensorBar_piTensorE, map_smulₛₗ, LinearMap.smul_apply, hK', hE,
        map_opKInv_piTensorFBar_map_opK, map_smul, map_smul, ratFuncBar_ratFuncBar, smul_smul,
        smul_smul, hp', one_smul]
    · change B (piTensorBar C lam _) (piTensorBar C lam _) = _
      rw [piTensorBar_snocTensor, piTensorBar_snocTensor, bar_vector, hv,
        piTensorShapovalov_quasiR_piTensorBar]
  have h := LinearMap.congr_fun (LinearMap.congr_fun hD (piTensorBar C lam x)) (piTensorBar C lam y)
  rw [← piTensorShapovalov_quasiR_piTensorBar, piTensorBar_piTensorBar,
    piTensorBar_piTensorBar] at h
  rw [← h]
  change _ = B (piTensorBar C lam (piTensorBar C lam x)) (piTensorBar C lam (piTensorBar C lam y))
  rw [piTensorBar_piTensorBar, piTensorBar_piTensorBar]

end FurtherNotions.TensorBar
