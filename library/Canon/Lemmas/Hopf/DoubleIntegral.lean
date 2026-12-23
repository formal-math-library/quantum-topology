import Canon.Lemmas.Hopf.Dual
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.Lemmas.Hopf.IntegralField

/-!
# Right integrals on the Drinfeld double

Let `H` be a finite-dimensional Hopf algebra over a field, `μ` a right integral on `H` and `Λ` a
left integral in `H`.  Since the coproduct of the double is `Δ (f h) = ∑ f₂ h₁ ⊗ f₁ h₂`, the form
`f h ↦ f(Λ) μ(h)` is a right integral on `D(H)`.

## Main definitions and results

* `Hopf.DrinfeldDouble.pairingForm μ Λ`: the form `f h ↦ f(Λ) μ(h)`.
* `Hopf.DrinfeldDouble.isRightIntegralOn_pairingForm`: it is a right integral.
-/

open TensorProduct Coalgebra

noncomputable section

namespace Hopf

namespace DrinfeldDouble

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The linear form `f h ↦ f(Λ) μ(h)` on the Drinfeld double, for a form `μ` and an element `Λ`. -/
def pairingForm (μ : H →ₗ[k] k) (Λ : H) : DrinfeldDouble k H →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ
    TensorProduct.map (Module.Dual.eval k H Λ ∘ₗ (Dual.linearEquiv k H).toLinearMap) μ

variable {k H}

/-- The form takes the product of `f` and `h` to `f(Λ) μ(h)`. -/
theorem pairingForm_inl_mul_inr (μ : H →ₗ[k] k) (Λ : H) (f : Dual k H) (h : H) :
    pairingForm k H μ Λ (inl k H f * inr k H h) = f Λ * μ h := by
  rw [inl_mul_inr]
  rfl

/-- `∑ f₁ f₂(Λ) = f(Λ) ε` for a left integral `Λ`. -/
theorem rid_lTensor_eval_comul {Λ : H} (hΛ : IsLeftIntegral k Λ) (f : Dual k H) :
    TensorProduct.rid k (Dual k H)
        ((Module.Dual.eval k H Λ ∘ₗ (Dual.linearEquiv k H).toLinearMap).lTensor (Dual k H)
          (Dual.comul k H f)) = f Λ • (1 : Dual k H) := by
  refine Dual.ext fun x => ?_
  have key : ∀ t : Dual k H ⊗[k] Dual k H,
      (TensorProduct.rid k (Dual k H)
        ((Module.Dual.eval k H Λ ∘ₗ (Dual.linearEquiv k H).toLinearMap).lTensor (Dual k H) t)) x =
        Dual.dualDistrib k H t (x ⊗ₜ[k] Λ) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, LinearMap.add_apply, Dual.add_apply, ha, hc]
    | tmul a c =>
      show (c Λ • a) x = a x * c Λ
      rw [Dual.smul_apply, mul_comm]
  rw [key, Dual.dualDistrib_comul_tmul, hΛ x, Dual.smul_apply, Dual.one_apply]
  show f.ofConv (Coalgebra.counit (R := k) x • Λ) = _
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- **The form `f h ↦ f(Λ) μ(h)` is a right integral on the double.** -/
theorem isRightIntegralOn_pairingForm {μ : H →ₗ[k] k} {Λ : H} (hμ : IsRightIntegralOn k μ)
    (hΛ : IsLeftIntegral k Λ) :
    IsRightIntegralOn k (pairingForm k H μ Λ) := by
  intro x
  let p : Dual k H →ₗ[k] k := Module.Dual.eval k H Λ ∘ₗ (Dual.linearEquiv k H).toLinearMap
  let L : Dual k H ⊗[k] H →ₗ[k] k := pairingForm k H μ Λ
  have key : ∀ (t : Dual k H ⊗[k] Dual k H) (u : H ⊗[k] H),
      TensorProduct.lid k (Dual k H ⊗[k] H) (L.rTensor (Dual k H ⊗[k] H)
        (TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H
          (TensorProduct.comm k _ _ t ⊗ₜ[k] u))) =
      TensorProduct.rid k (Dual k H) (p.lTensor (Dual k H) t) ⊗ₜ[k]
        TensorProduct.lid k H (μ.rTensor H u) := by
    intro t u
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, add_tmul, ha, hc]
    | tmul a c =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [map_add, tmul_add, hy, hz]
      | tmul y z =>
        show (p c * μ y) • (a ⊗ₜ[k] z) = (p c • a) ⊗ₜ[k] (μ y • z)
        rw [smul_tmul_smul]
  refine LinearMap.congr_fun (show (TensorProduct.lid k (DrinfeldDouble k H)).toLinearMap ∘ₗ
      (pairingForm k H μ Λ).rTensor (DrinfeldDouble k H) ∘ₗ
        Coalgebra.comul (R := k) (A := DrinfeldDouble k H) =
      (pairingForm k H μ Λ).smulRight 1 from TensorProduct.ext' fun f h => ?_) x
  refine (key (Dual.comul k H f) (Coalgebra.comul h)).trans ?_
  rw [rid_lTensor_eval_comul hΛ, hμ h, smul_tmul_smul]
  rfl

/-- For non-zero integral and element the form is non-zero. -/
theorem pairingForm_ne_zero {μ : H →ₗ[k] k} {Λ : H} (hμ : μ ≠ 0) (hΛ : Λ ≠ 0) :
    pairingForm k H μ Λ ≠ 0 := by
  intro h0
  obtain ⟨h, hh⟩ : ∃ h, μ h ≠ 0 := not_forall.1 fun h => hμ (LinearMap.ext h)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k H, φ Λ ≠ 0 :=
    not_forall.1 fun h => hΛ ((Module.forall_dual_apply_eq_zero_iff k Λ).1 h)
  refine mul_ne_zero hφ hh ?_
  have := pairingForm_inl_mul_inr μ Λ ((Dual.linearEquiv k H).symm φ) h
  rwa [h0, LinearMap.zero_apply, Dual.linearEquiv_symm_apply, eq_comm] at this

end DrinfeldDouble

end Hopf

end
