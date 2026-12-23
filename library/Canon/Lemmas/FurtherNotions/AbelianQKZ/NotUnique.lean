/-
Solutions of the abelian qKZ equations with the same asymptotics.
-/
import Canon.Lemmas.QuantumGroup.GTL.ModuleWeights
import Canon.Lemmas.QuantumGroup.Yangian.EvalSlTwo
import Canon.QuantumGroup.QuantumAffine.CommutativeRMatrix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Asymptotics do not determine a solution

On two evaluation modules of `sl(2)` let `N` be the operator that takes the tensor of two vectors of
highest weight to one of a highest and a lowest weight, and the other tensors of weight vectors to
`0`.  If the real part of `ħ` is positive then a function `F` of `s` and `F (1 + N)` have the same
asymptotics on weight vectors, since the exponent of `s 0 - s 1` is smaller on the second tensor.

## Main results

* `AbelianQKZ.tendsto_mul_one_add_lowering`: the asymptotics.
-/

noncomputable section

open Filter PiTensorProduct TensorProduct Topology
open QuantumGroup QuantumGroup.GTL QuantumGroup.Yangian YangianEvalSlTwo

namespace FurtherNotions.AbelianQKZ

variable {ħ : ℂ}

variable (ħ) in
/-- The operator that lowers the weight of the second factor on tensors of two vectors of highest
weight. -/
def lowering : Module.End ℂ (⨂[ℂ] _ : Fin 2, Eval ħ 0) :=
  PiTensorProduct.map fun k =>
    ((evalBasis ħ 0).coord 0).smulRight (![topVector ħ 0, bottomVector ħ 0] k)

/-- The value of the lowering operator at a pure tensor. -/
theorem lowering_tprod (v : Fin 2 → Eval ħ 0) : lowering ħ (tprod ℂ v) =
    (coord (v 0) 0 * coord (v 1) 0) • tprod ℂ ![topVector ħ 0, bottomVector ħ 0] := by
  rw [lowering, PiTensorProduct.map_tprod, ← Fin.prod_univ_two fun k => coord (v k) 0,
    ← MultilinearMap.map_smul_univ]
  rfl

/-- The lowering operator is not zero. -/
theorem lowering_ne_zero : lowering ħ ≠ 0 := fun h => by
  have h1 := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ).compLinearMap
    fun k => (evalBasis ħ 0).coord k)) ((lowering_tprod fun _ => topVector ħ 0).symm.trans
      (LinearMap.congr_fun h _))
  rw [map_smul, PiTensorProduct.lift.tprod] at h1
  simp [topVector, bottomVector, evalBasis] at h1
  exact h1.elim one_ne_zero one_ne_zero

/-- The operator `1 + N` is invertible. -/
theorem isUnit_one_add_lowering : IsUnit (1 + lowering ħ) := by
  refine IsNilpotent.isUnit_one_add ⟨2, PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)⟩
  rw [pow_two]
  change lowering ħ (lowering ħ (tprod ℂ v)) = 0
  rw [lowering_tprod, map_smul, lowering_tprod]
  simp [bottomVector]

/-- The vectors of weight `m` of an evaluation module. -/
theorem mem_weightSpace_eval_iff {a : ℂ} {v : Eval ħ a} {m : ℤ} :
    v ∈ Yangian.weightSpace CartanDatum.slTwo ħ (Eval ħ a) (fun _ => (m : ℂ)) ↔
      coord v 0 = m * coord v 0 ∧ -coord v 1 = m * coord v 1 := by
  have e : (CartanDatum.slTwo.d 0 : ℂ) = 1 := by simp [show CartanDatum.slTwo.d 0 = 1 from rfl]
  have h0 (x : ℂ) : a ^ 0 * x = x := by rw [pow_zero, one_mul]
  refine (mem_weightSpace_iff CartanDatum.slTwo ħ (μ := fun _ => m)).trans
    (Fin.forall_fin_one.trans ?_)
  rw [e, one_mul]
  refine (Eq.congr_left (xiOp_eval_apply 0 v)).trans
    (funext_iff.trans (Fin.forall_fin_two.trans ?_))
  exact and_congr (Eq.congr_left (h0 _)) (Eq.congr_left (congrArg Neg.neg (h0 _)))

/-- The invariant form of the weights `m` and `n` of `sl(2)` is `m n / 2`. -/
theorem weightForm_slTwo (m n : ℤ) :
    QuantumAffine.weightForm CartanDatum.slTwo 2 (fun _ _ => 1) (fun _ => m) (fun _ => n) =
      m * n / 2 := by
  have h1 : (1 : LaurentPolynomial ℤ).coeff = Finsupp.single 0 1 := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
  simp [QuantumAffine.weightForm, h1, show CartanDatum.slTwo.d 0 = 1 from rfl]
  ring

/-- Negative powers tend to zero in the right half-plane. -/
theorem tendsto_cpow_neg {α : Type*} {L : Filter α} {z : α → ℂ} (hħ : 0 < ħ.re)
    (hz : Tendsto (fun a => (z a).re) L atTop) : Tendsto (fun a => z a ^ (-ħ)) L (𝓝 0) := by
  have h1 : Tendsto (fun a => ‖z a‖ ^ (-ħ.re) * Real.exp (Real.pi * |ħ.im|)) L (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hħ).comp
      (tendsto_atTop_mono (fun a => (Complex.re_le_norm (z a))) hz)).mul_const
        (Real.exp (Real.pi * |ħ.im|))
  refine squeeze_zero_norm (fun a => (Complex.norm_cpow_le _ _).trans ?_) h1
  rw [div_eq_mul_inv, ← Real.exp_neg, Complex.neg_re, Complex.neg_im]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  calc -((z a).arg * -ħ.im) ≤ |(z a).arg * ħ.im| := by
        rw [mul_neg, neg_neg]
        exact le_abs_self _
    _ ≤ _ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)

/-- **The asymptotics on weight vectors do not change** when the function is multiplied by
`1 + N`. -/
theorem tendsto_mul_one_add_lowering (hħ : 0 < ħ.re) {L : Filter (Fin 2 → ℂ)}
    (hL : Tendsto (fun s => (s 0 - s 1).re) L atTop)
    {F : (Fin 2 → ℂ) → Module.End ℂ (⨂[ℂ] _ : Fin 2, Eval ħ 0)}
    (h : ∀ (μ : Fin 2 → ℤ) (v : Fin 2 → Eval ħ 0),
      (∀ k, v k ∈ Yangian.weightSpace CartanDatum.slTwo ħ (Eval ħ 0) fun _ => (μ k : ℂ)) →
      ∀ φ : Module.Dual ℂ (⨂[ℂ] _ : Fin 2, Eval ħ 0),
        Tendsto (fun s => (s 0 - s 1) ^ (-ħ * (μ 0 * μ 1 / 2)) * φ (F s (tprod ℂ v))) L
          (𝓝 (φ (tprod ℂ v)))) (μ : Fin 2 → ℤ) (v : Fin 2 → Eval ħ 0)
    (hv : ∀ k, v k ∈ Yangian.weightSpace CartanDatum.slTwo ħ (Eval ħ 0) fun _ => (μ k : ℂ))
    (φ : Module.Dual ℂ (⨂[ℂ] _ : Fin 2, Eval ħ 0)) :
    Tendsto (fun s => (s 0 - s 1) ^ (-ħ * (μ 0 * μ 1 / 2)) *
      φ ((F s * (1 + lowering ħ)) (tprod ℂ v))) L (𝓝 (φ (tprod ℂ v))) := by
  have e (s : Fin 2 → ℂ) : φ ((F s * (1 + lowering ħ)) (tprod ℂ v)) = φ (F s (tprod ℂ v)) +
      coord (v 0) 0 * coord (v 1) 0 * φ (F s (tprod ℂ ![topVector ħ 0, bottomVector ħ 0])) := by
    simp [lowering_tprod]
  simp only [e]
  by_cases hc : coord (v 0) 0 * coord (v 1) 0 = 0
  · simpa [hc] using h μ v hv φ
  have hμ (k : Fin 2) (hk : coord (v k) 0 ≠ 0) : (μ k : ℂ) = 1 :=
    (mul_right_cancel₀ hk ((one_mul _).trans (mem_weightSpace_eval_iff.1 (hv k)).1)).symm
  have hw := h ![1, -1] ![topVector ħ 0, bottomVector ħ 0] (Fin.forall_fin_two.2
    ⟨mem_weightSpace_eval_iff.2 (by simp [topVector]),
      mem_weightSpace_eval_iff.2 (by simp [bottomVector])⟩) φ
  have := (h μ v hv φ).add (((tendsto_cpow_neg hħ hL).mul hw).const_mul
    (coord (v 0) 0 * coord (v 1) 0))
  rw [zero_mul, mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with s hs
  have hs : s 0 - s 1 ≠ 0 := fun e => by simp [e] at hs
  have e : (s 0 - s 1) ^ (-ħ * (μ 0 * μ 1 / 2)) =
      (s 0 - s 1) ^ (-ħ) * (s 0 - s 1) ^ (-ħ * ((![1, -1] 0 : ℤ) * (![1, -1] 1 : ℤ) / 2)) := by
    rw [← Complex.cpow_add _ _ hs, hμ 0 (left_ne_zero_of_mul hc), hμ 1 (right_ne_zero_of_mul hc)]
    congr 1
    simp
    ring
  rw [mul_add, e]
  ring

end FurtherNotions.AbelianQKZ

end
