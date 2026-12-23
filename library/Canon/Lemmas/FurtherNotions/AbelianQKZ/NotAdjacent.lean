/-
Canonical solutions of the abelian qKZ equations that differ in places that are not neighbours.
-/
import Canon.Lemmas.FurtherNotions.AbelianQKZ.Canonical
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalRMatrixSlTwo
import Canon.Lemmas.QuantumGroup.Yangian.LoopEvalSlTwo

/-!
# Places that are not neighbours

If `j` follows `i` in the order of a permutation `σ`, the canonical solutions for `σ` and for
`(i j) σ` differ by the R-matrix on the factors `i` and `j`.  It is not enough that `i` precedes
`j`: for three modules and the order `0, 2, 1` the exchange of `0` and `1` reverses the order, so
that all three R-matrices appear.

## Main results

* `AbelianQKZ.ae_mul_onFactors_eq`: the three R-matrices.
* `AbelianQKZ.not_ae_inverse_mul_eq_onFactors`: for three evaluation modules of the Yangian of
  `sl(2)` the quotient is not the R-matrix of the factors `0` and `1`.
-/

noncomputable section

open Filter Function Module Topology TensorProduct MeasureTheory
open QuantumGroup QuantumGroup.GTL QuantumGroup.Yangian

namespace FurtherNotions.AbelianQKZ

section Three

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ħ : ℂ} {V : Fin 3 → Type*}
  [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)] [∀ k, Module (Yangian C ħ) (V k)]
  [∀ k, IsScalarTower ℂ (Yangian C ħ) (V k)] [∀ k, FiniteDimensional ℂ (V k)] {l : ℕ}
  {c : I → I → LaurentPolynomial ℤ} {ε : Bool}

/-- **Three R-matrices.** The canonical solutions `F` and `G` for the orders `0, 2, 1` and `1, 2, 0`
satisfy `F T₀₁ T₀₂ = G T₁₂`, where the `T` are the quotients of the canonical solutions on two
modules. -/
theorem ae_mul_onFactors_eq (hc : C.IsTCartanInverse l c) (hħ : ħ.im ≠ 0)
    {T : ∀ i j, ℂ → End ℂ (V i ⊗[ℂ] V j)}
    (hT : ∀ i j, i < j → ∀ᶠ z in codiscrete ℂ, pairSol C ħ (V i) (V j) l c ε true z * T i j z =
      pairSol C ħ (V i) (V j) l c ε false z) {F G : (Fin 3 → ℂ) → End ℂ (⨂[ℂ] k, V k)}
    (hF : IsCanonicalQKZSolution C ħ l c ε (Equiv.swap 1 2) F)
    (hG : IsCanonicalQKZSolution C ħ l c ε (Equiv.swap 0 1 * Equiv.swap 1 2) G) :
    ∀ᵐ s, F s * onFactors (zero_ne_one : (0 : Fin 3) ≠ 1) (T 0 1 (s 0 - s 1)) *
        onFactors (show (0 : Fin 3) ≠ 2 by decide) (T 0 2 (s 0 - s 2)) =
      G s * onFactors (show (1 : Fin 3) ≠ 2 by decide) (T 1 2 (s 1 - s 2)) := by
  have h01 : (0 : Fin 3) < 1 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  filter_upwards [
    ae_eq_of_isCanonicalQKZSolution hc hF (isCanonicalQKZSolution_permSolution hc hħ ε _),
    ae_eq_of_isCanonicalQKZSolution hc hG (isCanonicalQKZSolution_permSolution hc hħ ε _),
    ae_productSolution_mul_onFactors (V := V) (c := c) h01
      (d := fun i j => decide ((Equiv.swap 1 2)⁻¹ i < (Equiv.swap 1 2)⁻¹ j))
      (d' := fun i j => decide (i = 0 ∧ j = 2)) (by decide) (by decide) (by decide) (hT 0 1 h01),
    ae_productSolution_mul_onFactors (V := V) (c := c) h02
      (d := fun i j => decide (i = 0 ∧ j = 2)) (d' := fun _ _ => false)
      (by decide) (by decide) (by decide) (hT 0 2 h02),
    ae_productSolution_mul_onFactors (V := V) (c := c) h12
      (d := fun i j => decide ((Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ i <
        (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ j)) (d' := fun _ _ => false)
      (by decide) (by decide) (by decide) (hT 1 2 h12)] with s hF hG h₁ h₂ h₃
  rw [hF, hG, permSolution, permSolution, h₁, h₂, h₃]

end Three

section Constant

/-- A function that is continuous near `0` and takes the same value at `exp (2πi(s₀ - s₂))` and at
`exp (2πi(s₁ - s₂))`, for almost every `s`, is constant near `0`. -/
theorem exists_eventually_eq_const {f : ℂ → ℂ} (hc : ∀ᶠ ζ in 𝓝[≠] 0, ContinuousAt f ζ)
    (hf : ∀ᵐ s : Fin 3 → ℂ, f (cycExp (s 0 - s 2)) = f (cycExp (s 1 - s 2))) :
    ∃ a, ∀ᶠ ζ in 𝓝[≠] 0, f ζ = a := by
  have hlog : ∀ ζ : ℂ, ζ ≠ 0 → ∃ u, cycExp u = ζ := fun ζ hζ =>
    ⟨Complex.log ζ / (2 * Real.pi * Complex.I), by
      rw [cycExp, mul_div_cancel₀ _ Complex.two_pi_I_ne_zero, Complex.exp_log hζ]⟩
  have hcyc : Continuous cycExp := by
    unfold cycExp
    fun_prop
  obtain ⟨ζ₂, h₂, hne₂⟩ := (hc.and self_mem_nhdsWithin).exists
  refine ⟨f ζ₂, ?_⟩
  filter_upwards [hc, self_mem_nhdsWithin] with ζ₁ h₁ hne₁
  obtain ⟨u₁, rfl⟩ := hlog ζ₁ hne₁
  obtain ⟨u₂, rfl⟩ := hlog ζ₂ hne₂
  refine tendsto_nhds_unique_of_frequently_eq (l := 𝓝 (![u₁, u₂, 0] : Fin 3 → ℂ))
    (h₁.tendsto.comp ?_) (h₂.tendsto.comp ?_)
    (mem_closure_iff_frequently.1 (Measure.dense_of_ae hf _))
  · exact ((hcyc.comp ((continuous_apply 0).sub (continuous_apply 2))).tendsto' _ _ (by simp))
  · exact ((hcyc.comp ((continuous_apply 1).sub (continuous_apply 2))).tendsto' _ _ (by simp))

/-- Operators on the factors `0` and `2` and on the factors `1` and `2` of `V ⊗ V ⊗ V` that agree
have the same coefficient at `v ⊗ v`. -/
theorem apply_eq_of_onFactors_eq {V : Type*} [AddCommGroup V] [Module ℂ V] {v : V} {c : Dual ℂ V}
    (hc : c v = 1) {T T' : End ℂ (V ⊗[ℂ] V)}
    (h : onFactors (V := fun _ => V) (show (0 : Fin 3) ≠ 2 by decide) T =
      onFactors (V := fun _ => V) (show (1 : Fin 3) ≠ 2 by decide) T') :
    (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map c c) (T (v ⊗ₜ v)) =
      (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map c c) (T' (v ⊗ₜ v)) := by
  let φ : Dual ℂ (⨂[ℂ] _ : Fin 3, V) :=
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin 3) ℂ).compLinearMap fun _ => c)
  have key : ∀ i : Fin 3, ∀ hi : i ≠ 2, φ ∘ₗ replacePair hi (fun _ => v) =
      LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map c c := fun i hi => TensorProduct.ext' fun x y => by
    fin_cases i <;> simp [φ, replacePair_tmul, Fin.prod_univ_three, update, hc] at hi ⊢
  have := congrArg φ (LinearMap.congr_fun h (PiTensorProduct.tprod ℂ fun _ => v))
  rw [onFactors_tprod, onFactors_tprod] at this
  exact ((LinearMap.congr_fun (key 0 _) _).symm.trans this).trans (LinearMap.congr_fun (key 1 _) _)

end Constant

section Example

open YangianEvalSlTwo LoopEvalSlTwo

variable {ħ : ℂ} (hħ : ∀ n : ℤ, ħ ≠ n)

/-- The highest weight vector of the evaluation module of the loop algebra. -/
def loopTop : LoopEval hħ 0 := evalEquiv hħ 0 0 (topVector ħ 0)

/-- The elements `h_m` act on it by scalars. -/
theorem h_smul_loopTop (m : {m : ℤ // m ≠ 0}) :
    QuantumAffine.h CartanDatum.slTwo (qOf ħ) 0 m • loopTop hħ =
      (((m : ℤ) : ℂ)⁻¹ * qInt (qOf ħ) m * ((alphaOf 0 ^ (m : ℤ) : ℂˣ) : ℂ) *
        ((qOf ħ ^ (-(m : ℤ)) : ℂˣ) : ℂ)) • loopTop hħ := by
  have e : QuantumAffine.qPow CartanDatum.slTwo (qOf ħ) 0 = qOf ħ := pow_one _
  have h1 : QuantumAffine.evalRep CartanDatum.slTwo (qOf ħ) (alphaOf 0) (qPow_ne hħ)
      (QuantumAffine.h CartanDatum.slTwo (qOf ħ) 0 m) =
        (((m : ℤ) : ℂ)⁻¹ * qInt (qOf ħ) m * ((alphaOf 0 ^ (m : ℤ) : ℂˣ) : ℂ)) •
          Matrix.diagonal ![((qOf ħ ^ (-(m : ℤ)) : ℂˣ) : ℂ), -((qOf ħ ^ (m : ℤ) : ℂˣ) : ℂ)] := by
    rw [QuantumAffine.evalRep, QuantumAffine.h, QuantumAffine.lift_mk, QuantumAffine.freeH,
      FreeAlgebra.lift_ι_apply]
    simp only [QuantumAffine.evalGen, e]
  set b : ℂ := ((m : ℤ) : ℂ)⁻¹ * qInt (qOf ħ) m * ((alphaOf 0 ^ (m : ℤ) : ℂˣ) : ℂ)
  refine (evalEquiv hħ 0 0).symm.injective ?_
  rw [loopTop, evalEquiv_smul, h1, map_smul, map_smul, LinearEquiv.symm_apply_apply]
  change b • Matrix.mulVec (Matrix.diagonal _) (![1, 0] : Fin 2 → ℂ) =
    (b * ((qOf ħ ^ (-(m : ℤ)) : ℂˣ) : ℂ)) • (![1, 0] : Fin 2 → ℂ)
  funext j
  fin_cases j <;> simp

/-- It has weight `1`. -/
theorem loopTop_mem_weightSpace : loopTop hħ ∈
    QuantumAffine.weightSpace CartanDatum.slTwo (qOf ħ) (LoopEval hħ 0) fun _ => 1 := by
  intro i
  obtain rfl := Subsingleton.elim i 0
  have e : QuantumAffine.qPow CartanDatum.slTwo (qOf ħ) 0 = qOf ħ := pow_one _
  have h1 : QuantumAffine.evalRep CartanDatum.slTwo (qOf ħ) (alphaOf 0) (qPow_ne hħ)
      (QuantumAffine.k CartanDatum.slTwo (qOf ħ) 1 0) =
        Matrix.diagonal ![(qOf ħ : ℂ), ((qOf ħ)⁻¹ : ℂˣ)] := by
    rw [QuantumAffine.evalRep, QuantumAffine.k, QuantumAffine.lift_mk, QuantumAffine.freeK,
      FreeAlgebra.lift_ι_apply]
    simp [QuantumAffine.evalGen, e]
  refine (evalEquiv hħ 0 0).symm.injective ?_
  rw [loopTop, evalEquiv_smul, h1, map_smul, LinearEquiv.symm_apply_apply, e, zpow_one]
  change Matrix.mulVec (Matrix.diagonal _) (![1, 0] : Fin 2 → ℂ) =
    (qOf ħ : ℂ) • (![1, 0] : Fin 2 → ℂ)
  funext j
  fin_cases j <;> simp

/-- **The R-matrix of the loop algebra is not constant** on two highest weight vectors. -/
theorem not_eventually_eq_const (hq : ‖(qOf ħ : ℂ)‖ ≠ 1)
    {R : ℂ → End ℂ (LoopEval hħ 0 ⊗[ℂ] LoopEval hħ 0)}
    (hR : QuantumAffine.IsCommutativeRMatrix CartanDatum.slTwo (qOf ħ) ħ 2 (fun _ _ => 1) R)
    {φ : Dual ℂ (LoopEval hħ 0 ⊗[ℂ] LoopEval hħ 0)} (hφ : φ (loopTop hħ ⊗ₜ loopTop hħ) ≠ 0)
    (a : ℂ) : ¬∀ᶠ ζ in 𝓝[≠] 0, φ (R ζ (loopTop hħ ⊗ₜ loopTop hħ)) = a := by
  intro h
  have h1 := QuantumAffine.coeff_eq_zero_of_eventually_hasSum
    (fun n => φ (QuantumAffine.formalRMatrixCoeff CartanDatum.slTwo (qOf ħ) _ _ hR.q_eq
      hR.isTCartanInverse (fun _ => 1) (fun _ => 1) n (loopTop hħ ⊗ₜ loopTop hħ)) -
        if n = 0 then a else 0)
    (by
      filter_upwards [h, hR.hasSum_expansion _ _ _ (loopTop_mem_weightSpace hħ) _
        (loopTop_mem_weightSpace hħ) φ] with ζ h₁ h₂
      rw [h₁] at h₂
      have h₃ := h₂.sub (hasSum_ite_eq 0 a)
      rw [sub_self] at h₃
      refine h₃.congr_fun fun n => ?_
      rcases n with _ | n <;> simp) 1
  have he : QuantumAffine.qPow CartanDatum.slTwo (qOf ħ) 0 = qOf ħ := pow_one _
  have hq1 : (qOf ħ : ℂ) - ((qOf ħ)⁻¹ : ℂˣ) ≠ 0 := he ▸ qPow_ne hħ
  have hq2 : (qOf ħ : ℂ) ^ 2 - ((qOf ħ : ℂ) ^ 2)⁻¹ ≠ 0 := fun e => hq <| by
    have h4 : (qOf ħ : ℂ) ^ 4 = 1 := by
      have := (qOf ħ).ne_zero
      field_simp at e
      linear_combination e
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) four_ne_zero).1
      (by rw [← norm_pow, h4, norm_one])
  have h2 : QuantumAffine.logRMatrixCoeff CartanDatum.slTwo (qOf ħ) (LoopEval hħ 0) (LoopEval hħ 0)
      2 (fun _ _ => 1) 1 (loopTop hħ ⊗ₜ loopTop hħ) =
        (-((qOf ħ : ℂ) - ((qOf ħ)⁻¹ : ℂˣ)) ^ 2 / ((qOf ħ : ℂ) ^ 2 - ((qOf ħ : ℂ) ^ 2)⁻¹)) •
          (loopTop hħ ⊗ₜ loopTop hħ) := by
    rw [QuantumAffine.logRMatrixCoeff, dif_neg one_ne_zero]
    simp only [Fin.sum_univ_one, LinearMap.neg_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
      Algebra.lsmul_coe, h_smul_loopTop, TensorProduct.smul_tmul_smul, smul_smul, ← neg_smul]
    congr 1
    have hα := (alphaOf 0).ne_zero
    have h0 := (qOf ħ).ne_zero
    rw [QuantumAffine.EvalRMatrix.sum_coeff_one fun r => (qOf ħ : ℂ) ^ (((1 : ℕ) : ℤ) * r), he]
    have i1 : qInt (qOf ħ) ((1 : ℕ) : ℤ) = 1 := by simp [qInt]
    have i2 : qInt (qOf ħ) (-((1 : ℕ) : ℤ)) = -1 := by simp [qInt]
    rw [i1, i2]
    simp only [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]
    generalize (alphaOf 0 : ℂ) = α at *
    generalize (qOf ħ : ℂ) = q at *
    simp only [Nat.cast_one, mul_zero, zpow_zero, one_mul, mul_one, Int.cast_one, Int.cast_neg,
      zpow_one, neg_neg, zpow_neg, inv_one]
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl, zpow_ofNat]
    field_simp
  simp only [one_ne_zero, if_false, sub_zero] at h1
  rw [QuantumAffine.formalRMatrixCoeff, LinearMap.smul_apply,
    QuantumAffine.EvalRMatrix.expCoeff_one, h2, smul_smul, map_smul, smul_eq_mul, mul_eq_zero,
    or_iff_left hφ] at h1
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (div_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 hq1)) hq2) h1

/-- **The quotient is not the R-matrix.** In the order `0, 2, 1` the index `0` precedes `1`.  But
for three evaluation modules the canonical solutions `F` and `G` for this order and for `1, 2, 0`,
in which `0` and `1` are exchanged, do not differ by the R-matrix on the factors `0` and `1`.  The
hypothesis `hg` says that the functor takes the evaluation module of the Yangian to that of the loop
algebra. -/
theorem not_ae_inverse_mul_eq_onFactors (him : ħ.im ≠ 0) {κ : Bool → Fin 1 → ℂ}
    (hg : IsGTLAction (q := qOf ħ) CartanDatum.slTwo ħ κ (evalEquiv hħ 0 0))
    {F G : (Fin 3 → ℂ) → End ℂ (⨂[ℂ] _ : Fin 3, Eval ħ 0)}
    {R : ℂ → End ℂ (LoopEval hħ 0 ⊗[ℂ] LoopEval hħ 0)}
    (hF : IsCanonicalQKZSolution CartanDatum.slTwo ħ 2 (fun _ _ => 1) (decide (0 < ħ.im))
      (Equiv.swap 1 2) F)
    (hG : IsCanonicalQKZSolution CartanDatum.slTwo ħ 2 (fun _ _ => 1) (decide (0 < ħ.im))
      (Equiv.swap 0 1 * Equiv.swap 1 2) G)
    (hR : QuantumAffine.IsCommutativeRMatrix CartanDatum.slTwo (qOf ħ) ħ 2 (fun _ _ => 1) R) :
    ¬∀ᵐ s, Ring.inverse (F s) * G s =
      onFactors (V := fun _ => Eval ħ 0) (zero_ne_one : (0 : Fin 3) ≠ 1)
        ((TensorProduct.congr (evalEquiv hħ 0 0) (evalEquiv hħ 0 0)).symm.conj
          (R (cycExp (s 0 - s 1)))) := by
  intro h
  have : FiniteDimensional ℂ (Eval ħ 0) := inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))
  have hr := hg.irrational
  have hc := QuantumAffine.EvalRMatrix.isTCartanInverse_slTwo
  have hpos : 0 < (stepShift ħ 2 (decide (0 < ħ.im))).im := by
    rcases lt_or_gt_of_ne him with h | h
    · simpa [stepShift, sgn, h.not_gt] using mul_neg_of_pos_of_neg two_pos h
    · simp [stepShift, sgn, h]
  obtain ⟨P, K, hb, hP⟩ := exists_isPoleBound_xiPoles (C := CartanDatum.slTwo)
    (ne_zero_of_irrational hr) (Eval ħ 0)
  have hPn : ∀ (_ : Bool) i, Complex.IsNonCongruent (P i : Set ℂ) := fun _ i =>
    isNonCongruent_mono (isNonCongruent_xiPoles (ne_zero_of_irrational hr) hg.nonCongruent i) (hP i)
  set E := TensorProduct.congr (evalEquiv hħ 0 0) (evalEquiv hħ 0 0)
  have hT := eventually_pairSol_mul_loop (V := Eval ħ 0) (W := Eval ħ 0) (P := fun _ => P) hr hb hb
    hPn hg hg hc hpos hR
  have hu : ∀ σ F, IsCanonicalQKZSolution CartanDatum.slTwo ħ 2 (fun _ _ => 1) (decide (0 < ħ.im)) σ
      F → ∀ᵐ s : Fin 3 → ℂ, IsUnit (F s : End ℂ (⨂[ℂ] _ : Fin 3, Eval ħ 0)) := fun σ F hF => by
    filter_upwards [ae_eq_of_isCanonicalQKZSolution hc hF
      (isCanonicalQKZSolution_permSolution hc him _ _),
      ae_isUnit_permSolution (C := CartanDatum.slTwo) (V := fun _ : Fin 3 => Eval ħ 0)
        (c := fun _ _ => 1) (σ := σ) hpos.ne'] with s h₁ h₂
    rwa [h₁]
  let c : Dual ℂ (Eval ħ 0) := LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0
  set ψ := (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map c c) ∘ₗ E.symm.toLinearMap
  have key : ∀ᵐ s : Fin 3 → ℂ, ψ (R (cycExp (s 0 - s 2)) (loopTop hħ ⊗ₜ loopTop hħ)) =
      ψ (R (cycExp (s 1 - s 2)) (loopTop hħ ⊗ₜ loopTop hħ)) := by
    filter_upwards [h, hu _ F hF, hu _ G hG, ae_mul_onFactors_eq (V := fun _ => Eval ħ 0) hc him
      (T := fun _ _ z => E.symm.conj (R (cycExp z))) (fun _ _ _ => hT) hF hG] with s h h₁ h₂ hs
    rw [← Ring.mul_inverse_cancel_left _ (G s) h₁, h] at h₂
    rw [← Ring.mul_inverse_cancel_left _ (G s) h₁, h] at hs
    exact apply_eq_of_onFactors_eq (v := topVector ħ 0) (c := c) rfl (h₂.mul_left_cancel hs)
  obtain ⟨a, ha⟩ := exists_eventually_eq_const
    (hR.meromorphic ψ (loopTop hħ ⊗ₜ loopTop hħ) 0 (Set.mem_univ 0)).eventually_continuousAt key
  refine not_eventually_eq_const hħ ?_ hR ?_ a ha
  · simp [Complex.norm_exp, Real.exp_eq_one_iff, Real.pi_ne_zero, him]
  · change (1 : ℂ) * 1 ≠ 0
    simp

end Example

end FurtherNotions.AbelianQKZ
