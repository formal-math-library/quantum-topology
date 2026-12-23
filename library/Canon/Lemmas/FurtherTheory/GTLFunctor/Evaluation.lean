/-
The loop operators of Gautam and Toledano Laredo on the evaluation modules of sl(2).
-/
import Canon.Lemmas.Analysis.RationalSeriesGeometric
import Canon.Lemmas.QuantumGroup.Yangian.EvalSlTwo
import Canon.Lemmas.SpecialFunctions.RegularisedProduct
import Canon.QuantumGroup.Yangian.GautamToledanoLaredo
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.IntegerCompl

/-!
# Values of the loop operators on evaluation modules

Where the quantum loop algebra acts on the evaluation module at `a` of the Yangian of `𝔰𝔩₂` by the
formulas of Gautam and Toledano Laredo, `X^±_k` is `c^± exp(2πika) / Γ(ħ)` times a matrix unit.

## Main results

* `FurtherTheory.GTLFunctor.eventually_residue_eval`: the contour integrals.
* `FurtherTheory.GTLFunctor.symm_x_smul_eval`: the operators `X^±_k`.
-/

noncomputable section

namespace FurtherTheory.GTLFunctor

open QuantumGroup QuantumGroup.Yangian YangianEvalSlTwo RegularisedProduct

variable {h a : ℂ}

/-- A product of shifted fields `ξ(u)` after `x^±(u)` on the evaluation module. -/
theorem shiftedProduct_xField_eval (s : Bool) {z : ℂ} (hza : z ≠ a)
    (hw : ∀ n : ℕ, sgn s * (z - a) + n + 1 ≠ 0) (N : ℕ) (v : Eval h a) :
    shiftedProduct CartanDatum.slTwo h (Eval h a) 0 z (sgn s) N
        (xField CartanDatum.slTwo h (Eval h a) s 0 z v) =
      ((∏ n ∈ Finset.range N, (sgn s * (z - a) + h + n + 1) / (sgn s * (z - a) + n + 1)) *
        (h / (z - a))) • unitOp h a s v := by
  have hs : sgn s * sgn s = 1 := by cases s <;> simp [sgn]
  have hx : xField CartanDatum.slTwo h (Eval h a) s 0 z = (h / (z - a)) • unitOp h a s := by
    rw [xField, show xOp CartanDatum.slTwo h (Eval h a) s 0 = _ from funext fun r => xOp_eval s r,
      RationalSeries.value_pow_smul a _ hza, smul_smul, div_eq_mul_inv]
  have hH : evalEnd h a !![1, 0; 0, -1] * unitOp h a s = sgn s • unitOp h a s := by
    rw [← map_mul, ← map_smul]
    refine congrArg (evalEnd h a) ?_
    cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [sgn]
  have hξ (n : ℕ) : xiField CartanDatum.slTwo h (Eval h a) 0 (z + sgn s * (n + 1)) *
      unitOp h a s = ((sgn s * (z - a) + h + n + 1) / (sgn s * (z - a) + n + 1)) •
        unitOp h a s := by
    have e : z + sgn s * (n + 1) - a = sgn s * (sgn s * (z - a) + n + 1) := by
      linear_combination (a - z) * hs
    have hn : z + sgn s * (n + 1) ≠ a := by
      rw [← sub_ne_zero, e]
      exact mul_ne_zero (left_ne_zero_of_mul_eq_one hs) (hw n)
    rw [xiField, show xiOp CartanDatum.slTwo h (Eval h a) 0 = _ from funext fun r => xiOp_eval r,
      RationalSeries.value_pow_smul a _ hn, add_mul, one_mul, smul_mul_assoc, smul_mul_assoc, hH,
      smul_smul, smul_smul, e]
    nth_rw 1 [← one_smul ℂ (unitOp h a s)]
    rw [← add_smul]
    have := hw n
    have h0 := left_ne_zero_of_mul_eq_one hs
    congr 1
    field_simp
    ring
  have hP : shiftedProduct CartanDatum.slTwo h (Eval h a) 0 z (sgn s) N * unitOp h a s =
      (∏ n ∈ Finset.range N, (sgn s * (z - a) + h + n + 1) / (sgn s * (z - a) + n + 1)) •
        unitOp h a s := by
    unfold shiftedProduct
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, mul_assoc, hξ, mul_smul_comm, ih, smul_smul, Finset.prod_range_succ,
        mul_comm]
  rw [hx, LinearMap.smul_apply, map_smul, mul_comm, mul_smul, ← Module.End.mul_apply, hP,
    LinearMap.smul_apply]

/-- Near `a` the coefficients of `g^±(u) x^±(u)` have a simple pole. -/
theorem gxCoeff_eval (s : Bool) (m : ℂ) (φ : Module.Dual ℂ (Eval h a)) (v : Eval h a)
    (hm : unitOp h a s v = 0 ∨ m = -sgn s) {z : ℂ} (hza : z ≠ a)
    (hw : ∀ n : ℕ, sgn s * (z - a) + n + 1 ≠ 0)
    (hwh : ∀ n : ℕ, sgn s * (z - a) + h + n + 1 ≠ 0) :
    gxCoeff CartanDatum.slTwo h s 0 m φ v z =
      Complex.Gamma (1 + sgn s * (z - a)) / Complex.Gamma (1 + sgn s * (z - a) + h) *
        (h / (z - a) * φ (unitOp h a s v)) := by
  refine Filter.Tendsto.limUnder_eq ?_
  simp only [shiftedProduct_xField_eval s hza hw, map_smul, smul_eq_mul]
  rcases hm with hm | rfl
  · simp [hm]
  refine ((tendsto_regularisedProduct _ h hw hwh).mul_const _).congr fun N => ?_
  have hs : sgn s * (-sgn s + 2 * sgn s) = 1 := by cases s <;> norm_num [sgn]
  rw [show sgn s * (h * (CartanDatum.slTwo.d 0 : ℂ) * (-sgn s + 2 * sgn s)) = h by
    rw [show CartanDatum.slTwo.d 0 = 1 from rfl, Nat.cast_one]
    linear_combination h * hs]
  ring

/-- **The contour integrals on the evaluation module.** -/
theorem eventually_residue_eval (hh : ∀ n : ℤ, h ≠ n) (s : Bool) (k : ℤ) {m : ℂ} {v : Eval h a}
    (hm : unitOp h a s v = 0 ∨ m = -sgn s) (φ : Module.Dual ℂ (Eval h a)) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∑ᶠ p ∈ RationalSeries.poles (xOp CartanDatum.slTwo h (Eval h a) s 0),
          (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(p, ε),
            Complex.exp (2 * Real.pi * Complex.I * k * z) *
              gxCoeff CartanDatum.slTwo h s 0 m φ v z =
        Complex.exp (2 * Real.pi * Complex.I * k * a) / Complex.Gamma h * φ (unitOp h a s v) := by
  have h0 : h ≠ 0 := by simpa using hh 0
  have hs : ‖sgn s‖ = 1 := by cases s <;> simp [sgn]
  obtain ⟨δ, hδ, hδh⟩ := Metric.isOpen_iff.1 Complex.isOpen_compl_range_intCast h
    fun ⟨n, hn⟩ => hh n hn.symm
  have hne (z : ℂ) (hz : ‖z - a‖ < min δ 1) (n : ℕ) :
      sgn s * (z - a) + n + 1 ≠ 0 ∧ sgn s * (z - a) + h + n + 1 ≠ 0 := by
    have hw : ‖sgn s * (z - a)‖ < min δ 1 := by rwa [norm_mul, hs, one_mul]
    constructor <;> intro e
    · have h2 : sgn s * (z - a) = -((n + 1 : ℕ) : ℂ) := by push_cast; linear_combination e
      rw [h2, norm_neg, Complex.norm_natCast] at hw
      have h3 : n + 1 < 1 := by exact_mod_cast hw.trans_le (min_le_right δ 1)
      lia
    · have hb : sgn s * (z - a) + h ∈ Metric.ball h δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
        exact hw.trans_le (min_le_left δ 1)
      exact hδh hb ⟨-((n : ℤ) + 1), by push_cast; linear_combination -e⟩
  have hd : DifferentiableOn ℂ (fun z => Complex.exp (2 * Real.pi * Complex.I * k * z) *
      (Complex.Gamma (1 + sgn s * (z - a)) * (Complex.Gamma (1 + sgn s * (z - a) + h))⁻¹) *
      (h * φ (unitOp h a s v))) (Metric.ball a (min δ 1)) := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have g₁ : DifferentiableAt ℂ (fun z => Complex.Gamma (1 + sgn s * (z - a))) z :=
      (Complex.differentiableAt_Gamma _ fun n e => (hne z hz n).1
        (by linear_combination e)).comp z (by fun_prop)
    have g₂ : DifferentiableAt ℂ (fun z => (Complex.Gamma (1 + sgn s * (z - a) + h))⁻¹) z :=
      (Complex.differentiable_one_div_Gamma _).comp z
        (by fun_prop : DifferentiableAt ℂ (fun z => 1 + sgn s * (z - a) + h) z)
    exact (((by fun_prop : DifferentiableAt ℂ
      (fun z => Complex.exp (2 * Real.pi * Complex.I * k * z)) z).mul (g₁.mul g₂)).mul_const
        _).differentiableWithinAt
  have hp : RationalSeries.poles (xOp CartanDatum.slTwo h (Eval h a) s 0) = {a} := by
    rw [show xOp CartanDatum.slTwo h (Eval h a) s 0 = _ from funext fun r => xOp_eval s r]
    cases s
    · exact RationalSeries.poles_pow_smul a (evalEnd_ne_zero 1 0 (by simp))
    · exact RationalSeries.poles_pow_smul a (evalEnd_ne_zero 0 1 (by simp))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with ε hε
  have hc := (hd.mono (Metric.closedBall_subset_ball hε.2)).circleIntegral_sub_inv_smul
    (Metric.mem_ball_self hε.1)
  simp only [sub_self, mul_zero, add_zero, smul_eq_mul, Complex.Gamma_one, one_mul,
    add_comm (1 : ℂ) h, Complex.Gamma_add_one h h0] at hc
  rw [hp, finsum_mem_singleton, circleIntegral.integral_congr (g := fun z => (z - a)⁻¹ *
    (Complex.exp (2 * Real.pi * Complex.I * k * z) *
      (Complex.Gamma (1 + sgn s * (z - a)) * (Complex.Gamma (1 + sgn s * (z - a) + h))⁻¹) *
      (h * φ (unitOp h a s v)))) hε.1.le fun z hz => ?_, hc]
  · have := Complex.two_pi_I_ne_zero
    have hΓ : Complex.Gamma h ≠ 0 := Complex.Gamma_ne_zero fun n e => hh (-n) (by simp [e])
    field_simp
  · rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hza : z ≠ a := sub_ne_zero.1 (norm_ne_zero_iff.1 (hz ▸ hε.1.ne'))
    have := hne z (hz ▸ hε.2)
    simp only [gxCoeff_eval s m φ v hm hza (fun n => (this n).1) fun n => (this n).2,
      div_eq_mul_inv]
    ring

/-- **The operators `X^±_k` on the evaluation module at `a`** are `c^± exp(2πika) / Γ(ħ)` times a
matrix unit. -/
theorem symm_x_smul_eval {q : ℂˣ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module (QuantumAffine CartanDatum.slTwo q) W] {c : Bool → Fin 1 → ℂ} {e : Eval h a ≃ₗ[ℂ] W}
    (he : IsGTLAction (q := q) CartanDatum.slTwo h c e) (s : Bool) (k : ℤ) (v : Eval h a) :
    e.symm (QuantumAffine.x CartanDatum.slTwo q (if s then 1 else -1) 0 k • e v) =
      (c s 0 / Complex.Gamma h * Complex.exp (2 * Real.pi * Complex.I * k * a)) •
        unitOp h a s v := by
  have hh (n : ℤ) : h ≠ n := by simpa using he.irrational n
  have := IsScalarTower.of_algebraMap_smul he.algebraMap_smul
  let X : QuantumAffine CartanDatum.slTwo q := QuantumAffine.x _ _ (if s then 1 else -1) 0 k
  refine LinearMap.congr_fun (f := e.symm.toLinearMap ∘ₗ Algebra.lsmul ℂ ℂ W X ∘ₗ e.toLinearMap)
    (g := (c s 0 / Complex.Gamma h * Complex.exp (2 * Real.pi * Complex.I * k * a)) •
      unitOp h a s) ((evalBasis h a).ext fun j => ?_) v
  have hj : (evalBasis h a j : Fin 2 → ℂ) = Pi.single j 1 := Pi.basisFun_apply ℂ (Fin 2) j
  have hv : xi CartanDatum.slTwo h 0 0 • evalBasis h a j =
      ((CartanDatum.slTwo.d 0 : ℂ) * (![1, -1] : Fin 2 → ℂ) j) • evalBasis h a j := by
    refine (xiOp_eval_apply 0 _).trans (funext fun i => ?_)
    rw [hj, show CartanDatum.slTwo.d 0 = 1 from rfl]
    change _ = ((1 : ℕ) * (![1, -1] : Fin 2 → ℂ) j) * (Pi.single j 1 : Fin 2 → ℂ) i
    fin_cases i <;> fin_cases j <;> simp
  have hm := unitOp_eq_zero_or_eigenvalue s _ _ (hv.trans (by
    rw [show CartanDatum.slTwo.d 0 = 1 from rfl, Nat.cast_one, one_mul]))
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
  obtain ⟨ε, h₁, h₂⟩ := ((he.apply_x s 0 k _ _ hv φ).and
    (eventually_residue_eval hh s k hm φ)).exists
  rw [h₂] at h₁
  rw [map_sub, sub_eq_zero]
  refine h₁.trans ?_
  rw [LinearMap.smul_apply, map_smul, smul_eq_mul]
  ring

end FurtherTheory.GTLFunctor

end
