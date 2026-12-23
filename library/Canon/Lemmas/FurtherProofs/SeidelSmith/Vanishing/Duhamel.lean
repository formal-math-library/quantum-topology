/-
Bounded solutions of linear equations on the half line.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Bounded solutions of linear equations on the half line

The equation `w' = a w + h` with a bounded right side has on the half line one bounded solution
with a given start when `a < 0`, and one bounded solution when `0 < a`.  So a linear equation whose
eigenvalues are not zero is solved by a bounded operator on bounded functions.

## Main definitions

* `FurtherProofs.SeidelSmith.duhamel`: the solution for one eigenvalue.
* `FurtherProofs.SeidelSmith.duhamelOp`: the operator.

## Main results

* `FurtherProofs.SeidelSmith.eq_duhamel`: bounded solutions are of this form.
-/

open Set MeasureTheory Filter
open scoped BoundedContinuousFunction Topology

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The solution of `w' = a w + h` that starts at zero for `a ≤ 0` and is bounded for `0 < a`. -/
def duhamel (a : ℝ) (h : ℝ → E) (t : ℝ) : E :=
  Real.exp (a * t) • ((∫ r in (0 : ℝ)..t, Real.exp (-a * r) • h r) -
    if 0 < a then ∫ r in Ioi (0 : ℝ), Real.exp (-a * r) • h r else 0)

/-- A solution of the homogeneous equation. -/
theorem hasDerivAt_exp_smul (a : ℝ) (c : E) (t : ℝ) :
    HasDerivAt (fun t => Real.exp (a * t) • c) (a • Real.exp (a * t) • c) t := by
  have h1 : HasDerivAt (fun t => Real.exp (a * t)) (Real.exp (a * t) * a) t := by
    simpa using ((hasDerivAt_id t).const_mul a).exp
  simpa [smul_smul, mul_comm] using h1.smul_const c

/-- The weighted right side is integrable on the future when `0 < a`. -/
theorem integrableOn_exp_smul {a : ℝ} (ha : 0 < a) {h : ℝ → E} (hh : Continuous h) {C : ℝ}
    (hC : ∀ r, ‖h r‖ ≤ C) (s : ℝ) :
    IntegrableOn (fun r => Real.exp (-a * r) • h r) (Ioi s) :=
  ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 ha) s).mul_const C).mono'
    (by fun_prop) (Eventually.of_forall fun r => by
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact mul_le_mul_of_nonneg_left (hC r) (Real.exp_pos _).le)

variable [CompleteSpace E]

/-- It solves the equation. -/
theorem hasDerivAt_duhamel (a : ℝ) {h : ℝ → E} (hh : Continuous h) (t : ℝ) :
    HasDerivAt (duhamel a h) (a • duhamel a h t + h t) t := by
  have hc : Continuous fun r => Real.exp (-a * r) • h r := by fun_prop
  have h1 : HasDerivAt (fun t => Real.exp (a * t)) (Real.exp (a * t) * a) t := by
    simpa using ((hasDerivAt_id t).const_mul a).exp
  have h2 := h1.smul ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.sub_const
    (if 0 < a then ∫ r in Ioi (0 : ℝ), Real.exp (-a * r) • h r else 0))
  refine h2.congr_deriv ?_
  unfold duhamel
  rw [smul_smul, smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul,
    mul_comm (Real.exp _), add_comm]

omit [CompleteSpace E] in
/-- It is bounded on the half line. -/
theorem norm_duhamel_le {a : ℝ} (ha : a ≠ 0) {h : ℝ → E} (hh : Continuous h) {C : ℝ}
    (hC : ∀ r, ‖h r‖ ≤ C) {t : ℝ} (ht : 0 ≤ t) : ‖duhamel a h t‖ ≤ C / |a| := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hb : ∀ r, ‖Real.exp (-a * r) • h r‖ ≤ Real.exp (-a * r) * C := fun r => by
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (hC r) (Real.exp_pos _).le
  unfold duhamel
  rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
  rcases ha.lt_or_gt with ha | ha
  · rw [if_neg ha.not_gt, sub_zero, abs_of_neg ha]
    have h1 : ∫ r in (0 : ℝ)..t, Real.exp (-a * r) * C =
        (Real.exp (-a * t) - 1) / -a * C := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (f := fun r => Real.exp (-a * r) * C / -a) (f' := fun r => Real.exp (-a * r) * C)
        (fun r _ => by
          have := (((hasDerivAt_id' r).const_mul (-a)).exp.mul_const C).div_const (-a)
          refine this.congr_deriv ?_
          field_simp)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [this]
      simp
      ring
    have h2 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht
      (Eventually.of_forall fun r _ => hb r) (Continuous.intervalIntegrable (by fun_prop) 0 t)
    refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans ?_
    rw [h1]
    have h3 : Real.exp (a * t) * Real.exp (-a * t) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [le_div_iff₀ (neg_pos.2 ha)]
    have h4 : Real.exp (a * t) * ((Real.exp (-a * t) - 1) / -a * C) * -a =
        (1 - Real.exp (a * t)) * C := by
      have h5 : (Real.exp (-a * t) - 1) / -a * C * -a = (Real.exp (-a * t) - 1) * C := by
        field_simp
      linear_combination Real.exp (a * t) * h5 + C * h3
    rw [h4]
    exact mul_le_of_le_one_left hC0 (by linarith [Real.exp_pos (a * t)])
  · have h1 := integrableOn_exp_smul ha hh hC
    rw [if_pos ha, abs_of_pos ha, ← intervalIntegral.integral_Ioi_sub_Ioi (h1 0) ht,
      sub_sub_cancel_left, norm_neg]
    have h2 := norm_integral_le_of_norm_le
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 ha) t).mul_const C)
      (Eventually.of_forall fun r => hb r)
    refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq ?_
    rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.2 ha)]
    have h3 : Real.exp (a * t) * Real.exp (-a * t) = 1 := by
      rw [← Real.exp_add]
      simp
    linear_combination C / a * h3

/-- **Bounded solutions are of this form.** -/
theorem eq_duhamel {a : ℝ} {h w : ℝ → E} (hh : Continuous h) {C : ℝ}
    (hC : ∀ r, ‖h r‖ ≤ C) {C' : ℝ} (hw : ∀ t, 0 ≤ t → ‖w t‖ ≤ C') (hwc : ContinuousOn w (Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt w (a • w t + h t) t) {t : ℝ} (ht : 0 ≤ t) :
    w t = (if 0 < a then 0 else Real.exp (a * t) • w 0) + duhamel a h t := by
  have key : ∀ {t}, 0 ≤ t →
      Real.exp (-a * t) • w t = w 0 + ∫ r in (0 : ℝ)..t, Real.exp (-a * r) • h r := fun {t} ht => by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (f := fun t => Real.exp (-a * t) • w t) (f' := fun r => Real.exp (-a * r) • h r)
      (ContinuousOn.smul (by fun_prop) (hwc.mono Icc_subset_Ici_self)) (fun r hr => by
        have h1 := ((hasDerivAt_id' r).const_mul (-a)).exp.smul (hd r hr.1)
        refine h1.congr_deriv ?_
        rw [smul_add, smul_smul]
        module)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [this]
    simp
  have h3 : ∀ t, Real.exp (a * t) * Real.exp (-a * t) = 1 := fun t => by
    rw [← Real.exp_add]
    simp
  have h4 : w t = Real.exp (a * t) • (w 0 + ∫ r in (0 : ℝ)..t, Real.exp (-a * r) • h r) := by
    rw [← key ht, smul_smul, h3, one_smul]
  rw [h4, duhamel]
  split_ifs with ha
  · suffices w 0 = -∫ r in Ioi (0 : ℝ), Real.exp (-a * r) • h r by
      rw [this, zero_add, neg_add_eq_sub]
    have h5 := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_exp_smul ha hh hC 0) tendsto_id
    have h6 : Tendsto (fun t => Real.exp (-a * t) • w t) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h7 : Tendsto (fun t => Real.exp (-a * t) * C') atTop (𝓝 0) := by
        have := (Real.tendsto_exp_atBot.comp
          ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.2 ha)).2 tendsto_id)).mul_const C'
        simpa using this
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h7
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact mul_le_mul_of_nonneg_left (hw t ht) (Real.exp_pos _).le
    have h8 := h6.congr' ((eventually_ge_atTop 0).mono fun t ht => key ht)
    exact eq_neg_of_add_eq_zero_left (tendsto_nhds_unique (h5.const_add (w 0)) h8)
  · rw [smul_add, sub_zero]

omit [CompleteSpace E] in
/-- It is additive in the right side. -/
theorem duhamel_add {a : ℝ} {h h' : ℝ → E} (hh : Continuous h) (hh' : Continuous h') {C C' : ℝ}
    (hC : ∀ r, ‖h r‖ ≤ C) (hC' : ∀ r, ‖h' r‖ ≤ C') (t : ℝ) :
    duhamel a (h + h') t = duhamel a h t + duhamel a h' t := by
  unfold duhamel
  simp only [Pi.add_apply, smul_add]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ← smul_add]
  congr 1
  split_ifs with ha
  · rw [integral_add (integrableOn_exp_smul ha hh hC 0) (integrableOn_exp_smul ha hh' hC' 0)]
    abel
  · abel

omit [CompleteSpace E] in
/-- It is homogeneous in the right side. -/
theorem duhamel_smul (a c : ℝ) (h : ℝ → E) (t : ℝ) :
    duhamel a (c • h) t = c • duhamel a h t := by
  unfold duhamel
  simp only [Pi.smul_apply, smul_comm _ c]
  rw [intervalIntegral.integral_smul, integral_smul]
  split_ifs <;> simp only [smul_sub, smul_zero, smul_comm c]

variable {ι : Type*} [Fintype ι] {a : ι → ℝ} {c : ℝ}

/-- **Bounded solutions of a linear equation** with eigenvalues `a i` of absolute value at least `c`
on the half line, as a bounded operator; the solutions are constant on the other half line. -/
def duhamelOp (hc : 0 < c) (ha : ∀ i, c ≤ |a i|) :
    (ℝ →ᵇ ι → ℝ) →L[ℝ] ℝ →ᵇ ι → ℝ :=
  have hb : ∀ (h : ℝ →ᵇ ι → ℝ) (t : ℝ),
      ‖fun i => duhamel (a i) (fun r => h r i) (max t 0)‖ ≤ c⁻¹ * ‖h‖ := fun h t => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hi : Continuous fun r => h r i := (continuous_apply i).comp h.continuous
    refine (norm_duhamel_le (abs_pos.1 (hc.trans_le (ha i))) hi
      (fun r => (norm_le_pi_norm (h r) i).trans (h.norm_coe_le_norm r)) (le_max_right t 0)).trans ?_
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg h) hc (ha i)
  LinearMap.mkContinuous
    { toFun := fun h => .ofNormedAddCommGroup
        (fun t i => duhamel (a i) (fun r => h r i) (max t 0))
        (continuous_pi fun i => by
          have hi : Continuous fun r => h r i := (continuous_apply i).comp h.continuous
          exact (continuous_iff_continuousAt.2 fun t =>
            (hasDerivAt_duhamel (a i) hi t).continuousAt).comp (continuous_id.max continuous_const))
        _ (hb h)
      map_add' := fun h h' => by
        ext t i
        have hi : ∀ h : ℝ →ᵇ ι → ℝ, Continuous fun r => h r i := fun h =>
          (continuous_apply i).comp h.continuous
        exact duhamel_add (hi h) (hi h')
          (fun r => (norm_le_pi_norm (h r) i).trans (h.norm_coe_le_norm r))
          (fun r => (norm_le_pi_norm (h' r) i).trans (h'.norm_coe_le_norm r)) _
      map_smul' := fun x h => by
        ext t i
        exact duhamel_smul (a i) x (fun r => h r i) _ }
    c⁻¹ fun h => (BoundedContinuousFunction.norm_le (by positivity)).2 (hb h)

/-- The values of the operator. -/
theorem duhamelOp_apply (hc : 0 < c) (ha : ∀ i, c ≤ |a i|) (h : ℝ →ᵇ ι → ℝ) (t : ℝ) (i : ι) :
    duhamelOp hc ha h t i = duhamel (a i) (fun r => h r i) (max t 0) := rfl

end FurtherProofs.SeidelSmith

end
