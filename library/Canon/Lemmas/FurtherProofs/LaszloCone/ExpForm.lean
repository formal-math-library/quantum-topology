/-
The logarithmic derivatives of the exponential and a two-form that corrects them.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The derivative of the exponential and a two-form

In a Banach algebra the two logarithmic derivatives of the exponential are integrals of conjugates
by exponentials.  Against a trace `τ` their sum is twice the identity plus an explicit invariant
two-form, read along the conjugations.

## Main definitions and results

* `LaszloCone.expForm`: the two-form.
* `LaszloCone.fderiv_exp_mul`, `LaszloCone.mul_fderiv_exp`: the logarithmic derivatives.
* `LaszloCone.trace_fderiv_exp`: their sum against a trace.
-/

open MeasureTheory Set NormedSpace Filter
open scoped ContDiff Topology

noncomputable section

namespace LaszloCone

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The conjugate of an element by the exponential of a multiple of another one. -/
def expConj (m : 𝔸) (u : ℝ) (X : 𝔸) : 𝔸 := exp (u • m) * X * exp (-(u • m))

/-- The two-form at `m` on an algebra with a trace `τ`: the integral over `[0, 1]` of `1 - u` times
the pairing of one vector with the difference of the conjugates of the other by `exp (± u m)`. -/
def expForm (τ : 𝔸 →L[ℝ] ℝ) (m μ ν : 𝔸) : ℝ :=
  ∫ u in (0 : ℝ)..1, (1 - u) * τ ((expConj m u μ - expConj m (-u) μ) * ν)

/-- Conjugation by `1`. -/
@[simp] theorem expConj_zero (m X : 𝔸) : expConj m 0 X = X := by simp [expConj]

/-- The two-form vanishes at zero. -/
@[simp] theorem expForm_zero (τ : 𝔸 →L[ℝ] ℝ) (μ ν : 𝔸) : expForm τ 0 μ ν = 0 := by
  simp [expForm, expConj]

/-- The two-form is odd in the first vector. -/
theorem expForm_neg_left (τ : 𝔸 →L[ℝ] ℝ) (m μ ν : 𝔸) : expForm τ m (-μ) ν = -expForm τ m μ ν := by
  rw [expForm, expForm, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [expConj, mul_neg, neg_mul, sub_mul, map_sub, map_neg]
  ring

variable [CompleteSpace 𝔸]

/-- The exponential is smooth. -/
theorem contDiff_exp : ContDiff ℝ ∞ (exp : 𝔸 → 𝔸) :=
  contDiff_iff_contDiffAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt

/-- The conjugates depend smoothly on everything. -/
theorem contDiff_expConj : ContDiff ℝ ∞ fun p : 𝔸 × ℝ × 𝔸 => expConj p.1 p.2.1 p.2.2 := by
  have h : ContDiff ℝ ∞ fun p : 𝔸 × ℝ × 𝔸 => p.2.1 • p.1 :=
    (contDiff_fst.comp contDiff_snd).smul contDiff_fst
  exact ((contDiff_exp.comp h).mul (contDiff_snd.comp contDiff_snd)).mul (contDiff_exp.comp h.neg)

/-- The conjugates depend continuously on the parameter. -/
theorem continuous_expConj (m X : 𝔸) : Continuous fun u => expConj m u X :=
  contDiff_expConj.continuous.comp (f := fun u : ℝ => (m, u, X)) (by fun_prop)

/-- The inverse of an exponential. -/
theorem exp_mul_exp_neg (x : 𝔸) : exp x * exp (-x) = 1 := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [← exp_add_of_commute (Commute.neg_right rfl), add_neg_cancel, exp_zero]

/-- The inverse of an exponential. -/
theorem exp_neg_mul_exp' (x : 𝔸) : exp (-x) * exp x = 1 := by
  have h := exp_mul_exp_neg (-x)
  rwa [neg_neg] at h

/-- The derivative of the conjugates in the parameter. -/
theorem hasDerivAt_expConj (m X : 𝔸) (u : ℝ) :
    HasDerivAt (fun u => expConj m u X) (expConj m u (m * X - X * m)) u := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) m u
  have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-m) u
  simp only [smul_neg] at h2
  refine ((h1.mul_const X).mul h2).congr_deriv ?_
  simp only [expConj, mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]
  abel

/-- **Duhamel's formula.** -/
theorem exp_mul_exp_neg_sub (a b : 𝔸) : exp b * exp (-a) - 1 =
    ∫ s in (0 : ℝ)..1, exp (s • b) * (b - a) * exp (-(s • a)) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => exp (u • b) * exp (-(u • a)))
      (exp (s • b) * (b - a) * exp (-(s • a))) s := fun s _ => by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) b s
    have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-a) s
    simp only [smul_neg] at h2
    refine (h1.mul h2).congr_deriv ?_
    simp only [mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]
    abel
  have hc : Continuous fun s : ℝ => exp (s • b) * (b - a) * exp (-(s • a)) := by
    have := (contDiff_exp (𝔸 := 𝔸)).continuous
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]
  simp

/-- **The right logarithmic derivative of the exponential.** -/
theorem fderiv_exp_mul (m ν : 𝔸) :
    fderiv ℝ exp m ν * exp (-m) = ∫ u in (0 : ℝ)..1, expConj m u ν := by
  have h1 : HasDerivAt (fun ε : ℝ => exp (m + ε • ν) * exp (-m))
      (fderiv ℝ exp m ν * exp (-m)) 0 := by
    have h2 : HasDerivAt (fun ε : ℝ => m + ε • ν) ν 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add m
    exact (HasFDerivAt.comp_hasDerivAt (f := fun ε : ℝ => m + ε • ν) 0
      (by simpa using ((contDiff_exp (𝔸 := 𝔸)).differentiable (by simp) m).hasFDerivAt)
      h2).mul_const _
  refine h1.unique ?_
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hexp := (contDiff_exp (𝔸 := 𝔸)).continuous
  have hc : Continuous fun ε : ℝ =>
      ∫ s in (0 : ℝ)..1, exp (s • (m + ε • ν)) * ν * exp (-(s • m)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by simp only [Function.uncurry_def]; fun_prop) 0 1
  have h0 := hc.tendsto 0
  simp only [zero_smul, add_zero] at h0
  refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := by simpa using hε
  rw [zero_add, zero_smul, add_zero, exp_mul_exp_neg, exp_mul_exp_neg_sub, add_sub_cancel_left,
    ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp [smul_smul, hε0]

/-- **The left logarithmic derivative of the exponential.** -/
theorem mul_fderiv_exp (m ν : 𝔸) :
    exp (-m) * fderiv ℝ exp m ν = ∫ u in (0 : ℝ)..1, expConj m (-u) ν := by
  have h1 : exp (-m) * fderiv ℝ exp m ν = exp (-m) * (fderiv ℝ exp m ν * exp (-m)) * exp m := by
    rw [mul_assoc, mul_assoc, exp_neg_mul_exp', mul_one]
  have h2 : ∀ u : ℝ, exp (-m) * expConj m (1 - u) ν * exp m = expConj m (-u) ν := fun u => by
    let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
    have hc : ∀ a b : ℝ, exp (a • m) * exp (b • m) = exp ((a + b) • m) := fun a b => by
      rw [← exp_add_of_commute (((Commute.refl m).smul_left a).smul_right b), add_smul]
    have e1 := hc (-1) (1 - u)
    have e2 := hc (-(1 - u)) 1
    rw [show (-1 : ℝ) + (1 - u) = -u by ring, neg_smul, one_smul] at e1
    rw [show -(1 - u) + (1 : ℝ) = u by ring, neg_smul, one_smul] at e2
    simp only [expConj]
    rw [← mul_assoc, ← mul_assoc, e1, mul_assoc, e2, neg_smul, neg_neg]
  have h3 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun u => exp (-m) * expConj m u ν * exp m) (1 : ℝ)
  rw [sub_self, sub_zero] at h3
  simp only [h2] at h3
  have hi : IntervalIntegrable (fun u => expConj m u ν) volume 0 1 :=
    (continuous_expConj m ν).intervalIntegrable 0 1
  rw [h1, fderiv_exp_mul, h3]
  exact ((((ContinuousLinearMap.mul ℝ 𝔸).flip (exp m)).comp
    (ContinuousLinearMap.mul ℝ 𝔸 (exp (-m)))).intervalIntegral_comp_comm hi).symm

variable {τ : 𝔸 →L[ℝ] ℝ} (hτ : ∀ a b, τ (a * b) = τ (b * a))

include hτ in
omit [CompleteSpace 𝔸] in
/-- A conjugation moves to the other factor under a trace. -/
theorem trace_expConj_mul (m X Y : 𝔸) (u : ℝ) :
    τ (expConj m u X * Y) = τ (expConj m (-u) Y * X) := by
  have h1 : expConj m u X * Y = exp (u • m) * (X * (exp (-(u • m)) * Y)) := by
    simp only [expConj, mul_assoc]
  have h2 : X * (exp (-(u • m)) * Y) * exp (u • m) = X * expConj m (-u) Y := by
    simp only [expConj, neg_smul, neg_neg, mul_assoc]
  rw [h1, hτ, h2, hτ]

include hτ in
omit [CompleteSpace 𝔸] in
/-- The two-form is alternating. -/
theorem expForm_swap (m μ ν : 𝔸) : expForm τ m ν μ = -expForm τ m μ ν := by
  rw [expForm, expForm, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have h1 := trace_expConj_mul hτ m μ ν u
  have h2 := trace_expConj_mul hτ m μ ν (-u)
  rw [neg_neg] at h2
  simp only [sub_mul, map_sub, h1, h2]
  ring

/-- The integrand of the two-form is smooth. -/
theorem contDiff_expForm_integrand (τ : 𝔸 →L[ℝ] ℝ) : ContDiff ℝ ∞ fun z : (𝔸 × 𝔸 × 𝔸) × ℝ =>
    (1 - z.2) * τ ((expConj z.1.1 z.2 z.1.2.1 - expConj z.1.1 (-z.2) z.1.2.1) * z.1.2.2) := by
  have h : ∀ f : (𝔸 × 𝔸 × 𝔸) × ℝ → ℝ, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun z : (𝔸 × 𝔸 × 𝔸) × ℝ => expConj z.1.1 (f z) z.1.2.1 := fun f hf =>
    contDiff_expConj.comp (f := fun z : (𝔸 × 𝔸 × 𝔸) × ℝ => (z.1.1, f z, z.1.2.1))
      ((contDiff_fst.comp contDiff_fst).prodMk
        (hf.prodMk (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))))
  exact (contDiff_const.sub contDiff_snd).mul (τ.contDiff.comp
    (((h _ contDiff_snd).sub (h _ contDiff_snd.neg)).mul
      (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))

/-- The two-form is smooth in the point and the vectors. -/
theorem contDiff_expForm (τ : 𝔸 →L[ℝ] ℝ) :
    ContDiff ℝ ∞ fun z : 𝔸 × 𝔸 × 𝔸 => expForm τ z.1 z.2.1 z.2.2 :=
  contDiff_iff_contDiffAt.2 fun _ => FurtherTheory.Faithful.contDiffAt_integral fun _ _ =>
    (contDiff_expForm_integrand τ).contDiffAt

/-- The integrand of the two-form is integrable. -/
theorem intervalIntegrable_expForm (τ : 𝔸 →L[ℝ] ℝ) (m μ ν : 𝔸) : IntervalIntegrable
    (fun u : ℝ => (1 - u) * τ ((expConj m u μ - expConj m (-u) μ) * ν)) volume 0 1 :=
  ((contDiff_expForm_integrand τ).continuous.comp
    (f := fun u : ℝ => ((m, μ, ν), u)) (by fun_prop)).intervalIntegrable 0 1

/-- The two-form is additive in the second vector. -/
theorem expForm_add_right (τ : 𝔸 →L[ℝ] ℝ) (m μ ν ν' : 𝔸) :
    expForm τ m μ (ν + ν') = expForm τ m μ ν + expForm τ m μ ν' := by
  rw [expForm, expForm, expForm, ← intervalIntegral.integral_add
    (intervalIntegrable_expForm τ m μ ν) (intervalIntegrable_expForm τ m μ ν')]
  simp only [mul_add, map_add]

omit [CompleteSpace 𝔸] in
/-- The two-form is homogeneous in the second vector. -/
theorem expForm_smul_right (τ : 𝔸 →L[ℝ] ℝ) (m μ ν : 𝔸) (c : ℝ) :
    expForm τ m μ (c • ν) = c * expForm τ m μ ν := by
  rw [expForm, expForm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [mul_smul_comm, map_smul, smul_eq_mul]
  ring

include hτ in
/-- The two-form is invariant under conjugations. -/
theorem expForm_conj (k : 𝔸ˣ) (m μ ν : 𝔸) :
    expForm τ (k * m * ↑k⁻¹) (k * μ * ↑k⁻¹) (k * ν * ↑k⁻¹) = expForm τ m μ ν := by
  have h1 : ∀ (u : ℝ) (X : 𝔸), expConj (k * m * ↑k⁻¹) u (k * X * ↑k⁻¹) =
      k * expConj m u X * ↑k⁻¹ := fun u X => by
    let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
    have h : ∀ c : ℝ, exp (c • ((k : 𝔸) * m * ↑k⁻¹)) = k * exp (c • m) * ↑k⁻¹ := fun c => by
      rw [← exp_units_conj, mul_smul_comm, smul_mul_assoc]
    rw [expConj, ← neg_smul, h, h, expConj, ← neg_smul]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have h2 : ∀ a : 𝔸, τ (k * a * ↑k⁻¹ * (k * ν * ↑k⁻¹)) = τ (a * ν) := fun a => by
    have e : (k : 𝔸) * a * ↑k⁻¹ * (k * ν * ↑k⁻¹) = k * (a * ν * ↑k⁻¹) := by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [e, hτ, mul_assoc, Units.inv_mul, mul_one]
  simp only [h1, ← sub_mul, ← mul_sub, h2]

include hτ in
/-- **The sum of the logarithmic derivatives of the exponential against a trace**: twice the
identity and the two-form along a conjugation. -/
theorem trace_fderiv_exp (m T ν : 𝔸) :
    τ (T * (fderiv ℝ exp m ν * exp (-m))) + τ (T * (exp (-m) * fderiv ℝ exp m ν)) =
      2 * τ (T * ν) + expForm τ m (m * T - T * m) ν := by
  have hi : ∀ f : ℝ → ℝ, Continuous f → ContinuousOn (fun u => expConj m (f u) ν) (uIcc 0 1) :=
    fun f hf => ((continuous_expConj m ν).comp hf).continuousOn
  have h1 : ∀ f : ℝ → ℝ, Continuous f → τ (T * ∫ u in (0 : ℝ)..1, expConj m (f u) ν) =
      ∫ u in (0 : ℝ)..1, τ (expConj m (-f u) T * ν) := fun f hf => by
    have h := (τ.comp (ContinuousLinearMap.mul ℝ 𝔸 T)).intervalIntegral_comp_comm
      (hi f hf).intervalIntegrable (μ := volume)
    refine h.symm.trans (intervalIntegral.integral_congr fun u _ => ?_)
    show τ (T * expConj m (f u) ν) = _
    rw [hτ, trace_expConj_mul hτ]
  have hc : ∀ f : ℝ → ℝ, Continuous f → ∀ X, Continuous fun u => τ (expConj m (f u) X * ν) :=
    fun f hf X => τ.continuous.comp (((continuous_expConj m X).comp hf).mul continuous_const)
  have hd : ∀ u, HasDerivAt
      (fun u => -((1 - u) * (τ (expConj m u T * ν) + τ (expConj m (-u) T * ν))))
      ((τ (expConj m u T * ν) + τ (expConj m (-u) T * ν)) - (1 - u) *
        τ ((expConj m u (m * T - T * m) - expConj m (-u) (m * T - T * m)) * ν)) u := fun u => by
    have d1 := τ.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_expConj m T u).mul_const ν)
    have d2 := τ.hasFDerivAt.comp_hasDerivAt u
      (((hasDerivAt_expConj m T (-u)).scomp u (hasDerivAt_neg u)).mul_const ν)
    refine ((((hasDerivAt_id u).const_sub 1).mul (d1.add d2)).neg).congr_deriv ?_
    simp only [Pi.add_apply, Function.comp_apply, neg_smul, one_smul, neg_mul, map_neg, sub_mul,
      map_sub, id]
    ring
  have hid : Continuous fun u => τ (expConj m u T * ν) := hc id continuous_id T
  have hneg : Continuous fun u => τ (expConj m (-u) T * ν) := hc _ continuous_neg T
  have hsum : Continuous fun u => τ (expConj m u T * ν) + τ (expConj m (-u) T * ν) := hid.add hneg
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((hsum.intervalIntegrable 0 1).sub
      (intervalIntegrable_expForm τ m (m * T - T * m) ν))
  rw [intervalIntegral.integral_sub (hsum.intervalIntegrable 0 1)
    (intervalIntegrable_expForm τ m (m * T - T * m) ν),
    intervalIntegral.integral_add (hid.intervalIntegrable 0 1)
      (hneg.intervalIntegrable 0 1)] at h2
  have h3 := h1 id continuous_id
  have h4 := h1 _ continuous_neg
  simp only [id, neg_neg] at h2 h3 h4
  rw [fderiv_exp_mul, mul_fderiv_exp, h3, h4]
  simp only [sub_self, zero_mul, neg_zero, expConj_zero, sub_zero, one_mul] at h2
  rw [expForm]
  linarith

end LaszloCone
