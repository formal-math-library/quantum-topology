/-
The scalar equation `u' + c tanh t u = g` on the line among exponentially decaying paths.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Canon.Lemmas.GaugeAnalysis.WebObstructed.Mean

/-!
# An equation whose coefficient changes its sign

The equation `u' + c tanh t u = g` has the integrating factor `(cosh t) ^ c`.  Among the paths that
decay exponentially with all derivatives, for `0 < c` the homogeneous equation has the multiples
of `(cosh t) ^ (-c)` as solutions and the equation is always solvable; for `c < 0` the homogeneous
equation has only zero, and the equation is solvable exactly when `∫ (cosh t) ^ c g = 0`.

## Main definitions

* `GaugeAnalysis.WebSpectralFlow.coshPow`: the integrating factor.

## Main results

* `GaugeAnalysis.WebSpectralFlow.exists_solution_of_pos`, `GaugeAnalysis.WebSpectralFlow.eq_of_homogeneous`.
* `GaugeAnalysis.WebSpectralFlow.exists_solution_of_neg`,
  `GaugeAnalysis.WebSpectralFlow.integral_eq_zero_of_solution`.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology Polynomial
open GaugeAnalysis.WebObstructed (IsPath)

noncomputable section

namespace GaugeAnalysis.WebSpectralFlow

/-- The power `c` of the hyperbolic cosine. -/
def coshPow (c t : ℝ) : ℝ := Real.exp (c * Real.log (Real.cosh t))

/-- The power zero. -/
theorem coshPow_zero_left (t : ℝ) : coshPow 0 t = 1 := by simp [coshPow]

/-- The powers at time zero. -/
theorem coshPow_zero_right (c : ℝ) : coshPow c 0 = 1 := by simp [coshPow]

/-- Powers are positive. -/
theorem coshPow_pos (c t : ℝ) : 0 < coshPow c t := Real.exp_pos _

/-- Powers multiply by adding the exponents. -/
theorem coshPow_mul (c d t : ℝ) : coshPow c t * coshPow d t = coshPow (c + d) t := by
  rw [coshPow, coshPow, coshPow, ← Real.exp_add, add_mul]

/-- The derivative of a power. -/
theorem hasDerivAt_coshPow (c t : ℝ) :
    HasDerivAt (coshPow c) (c * Real.tanh t * coshPow c t) t := by
  have h := (((Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne').const_mul c).exp
  refine h.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh, coshPow]
  ring

/-- Powers are smooth. -/
theorem contDiff_coshPow (c : ℝ) : ContDiff ℝ ∞ (coshPow c) :=
  Real.contDiff_exp.comp
    (contDiff_const.mul (Real.contDiff_cosh.log fun t => (Real.cosh_pos t).ne'))

/-- The derivative of the hyperbolic tangent. -/
theorem hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  rw [show Real.tanh = fun s => Real.sinh s / Real.cosh s from funext Real.tanh_eq_sinh_div_cosh]
  refine h.congr_deriv ?_
  field_simp [(Real.cosh_pos t).ne']

/-- A power is at most a multiple of the exponential of the distance. -/
theorem coshPow_le (c t : ℝ) : coshPow c t ≤ Real.exp |c| * Real.exp (c * |t|) := by
  have h1 : Real.cosh t ≤ Real.exp |t| := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_le_exp.2 (show -|t| ≤ |t| by linarith [abs_nonneg t])]
  have h2 : Real.exp |t| / 2 ≤ Real.cosh t := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_pos (-|t|)]
  have h3 : Real.log (Real.cosh t) ≤ |t| := (Real.log_le_iff_le_exp (Real.cosh_pos t)).2 h1
  have h4 : |t| - 1 ≤ Real.log (Real.cosh t) := by
    refine ((Real.le_log_iff_exp_le (Real.cosh_pos t)).2 ?_)
    rw [Real.exp_sub]
    refine le_trans ?_ h2
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le two_pos
      (by linarith [Real.add_one_le_exp (1 : ℝ)])
  rw [coshPow, ← Real.exp_add, Real.exp_le_exp]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]; nlinarith
  · rw [abs_of_nonpos hc]; nlinarith

/-- The derivatives of a power times a polynomial in the hyperbolic tangent have the same
shape. -/
theorem exists_iteratedDeriv_coshPow_mul (c : ℝ) (k : ℕ) (Q : ℝ[X]) : ∃ Q' : ℝ[X],
    iteratedDeriv k (fun t => coshPow c t * Q.eval (Real.tanh t)) =
      fun t => coshPow c t * Q'.eval (Real.tanh t) := by
  induction k generalizing Q with
  | zero => exact ⟨Q, iteratedDeriv_zero⟩
  | succ k ih =>
    obtain ⟨Q', hQ'⟩ := ih (Polynomial.C c * Polynomial.X * Q +
      Polynomial.derivative Q * (1 - Polynomial.X ^ 2))
    refine ⟨Q', ?_⟩
    rw [iteratedDeriv_succ', ← hQ']
    congr 1
    funext t
    refine ((hasDerivAt_coshPow c t).mul
      ((Q.hasDerivAt _).comp t (hasDerivAt_tanh t))).deriv.trans ?_
    simp
    ring

/-- A power times a polynomial in the hyperbolic tangent grows at most like the exponential of the
distance, with all derivatives. -/
theorem isPath_coshPow_mul (c : ℝ) (Q : ℝ[X]) :
    IsPath (-c) fun t => coshPow c t * Q.eval (Real.tanh t) := by
  refine ⟨(contDiff_coshPow c).mul ((Polynomial.contDiff_aeval Q _).comp ?_), fun k => ?_⟩
  · rw [show Real.tanh = fun s => Real.sinh s / Real.cosh s from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.contDiff_sinh.div Real.contDiff_cosh fun t => (Real.cosh_pos t).ne'
  obtain ⟨Q', hQ'⟩ := exists_iteratedDeriv_coshPow_mul c k Q
  obtain ⟨C, hC⟩ := (isCompact_Icc.image (Q'.continuous.abs : Continuous fun x => |Q'.eval x|)
    (f := fun x => |Q'.eval x|) (s := Icc (-1 : ℝ) 1)).bddAbove
  refine ⟨Real.exp |c| * C, fun t => ?_⟩
  rw [hQ', norm_mul, Real.norm_of_nonneg (coshPow_pos c t).le, Real.norm_eq_abs, neg_neg,
    mul_right_comm]
  exact mul_le_mul (coshPow_le c t)
    (hC ⟨Real.tanh t, ⟨(Real.neg_one_lt_tanh t).le, (Real.tanh_lt_one t).le⟩, rfl⟩)
    (abs_nonneg _) (by positivity)

/-- A power grows at most like the exponential of the distance, with all derivatives. -/
theorem isPath_coshPow (c : ℝ) : IsPath (-c) (coshPow c) := by
  simpa using isPath_coshPow_mul c 1

/-- The hyperbolic tangent has bounded derivatives. -/
theorem isPath_tanh : IsPath 0 Real.tanh := by
  simpa [coshPow_zero_left] using isPath_coshPow_mul 0 Polynomial.X

/-- Products add the rates. -/
theorem _root_.GaugeAnalysis.WebObstructed.IsPath.mul {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IsPath a f) (hg : IsPath b g) :
    IsPath (a + b) fun t => f t * g t := by
  refine ⟨hf.smooth.mul hg.smooth, fun k => ?_⟩
  choose C hC using hf.decay
  choose D hD using hg.decay
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * |C i| * |D (k - i)|, fun t => ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (norm_iteratedFDeriv_mul_le (N := ∞) hf.smooth hg.smooth t
    (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    show -(a + b) * |t| = -a * |t| + -b * |t| by ring, Real.exp_add]
  calc (k.choose i : ℝ) * ‖iteratedDeriv i f t‖ * ‖iteratedDeriv (k - i) g t‖
      ≤ (k.choose i : ℝ) * (|C i| * Real.exp (-a * |t|)) *
          (|D (k - i)| * Real.exp (-b * |t|)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ((hC i t).trans ?_) (Nat.cast_nonneg _))
          ((hD (k - i) t).trans ?_) (norm_nonneg _) (by positivity) <;>
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    _ = _ := by ring

/-- The primitive from zero of a path that may grow exponentially grows at most so. -/
theorem exists_primitive_of_neg {r : ℝ} (hr : r < 0) {h : ℝ → ℝ} (hh : IsPath r h) :
    ∃ H, IsPath r H ∧ deriv H = h := by
  obtain ⟨C, hC⟩ := hh.decay 0
  simp only [iteratedDeriv_zero] at hC
  have hd : ∀ t, HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, h y) (h t) t := fun t =>
    (hh.smooth.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hder : deriv (fun x => ∫ y in (0 : ℝ)..x, h y) = h := funext fun t => (hd t).deriv
  refine ⟨_, ⟨?_, fun k => ?_⟩, hder⟩
  · rw [contDiff_infty_iff_deriv, hder]
    exact ⟨fun t => (hd t).differentiableAt, hh.smooth⟩
  cases k with
  | succ k => simpa [iteratedDeriv_succ', hder] using hh.decay k
  | zero =>
    refine ⟨C / (-r), fun t => ?_⟩
    rw [iteratedDeriv_zero]
    have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
    have hr' : 0 < -r := neg_pos.2 hr
    rcases le_total 0 t with ht | ht
    · calc ‖∫ y in (0 : ℝ)..t, h y‖ ≤ ∫ y in (0 : ℝ)..t, C * Real.exp (-r * y) := by
            refine intervalIntegral.norm_integral_le_of_norm_le ht
              (Eventually.of_forall fun y hy => ?_)
              ((by fun_prop : Continuous _).intervalIntegrable _ _)
            simpa [abs_of_nonneg hy.1.le] using hC y
        _ = C * ((Real.exp (-r * t) - 1) / (-r)) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
              _ hr'.ne', integral_exp, mul_zero, Real.exp_zero, smul_eq_mul, inv_mul_eq_div]
        _ ≤ C / (-r) * Real.exp (-r * |t|) := by
            rw [abs_of_nonneg ht, mul_div_assoc', div_mul_eq_mul_div]
            gcongr
            linarith
    · rw [intervalIntegral.integral_symm, norm_neg]
      calc ‖∫ y in t..(0 : ℝ), h y‖ ≤ ∫ y in t..(0 : ℝ), C * Real.exp (r * y) := by
            refine intervalIntegral.norm_integral_le_of_norm_le ht
              (Eventually.of_forall fun y hy => ?_)
              ((by fun_prop : Continuous _).intervalIntegrable _ _)
            simpa [abs_of_nonpos hy.2] using hC y
        _ = C * ((Real.exp (r * t) - 1) / (-r)) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
              _ hr.ne, integral_exp, mul_zero, Real.exp_zero, smul_eq_mul, inv_mul_eq_div]
            rw [div_neg, ← neg_div, neg_sub]
        _ ≤ C / (-r) * Real.exp (-r * |t|) := by
            rw [abs_of_nonpos ht, neg_mul_neg, mul_div_assoc', div_mul_eq_mul_div]
            gcongr
            linarith

variable {c δ : ℝ} {u g : ℝ → ℝ}

/-- The integrating factor turns the equation into a derivative. -/
theorem hasDerivAt_coshPow_mul (hu : IsPath δ u)
    (he : ∀ t, deriv u t + c * Real.tanh t * u t = g t) (t : ℝ) :
    HasDerivAt (fun s => coshPow c s * u s) (coshPow c t * g t) t := by
  refine ((hasDerivAt_coshPow c t).mul
    (hu.smooth.differentiable (by simp) t).hasDerivAt).congr_deriv ?_
  rw [← he t]
  ring

/-- Undoing the integrating factor. -/
theorem equation_coshPow_neg_mul {H : ℝ → ℝ} (hH : Differentiable ℝ H)
    (hd : ∀ t, deriv H t = coshPow c t * g t) (t : ℝ) :
    deriv (fun s => coshPow (-c) s * H s) t + c * Real.tanh t * (coshPow (-c) t * H t) = g t := by
  rw [((hasDerivAt_coshPow (-c) t).fun_mul (hH t).hasDerivAt).deriv, hd]
  have e : coshPow (-c) t * coshPow c t = 1 := by
    rw [coshPow_mul, neg_add_cancel, coshPow_zero_left]
  linear_combination g t * e

/-- For a positive coefficient the equation is solvable. -/
theorem exists_solution_of_pos (hδc : δ < c) (hg : IsPath δ g) :
    ∃ u, IsPath δ u ∧ ∀ t, deriv u t + c * Real.tanh t * u t = g t := by
  obtain ⟨H, hH, hd⟩ := exists_primitive_of_neg (r := -c + δ) (by linarith)
    ((isPath_coshPow c).mul hg)
  refine ⟨fun t => coshPow (-c) t * H t, ?_,
    equation_coshPow_neg_mul (hH.smooth.differentiable (by simp)) fun t => congrFun hd t⟩
  simpa using (isPath_coshPow (-c)).mul hH

/-- The solutions of the homogeneous equation are the multiples of one power. -/
theorem eq_of_homogeneous (hu : IsPath δ u)
    (he : ∀ t, deriv u t + c * Real.tanh t * u t = 0) (t : ℝ) :
    u t = u 0 * coshPow (-c) t := by
  have hd := fun s => hasDerivAt_coshPow_mul (g := fun _ => 0) hu he s
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => by simpa using (hd s).deriv) t 0
  rw [coshPow_zero_right, one_mul] at h
  rw [← h, mul_right_comm, coshPow_mul, add_neg_cancel, coshPow_zero_left, one_mul]

/-- For a negative coefficient the homogeneous equation has no decaying solution but zero. -/
theorem eq_zero_of_homogeneous (hc : c < 0) (hδ : 0 ≤ δ) (hu : IsPath δ u)
    (he : ∀ t, deriv u t + c * Real.tanh t * u t = 0) : u = 0 := by
  funext t
  have hd := fun s => hasDerivAt_coshPow_mul (g := fun _ => 0) hu he s
  have hp : IsPath (-c + δ) fun s => coshPow c s * u s := (isPath_coshPow c).mul hu
  have h := hp.eq_zero (by linarith) (fun s => by simpa using (hd s).deriv) t
  simpa [(coshPow_pos c t).ne'] using h

/-- For a negative coefficient the equation is solvable if the weighted integral vanishes. -/
theorem exists_solution_of_neg (hc : c < 0) (hδ : 0 ≤ δ) (hg : IsPath δ g)
    (h0 : ∫ t, coshPow c t * g t = 0) :
    ∃ u, IsPath δ u ∧ ∀ t, deriv u t + c * Real.tanh t * u t = g t := by
  obtain ⟨H, hH, hd⟩ := WebObstructed.exists_primitive (δ := -c + δ) (by linarith)
    ((isPath_coshPow c).mul hg) h0
  refine ⟨fun t => coshPow (-c) t * H t, ?_,
    equation_coshPow_neg_mul (hH.smooth.differentiable (by simp)) fun t => congrFun hd t⟩
  simpa using (isPath_coshPow (-c)).mul hH

/-- For a negative coefficient a right-hand side has weighted integral zero. -/
theorem integral_eq_zero_of_solution (hc : c < 0) (hδ : 0 ≤ δ) (hu : IsPath δ u)
    (he : ∀ t, deriv u t + c * Real.tanh t * u t = g t) :
    ∫ t, coshPow c t * g t = 0 := by
  rw [← ((isPath_coshPow c).mul hu).integral_deriv (by linarith)]
  exact integral_congr_ae
    (Eventually.of_forall fun t => ((hasDerivAt_coshPow_mul hu he t).deriv).symm)

/-- A path at every rate, with weighted integral one. -/
theorem exists_isPath_integral_eq_one {c : ℝ} (hc : c ≤ 0) :
    ∃ ρ : ℝ → ℝ, (∀ δ ≤ (1 : ℝ), IsPath δ ρ) ∧ ∫ t, coshPow c t * ρ t = 1 := by
  refine ⟨fun t => coshPow (-1) t * (∫ s, coshPow c s * coshPow (-1) s)⁻¹, fun δ hδ => ?_, ?_⟩
  · have h := isPath_coshPow_mul (-1) (Polynomial.C (∫ s, coshPow c s * coshPow (-1) s)⁻¹)
    simp only [Polynomial.eval_C, neg_neg] at h
    refine ⟨h.smooth, fun k => ?_⟩
    obtain ⟨C, hC⟩ := h.decay k
    refine ⟨C, fun t => (hC t).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t])) ?_)⟩
    simpa using (norm_nonneg _).trans (hC 0)
  · simp only [← mul_assoc]
    rw [integral_mul_const]
    refine mul_inv_cancel₀ (ne_of_gt ?_)
    simp only [coshPow_mul]
    obtain ⟨C, hC⟩ := (isPath_coshPow (c + -1)).decay 0
    simp only [iteratedDeriv_zero] at hC
    exact (integral_pos_iff_support_of_nonneg (fun t => (coshPow_pos _ t).le)
      (WebObstructed.integrable_of_le_exp (by linarith) (contDiff_coshPow _).continuous hC)).2
      (by
        rw [show Function.support (coshPow (c + -1)) = univ from
          eq_univ_of_forall fun t => (coshPow_pos _ t).ne']
        simp)

end GaugeAnalysis.WebSpectralFlow

end
