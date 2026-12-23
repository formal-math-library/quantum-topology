/-
An obstruction to solving a Cauchy-Riemann equation on the strip at a degenerate end.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The obstruction at a degenerate strip

The equation `∂η/∂s + i ∂η/∂t + i (2/π) Im η = i ρ(s)` on the strip `0 ≤ t ≤ π`, with `η` in
`ℝ (1 + i)` at `t = 0` and in `ℝ (1 - i)` at `t = π`, has no solution decaying at both ends when
`ρ` has a positive integral: `(1 - 2t/π) + i` spans the cokernel.
-/

noncomputable section

namespace KnotContact

open MeasureTheory Set Filter
open scoped Topology ContDiff
open Complex (I)

/-- A bump on the real line, one on `[-1, 1]` and zero outside `(-2, 2)`. -/
def lineBump (s : ℝ) : ℝ :=
  Real.smoothTransition (2 - s) * Real.smoothTransition (2 + s)

theorem contDiff_lineBump : ContDiff ℝ ∞ lineBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

theorem lineBump_eq_zero {s : ℝ} (h : 2 ≤ |s|) : lineBump s = 0 := by
  rcases le_abs.1 h with h | h
  · rw [lineBump, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [lineBump, mul_comm, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem two_le_integral_lineBump {S : ℝ} (hS : 1 ≤ S) : 2 ≤ ∫ s in (-S)..S, lineBump s := by
  have hi : ∀ a b, IntervalIntegrable lineBump volume a b := fun a b =>
    contDiff_lineBump.continuous.intervalIntegrable a b
  have hn : ∀ s, 0 ≤ lineBump s := fun s =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have h1 : ∫ s in (-1 : ℝ)..1, lineBump s = 2 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · simp only [intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    · intro s hs
      rw [uIcc_of_le (by norm_num)] at hs
      simp only [lineBump]
      rw [Real.smoothTransition.one_of_one_le (by linarith [hs.2]),
        Real.smoothTransition.one_of_one_le (by linarith [hs.1]), mul_one]
  have h2 : 0 ≤ ∫ s in (-S)..(-1), lineBump s :=
    intervalIntegral.integral_nonneg (by linarith) fun s _ => hn s
  have h3 : 0 ≤ ∫ s in (1 : ℝ)..S, lineBump s :=
    intervalIntegral.integral_nonneg hS fun s _ => hn s
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hi (-S) (-1)) (hi (-1) 1)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hi (-S) 1) (hi 1 S)
  linarith

/-- There is no decaying solution. -/
theorem not_exists_decaying_solution (η : ℝ × ℝ → ℂ) (η' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ)
    (hc : ContinuousOn η {x | 0 ≤ x.2 ∧ x.2 ≤ Real.pi})
    (hd : ∀ x : ℝ × ℝ, 0 < x.2 → x.2 < Real.pi → HasFDerivAt η (η' x) x)
    (heq : ∀ x : ℝ × ℝ, 0 < x.2 → x.2 < Real.pi →
      η' x (1, 0) + I * η' x (0, 1) + I * ((2 / Real.pi * (η x).im : ℝ) : ℂ) =
        I * (lineBump x.1 : ℂ))
    (h0 : ∀ s, (η (s, 0)).re = (η (s, 0)).im)
    (hπ : ∀ s, (η (s, Real.pi)).re = -(η (s, Real.pi)).im) :
    ¬ ∀ ε > 0, ∀ᶠ S in atTop, ∀ t ∈ Icc 0 Real.pi, ‖η (S, t)‖ ≤ ε ∧ ‖η (-S, t)‖ ≤ ε := by
  intro hdec
  set ψ := fun t : ℝ => 1 - 2 / Real.pi * t
  have hπ0 := Real.pi_pos
  have hψ : ∀ t ∈ Icc 0 Real.pi, |ψ t| ≤ 1 := fun t ht => by
    have h1 : 0 ≤ 2 / Real.pi * t := mul_nonneg (by positivity) ht.1
    have h2 : 2 / Real.pi * t ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hπ0]
      linarith [ht.2]
    rw [abs_le]
    constructor <;> simp only [ψ] <;> linarith
  set P := fun x : ℝ × ℝ => ψ x.2 * (η x).re + (η x).im with hP
  set Q := fun x : ℝ × ℝ => (η x).re - ψ x.2 * (η x).im with hQ
  have hψ' : ∀ x : ℝ × ℝ, HasFDerivAt (fun y : ℝ × ℝ => ψ y.2)
      (-((2 / Real.pi) • ContinuousLinearMap.snd ℝ ℝ ℝ)) x := fun x => by
    simpa [ψ] using ((hasFDerivAt_snd (p := x) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul
      (2 / Real.pi)).const_sub 1
  obtain ⟨S, hS1, hS⟩ := ((eventually_ge_atTop 1).and (hdec (1 / 4) (by norm_num))).exists
  classical
  let f' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun x =>
    if 0 < x.2 ∧ x.2 < Real.pi then
      ψ x.2 • Complex.reCLM.comp (η' x) + (η x).re • -((2 / Real.pi) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        Complex.imCLM.comp (η' x)
    else lineBump x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ
  let g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun x =>
    if 0 < x.2 ∧ x.2 < Real.pi then
      Complex.reCLM.comp (η' x) - (ψ x.2 • Complex.imCLM.comp (η' x) +
        (η x).im • -((2 / Real.pi) • ContinuousLinearMap.snd ℝ ℝ ℝ))
    else 0
  have hsum : ∀ x, f' x (1, 0) + g' x (0, 1) = lineBump x.1 := fun x => by
    by_cases h : 0 < x.2 ∧ x.2 < Real.pi
    · have e := heq x h.1 h.2
      have er := congrArg Complex.re e
      have ei := congrArg Complex.im e
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at er ei
      simp only [f', g', if_pos h, add_apply, sub_apply, smul_apply, neg_apply,
        ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      linear_combination ψ x.2 * er + ei
    · simp [f', g', if_neg h]
  have hmem : ∀ x ∈ uIcc (-S) S ×ˢ uIcc 0 Real.pi, 0 ≤ x.2 ∧ x.2 ≤ Real.pi := fun x hx => by
    rw [uIcc_of_le hπ0.le] at hx
    exact hx.2
  have hψc : Continuous fun x : ℝ × ℝ => ψ x.2 := by fun_prop
  have hint : ∀ x ∈ Ioo (min (-S) S) (max (-S) S) ×ˢ Ioo (min 0 Real.pi) (max 0 Real.pi),
      0 < x.2 ∧ x.2 < Real.pi := fun x hx => by
    rw [min_eq_left hπ0.le, max_eq_right hπ0.le] at hx
    exact hx.2
  have key := integral2_divergence_prod_of_hasFDerivAt P Q f' g' (-S) 0 S Real.pi
    (((hψc.continuousOn.mul (Complex.continuous_re.comp_continuousOn hc)).add
      (Complex.continuous_im.comp_continuousOn hc)).mono hmem)
    (((Complex.continuous_re.comp_continuousOn hc).sub
      (hψc.continuousOn.mul (Complex.continuous_im.comp_continuousOn hc))).mono hmem)
    (fun x hx => by
      obtain ⟨a, b⟩ := hint x hx
      simp only [f', if_pos (And.intro a b)]
      exact ((hψ' x).mul (Complex.reCLM.hasFDerivAt.comp x (hd x a b))).add
        (Complex.imCLM.hasFDerivAt.comp x (hd x a b)))
    (fun x hx => by
      obtain ⟨a, b⟩ := hint x hx
      simp only [g', if_pos (And.intro a b)]
      exact (Complex.reCLM.hasFDerivAt.comp x (hd x a b)).sub
        ((hψ' x).mul (Complex.imCLM.hasFDerivAt.comp x (hd x a b))))
    (by
      simp only [hsum]
      exact (contDiff_lineBump.continuous.comp continuous_fst).continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc))
  have eπ : ∀ s, Q (s, Real.pi) = 0 := fun s => by
    simp [hQ, ψ, hπ s, div_mul_cancel₀ _ hπ0.ne']
    ring
  have e0 : ∀ s, Q (s, 0) = 0 := fun s => by simp [hQ, ψ, h0 s]
  simp only [hsum, intervalIntegral.integral_const, smul_eq_mul, eπ, e0, sub_zero, zero_add,
    mul_zero, intervalIntegral.integral_const_mul] at key
  have hb : ∀ s : ℝ, (∀ t ∈ Icc 0 Real.pi, ‖η (s, t)‖ ≤ 1 / 4) →
      |∫ t in (0 : ℝ)..Real.pi, P (s, t)| ≤ Real.pi / 2 := by
    intro s hs
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi)
      (f := fun t => P (s, t)) (C := 1 / 2) fun t ht => by
      rw [uIoc_of_le hπ0.le] at ht
      have ht' : t ∈ Icc 0 Real.pi := Ioc_subset_Icc_self ht
      have a := (Complex.abs_re_le_norm _).trans (hs t ht')
      have b := (Complex.abs_im_le_norm _).trans (hs t ht')
      calc ‖P (s, t)‖ ≤ |ψ t * (η (s, t)).re| + |(η (s, t)).im| := abs_add_le _ _
        _ ≤ 1 * (1 / 4) + 1 / 4 := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul (hψ t ht') a (abs_nonneg _) zero_le_one) b
        _ = 1 / 2 := by norm_num
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hπ0] at h
    linarith
  have b1 := abs_le.1 (hb S fun t ht => (hS t ht).1)
  have b2 := abs_le.1 (hb (-S) fun t ht => (hS t ht).2)
  have := mul_le_mul_of_nonneg_left (two_le_integral_lineBump hS1) hπ0.le
  linarith

end KnotContact

end
