/-
The Fourier coefficients of smooth functions on the circle with values in a Banach space.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fourier coefficients of smooth loops

The Fourier coefficients of a smooth function on the circle with values in a Banach space are
absolutely summable, also when multiplied by their index.

## Main definitions and results

* `FurtherTheory.Faithful.Wiener.coef`: the coefficients.
* `FurtherTheory.Faithful.Wiener.IsSmoothLoop`: smooth functions of period one.
* `FurtherTheory.Faithful.Wiener.IsSmoothLoop.summable_abs_mul`: summability.
-/

open Filter MeasureTheory
open scoped ContDiff Real

noncomputable section

namespace FurtherTheory.Faithful.Wiener

/-- The character of the circle of index `k`. -/
def char (k : ℤ) (θ : ℝ) : ℂ := Complex.exp (2 * π * k * θ * Complex.I)

theorem char_add (k l : ℤ) (θ : ℝ) : char (k + l) θ = char k θ * char l θ := by
  rw [char, char, char, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem char_zero (θ : ℝ) : char 0 θ = 1 := by simp [char]

theorem norm_char (k : ℤ) (θ : ℝ) : ‖char k θ‖ = 1 := by
  have h : (2 * π * k * θ * Complex.I : ℂ) = ((2 * π * k * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [char, h, Complex.norm_exp_ofReal_mul_I]

theorem hasDerivAt_char (k : ℤ) (θ : ℝ) :
    HasDerivAt (char k) (2 * π * k * Complex.I * char k θ) θ := by
  have h : HasDerivAt (fun θ : ℝ => (2 * π * k * θ * Complex.I : ℂ)) (2 * π * k * Complex.I) θ := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (2 * π * k : ℂ)).mul_const Complex.I
    simpa using this
  rw [mul_comm]
  exact h.cexp

theorem contDiff_char (k : ℤ) : ContDiff ℝ ∞ (char k) :=
  ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp

theorem continuous_char (k : ℤ) : Continuous (char k) := (contDiff_char k).continuous

theorem char_add_one (k : ℤ) (θ : ℝ) : char k (θ + 1) = char k θ := by
  rw [char, char, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; ring⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Fourier coefficients of a function on the circle. -/
def coef (f : ℝ → E) (k : ℤ) : E := ∫ θ in (0 : ℝ)..1, char (-k) θ • f θ

theorem norm_coef_le {f : ℝ → E} {C : ℝ} (hf : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖f θ‖ ≤ C) (k : ℤ) :
    ‖coef f k‖ ≤ C := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun θ => char (-k) θ • f θ) (C := C) fun θ hθ => by
      rw [Set.uIoc_of_le zero_le_one] at hθ
      rw [norm_smul, norm_char, one_mul]
      exact hf θ (Set.Ioc_subset_Icc_self hθ)
  simpa [coef] using this

/-- The coefficients of the derivative. -/
theorem coef_deriv {f : ℝ → E} [CompleteSpace E] (hf : ContDiff ℝ 1 f) (h1 : f 1 = f 0) (k : ℤ) :
    coef (deriv f) k = (2 * π * k * Complex.I : ℂ) • coef f k := by
  have hd : ∀ θ : ℝ, HasDerivAt (fun θ => char (-k) θ • f θ)
      (char (-k) θ • deriv f θ - (2 * π * k * Complex.I : ℂ) • char (-k) θ • f θ) θ := fun θ => by
    have := (hasDerivAt_char (-k) θ).smul ((hf.differentiable (by simp) θ).hasDerivAt)
    refine this.congr_deriv ?_
    rw [smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    push_cast
    ring
  have hc1 : Continuous fun θ => char (-k) θ • deriv f θ :=
    (continuous_char _).smul (hf.continuous_deriv (by simp))
  have hc2 : Continuous fun θ => (2 * π * k * Complex.I : ℂ) • char (-k) θ • f θ :=
    ((continuous_char _).smul hf.continuous).const_smul _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun θ _ => hd θ)
    ((hc1.sub hc2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_smul, h1] at h
  have h0 : char (-k) 1 = char (-k) 0 := by simpa using char_add_one (-k) 0
  rw [h0, sub_self, sub_eq_zero] at h
  exact h

/-- A smooth function on the circle: a smooth function on the line of period one. -/
structure IsSmoothLoop (f : ℝ → E) : Prop where
  contDiff : ContDiff ℝ ∞ f
  periodic : Function.Periodic f 1

theorem IsSmoothLoop.deriv {f : ℝ → E} (hf : IsSmoothLoop f) : IsSmoothLoop (deriv f) where
  contDiff := (contDiff_infty_iff_deriv.1 hf.contDiff).2
  periodic θ := by
    rw [← deriv_comp_add_const]
    congr 1
    exact funext hf.periodic

theorem IsSmoothLoop.exists_norm_le {f : ℝ → E} (hf : IsSmoothLoop f) : ∃ C, ∀ θ, ‖f θ‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    hf.contDiff.continuous.continuousOn
  refine ⟨C, fun θ => ?_⟩
  obtain ⟨y, hy, h⟩ := hf.periodic.exists_mem_Ico₀ one_pos θ
  rw [h]
  exact hC y ⟨hy.1, hy.2.le⟩

/-- The Fourier coefficients of a smooth function on the circle are absolutely summable with the
weight `|k|`. -/
theorem IsSmoothLoop.summable_abs_mul {f : ℝ → E} [CompleteSpace E] (hf : IsSmoothLoop f) :
    Summable fun k : ℤ => |(k : ℝ)| * ‖coef f k‖ := by
  obtain ⟨C, hC⟩ := hf.deriv.deriv.deriv.exists_norm_le
  have h : ∀ {f : ℝ → E}, IsSmoothLoop f → ∀ k : ℤ, ‖coef (_root_.deriv f) k‖ =
      2 * π * |(k : ℝ)| * ‖coef f k‖ := fun hf k => by
    rw [coef_deriv (hf.contDiff.of_le (by simp)) (by simpa using hf.periodic 0), norm_smul]
    simp [abs_of_pos Real.pi_pos]
  have h3 : ∀ k : ℤ, (2 * π * |(k : ℝ)|) ^ 3 * ‖coef f k‖ ≤ C := fun k => by
    have := norm_coef_le (fun θ _ => hC θ) k
    rw [h hf.deriv.deriv, h hf.deriv, h hf] at this
    linarith
  have hs : Summable fun k : ℤ => C / (2 * π) ^ 3 * (1 / |(k : ℝ)| ^ 2) := by
    have := (Real.summable_one_div_int_pow (p := 2)).2 one_lt_two
    simpa using this.mul_left (C / (2 * π) ^ 3)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk' : 0 < |(k : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hk)
    have := h3 k
    rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
    calc _ = (2 * π * |(k : ℝ)|) ^ 3 * ‖coef f k‖ := by ring
      _ ≤ C := this

theorem IsSmoothLoop.summable {f : ℝ → E} [CompleteSpace E] (hf : IsSmoothLoop f) :
    Summable fun k : ℤ => ‖coef f k‖ := by
  refine Summable.of_norm_bounded_eventually (g := fun k : ℤ => |(k : ℝ)| * ‖coef f k‖)
    hf.summable_abs_mul ((Set.finite_singleton (0 : ℤ)).subset fun k hk => ?_)
  by_contra h
  refine hk ((norm_norm _).le.trans (le_mul_of_one_le_left (norm_nonneg _) ?_))
  rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
  exact Int.one_le_abs h

end FurtherTheory.Faithful.Wiener
