/-
The angle of a field from a reference angle to which its codes lean.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Fields
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Angles near a reference

A code leans to an angle `φ` if it makes an acute angle with the direction of `φ`.  The codes that
lean to `φ` form a convex cone, and each of them has exactly one angle less than a quarter turn
away from `φ`.  So a field whose codes lean to a continuous reference has an angle, and two such
fields have the same angle where their codes and references agree.

## Main definitions and results

* `Lasagna.TwistModel.Leans c φ`, `Lasagna.TwistModel.nearAngle c φ`: the cone and the angle.
* `Lasagna.TwistModel.hasAngle_nearAngle`: the angle of a field.
-/

open scoped ContDiff Topology
open Set Function

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

variable {c d : ℂ} {φ ψ : ℝ}

/-- The vector `c` makes an acute angle with the direction of `φ`. -/
def Leans (c : ℂ) (φ : ℝ) : Prop := 0 < c.re * Real.sin φ + c.im * Real.cos φ

/-- The angle of `c` that is nearest to `φ`. -/
def nearAngle (c : ℂ) (φ : ℝ) : ℝ :=
  φ + Complex.arg ⟨c.re * Real.sin φ + c.im * Real.cos φ,
    c.re * Real.cos φ - c.im * Real.sin φ⟩

theorem Leans.congr (h : Leans c φ) (e : angleDir φ = angleDir ψ) : Leans c ψ := by
  have hs : Real.sin φ = Real.sin ψ := by simpa [angleDir] using congrArg Complex.re e
  have hc : Real.cos φ = Real.cos ψ := by simpa [angleDir] using congrArg Complex.im e
  rwa [Leans, ← hs, ← hc]

theorem leans_smul_angleDir {r : ℝ} (hr : 0 < r) (φ : ℝ) : Leans (r • angleDir φ) φ := by
  simp only [Leans, angleDir, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  nlinarith [Real.sin_sq_add_cos_sq φ]

/-- Stretching the first coordinate of a vector of angle `φ` keeps it leaning to `φ`. -/
theorem leans_stretch {g r : ℝ} (hg : 0 < g) (hr : 0 < r) (h : c = r • angleDir φ) :
    Leans ⟨g * c.re, c.im⟩ φ := by
  subst h
  simp only [Leans, angleDir, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  rcases eq_or_ne (Real.cos φ) 0 with h0 | h0
  · rw [h0]
    have := Real.sin_sq_add_cos_sq φ
    rw [h0] at this
    nlinarith [mul_pos hg hr]
  · nlinarith [mul_pos hg hr, mul_pos hr (pow_two_pos_of_ne_zero h0), sq_nonneg (Real.sin φ),
      mul_nonneg (mul_pos hg hr).le (sq_nonneg (Real.sin φ))]

/-- The leaning vectors form a convex cone. -/
theorem Leans.mix (hc : Leans c φ) (hd : Leans d φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Leans ((1 - t) • c + t • d) φ := by
  simp only [Leans, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul] at *
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h
    linarith
  · nlinarith [mul_pos h hd, mul_nonneg (sub_nonneg.2 ht.2) hc.le]

/-- A leaning vector has the near angle. -/
theorem exists_eq_smul_nearAngle (h : Leans c φ) :
    ∃ r : ℝ, 0 < r ∧ c = r • angleDir (nearAngle c φ) := by
  set z : ℂ := ⟨c.re * Real.sin φ + c.im * Real.cos φ, c.re * Real.cos φ - c.im * Real.sin φ⟩
    with hz
  have hre : z.re = c.re * Real.sin φ + c.im * Real.cos φ := rfl
  have him : z.im = c.re * Real.cos φ - c.im * Real.sin φ := rfl
  have hz0 : z ≠ 0 := fun e => by
    have := congrArg Complex.re e
    rw [hre, Complex.zero_re] at this
    exact h.ne' this
  refine ⟨‖z‖, norm_pos_iff.2 hz0, ?_⟩
  have e : nearAngle c φ = φ + Complex.arg z := rfl
  rw [e, angleDir, Real.sin_add, Real.cos_add]
  have h1 : ‖z‖ * Real.cos z.arg = z.re := Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * Real.sin z.arg = z.im := Complex.norm_mul_sin_arg z
  have hsc := Real.sin_sq_add_cos_sq φ
  apply Complex.ext
  · simp only [Complex.real_smul, Complex.re_ofReal_mul]
    linear_combination -(Real.sin φ) * h1 - Real.cos φ * h2 - Real.sin φ * hre - Real.cos φ * him -
      c.re * hsc
  · simp only [Complex.real_smul, Complex.im_ofReal_mul]
    linear_combination -(Real.cos φ) * h1 + Real.sin φ * h2 - Real.cos φ * hre + Real.sin φ * him -
      c.im * hsc

/-- The near angle follows whole turns of the reference. -/
theorem nearAngle_add_int_mul (c : ℂ) (φ : ℝ) (n : ℤ) :
    nearAngle c (φ + 2 * Real.pi * n) = nearAngle c φ + 2 * Real.pi * n := by
  simp only [nearAngle, show 2 * Real.pi * (n : ℝ) = n * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  ring

/-- **The angle from a reference**: a field whose codes lean to a continuous reference has the
near angle. -/
theorem hasAngle_nearAngle {G : Slice → ℝ} (hG : ContDiff ℝ ∞ G) {N : Slice → ℂ × ℂ}
    (hN : ContinuousOn N (window G)) {f : Slice → ℝ} (hf : ContinuousOn f (window G))
    (h : ∀ q ∈ window G, Leans (code G q (N q)) (f q)) :
    HasAngle G N fun q => nearAngle (code G q (N q)) (f q) := by
  refine ⟨?_, fun q hq => exists_eq_smul_nearAngle (h q hq)⟩
  have hcode : ContinuousOn (fun q => code G q (N q)) (window G) := by
    simp only [code_apply]
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (((hG.continuous_fderiv (by simp)).continuousOn.clm_apply
        (proj.continuous.comp_continuousOn hN)).prodMk (height.continuous.comp_continuousOn hN))
  intro q hq
  have hz : ContinuousWithinAt (fun q => (⟨(code G q (N q)).re * Real.sin (f q) +
      (code G q (N q)).im * Real.cos (f q), (code G q (N q)).re * Real.cos (f q) -
        (code G q (N q)).im * Real.sin (f q)⟩ : ℂ)) (window G) q :=
    (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      ((((Complex.continuous_re.comp_continuousOn hcode).mul
            (Real.continuous_sin.comp_continuousOn hf)).add
          ((Complex.continuous_im.comp_continuousOn hcode).mul
            (Real.continuous_cos.comp_continuousOn hf))).prodMk
        (((Complex.continuous_re.comp_continuousOn hcode).mul
            (Real.continuous_cos.comp_continuousOn hf)).sub
          ((Complex.continuous_im.comp_continuousOn hcode).mul
            (Real.continuous_sin.comp_continuousOn hf))))) q hq
  refine (hf q hq).add ((Complex.continuousAt_arg ?_).comp_continuousWithinAt hz)
  exact Or.inl (h q hq)

end Lasagna.TwistModel

end
