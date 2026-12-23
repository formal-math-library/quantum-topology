/-
Nondegenerate potentials that are no start of an elliptic deformation, and functions on the
cylinder that are no admitted fields.
-/
import Canon.FloerApplications.TaubesIsomorphism.EndOperator
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Non-examples for potentials and fields of ends

A potential `z ↦ q z` with continuous `q` is nondegenerate where `exp (i ∫₀¹ q) ≠ 1`.  Three such
potentials have no elliptic deformation: one is not symmetric, one not periodic, one not smooth.
A field of period `2π` in the angle and one with a kink are no admitted fields of the cylinder.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set

noncomputable section

namespace GaugeAnalysis

open FarFloer.Taubes

/-- The potential `z ↦ q t z` is nondegenerate where `exp (i ∫₀¹ q) ≠ 1`. -/
theorem isNondegeneratePotential_smul {q : ℝ → ℂ} (hq : Continuous q)
    (h : Complex.exp (Complex.I * ∫ t in (0 : ℝ)..1, q t) ≠ 1) :
    IsNondegeneratePotential fun t => q t • ContinuousLinearMap.id ℝ ℂ := by
  intro ξ hd hp he
  have hz : ∀ t, HasDerivAt
      (fun t => Complex.exp (-Complex.I * ∫ u in (0 : ℝ)..t, q u) * ξ t) 0 t := fun t => by
    have h1 := (((hq.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul (-Complex.I)).cexp).fun_mul
      (hd t).hasDerivAt
    have h2 := he t
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at h2
    refine h1.congr_deriv ?_
    linear_combination (Complex.exp (-Complex.I * ∫ u in (0 : ℝ)..t, q u) * -Complex.I) * h2 +
      (Complex.exp (-Complex.I * ∫ u in (0 : ℝ)..t, q u) * deriv ξ t) * Complex.I_mul_I
  have hc : ∀ t, Complex.exp (-Complex.I * ∫ u in (0 : ℝ)..t, q u) * ξ t = ξ 0 := fun t => by
    simpa using is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
      (fun t => (hz t).deriv) t 0
  have h1 := hc 1
  rw [show ξ 1 = ξ 0 by simpa using hp 0, neg_mul, Complex.exp_neg] at h1
  have h0 : ξ 0 = 0 := by
    by_contra h0
    exact h (inv_eq_one.1 ((mul_eq_right₀ h0).1 h1))
  funext t
  simpa [h0, Complex.exp_ne_zero] using hc t

/-- An exponential `exp (i θ)` with `0 < Re θ < 2π` is not one. -/
theorem exp_I_mul_ne_one {θ : ℂ} (h0 : 0 < θ.re) (h1 : θ.re < 2 * Real.pi) :
    Complex.exp (Complex.I * θ) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have h2 := congrArg Complex.im hn
  simp at h2
  rcases le_or_gt n 0 with h' | h'
  · have : (n : ℝ) ≤ 0 := Int.cast_nonpos.2 h'
    nlinarith [Real.two_pi_pos]
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h'
    nlinarith [Real.two_pi_pos]

/-- The constant potential `π + i`. -/
theorem isNondegeneratePotential_skew :
    IsNondegeneratePotential fun _ =>
      ((Real.pi : ℂ) + Complex.I) • ContinuousLinearMap.id ℝ ℂ :=
  isNondegeneratePotential_smul continuous_const (exp_I_mul_ne_one
    (by simp [Real.pi_pos]) (by simp; linarith [Real.pi_pos]))

/-- Non-example: it is complex linear but not symmetric, so it has no elliptic deformation. -/
theorem not_isEllipticDeformation_skew (P : ℝ → ℝ → ℂ →L[ℝ] ℂ) :
    ¬ IsEllipticDeformation P fun _ =>
      ((Real.pi : ℂ) + Complex.I) • ContinuousLinearMap.id ℝ ℂ := by
  rintro ⟨h0, -, h, -⟩
  have hs := (h 0 ⟨le_rfl, zero_le_one⟩).2.2.1 0 1 Complex.I
  rw [h0] at hs
  simp [Complex.inner] at hs
  linarith

/-- The ramp `π / 2 + t` as a potential. -/
theorem isNondegeneratePotential_ramp :
    IsNondegeneratePotential fun t =>
      ((Real.pi / 2 + t : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ := by
  refine isNondegeneratePotential_smul (q := fun t => ((Real.pi / 2 + t : ℝ) : ℂ)) (by fun_prop)
    (exp_I_mul_ne_one ?_ ?_) <;>
  · rw [intervalIntegral.integral_ofReal, Complex.ofReal_re, intervalIntegral.integral_add
      intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
    simp
    linarith [Real.two_le_pi]

/-- Non-example: it is symmetric and complex linear but not periodic, so it has no elliptic
deformation. -/
theorem not_isEllipticDeformation_ramp (P : ℝ → ℝ → ℂ →L[ℝ] ℂ) :
    ¬ IsEllipticDeformation P fun t =>
      ((Real.pi / 2 + t : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ := by
  rintro ⟨h0, -, h, -⟩
  have hp := (h 0 ⟨le_rfl, zero_le_one⟩).2.1 0
  rw [h0] at hp
  have := congrArg (fun L : ℂ →L[ℝ] ℂ => (L 1).re) hp
  simp at this

/-- The absolute sine of `π t` has no derivative at zero. -/
theorem not_differentiableAt_abs_sin :
    ¬ DifferentiableAt ℝ (fun t => |Real.sin (Real.pi * t)|) 0 := fun h => by
  have hs : HasDerivAt (fun t => Real.sin (Real.pi * t)) Real.pi 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul Real.pi).sin
  have hp := h.hasDerivAt.hasDerivWithinAt (s := Icc 0 1)
  have hn := h.hasDerivAt.hasDerivWithinAt (s := Icc (-1) 0)
  have ep : HasDerivWithinAt (fun t => |Real.sin (Real.pi * t)|) Real.pi (Icc 0 1) 0 :=
    hs.hasDerivWithinAt.congr (fun t ht => abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [ht.1, Real.pi_pos]) (by nlinarith [ht.2, Real.pi_pos]))) (by simp)
  have en : HasDerivWithinAt (fun t => |Real.sin (Real.pi * t)|) (-Real.pi) (Icc (-1) 0) 0 :=
    hs.neg.hasDerivWithinAt.congr (fun t ht => abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (by nlinarith [ht.2, Real.pi_pos]) (by nlinarith [ht.1, Real.pi_pos]))) (by simp)
  have h1 := (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ hp ep
  have h2 := (uniqueDiffOn_Icc (show (-1 : ℝ) < 0 by norm_num) 0
    ⟨by norm_num, le_rfl⟩).eq_deriv _ hn en
  linarith [Real.pi_pos]

/-- The kinked loop `π + |sin π t|` as a potential. -/
theorem isNondegeneratePotential_kink :
    IsNondegeneratePotential fun t =>
      ((Real.pi + |Real.sin (Real.pi * t)| : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ := by
  have hc : Continuous fun t : ℝ => Real.pi + |Real.sin (Real.pi * t)| := by fun_prop
  refine isNondegeneratePotential_smul
    (q := fun t => ((Real.pi + |Real.sin (Real.pi * t)| : ℝ) : ℂ)) (by fun_prop)
    (exp_I_mul_ne_one ?_ ?_) <;> rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  · exact intervalIntegral.intervalIntegral_pos_of_pos (hc.intervalIntegrable _ _)
      (fun t => by positivity) zero_lt_one
  · refine lt_of_le_of_lt (intervalIntegral.integral_mono_on zero_le_one
      (hc.intervalIntegrable _ _) intervalIntegrable_const fun t _ =>
        (show Real.pi + |Real.sin (Real.pi * t)| ≤ Real.pi + 1 by
          linarith [Real.abs_sin_le_one (Real.pi * t)])) ?_
    simp
    linarith [Real.two_le_pi]

/-- Non-example: it is symmetric, periodic and complex linear but not smooth, so it has no
elliptic deformation. -/
theorem not_isEllipticDeformation_kink (P : ℝ → ℝ → ℂ →L[ℝ] ℂ) :
    ¬ IsEllipticDeformation P fun t =>
      ((Real.pi + |Real.sin (Real.pi * t)| : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ := by
  rintro ⟨h0, -, h, -⟩
  have hd := (h 0 ⟨le_rfl, zero_le_one⟩).1
  rw [h0] at hd
  have h1 : Differentiable ℝ fun t : ℝ => Complex.reCLM
      ((((Real.pi + |Real.sin (Real.pi * t)| : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ) 1) - Real.pi :=
    ((Complex.reCLM.contDiff.comp (hd.clm_apply contDiff_const)).differentiable (by simp)).sub_const
      _
  exact not_differentiableAt_abs_sin (by simpa using h1 0)

/-- Non-example: a field of period `2π` in the angle is not admitted. -/
theorem sin_notMem_cylinderFields :
    (fun s t => ((Real.smoothTransition (-s) * Real.sin t : ℝ) : ℂ)) ∉ cylinderFields := by
  rintro ⟨-, hp, -, -⟩
  have h := congrArg Complex.re (hp (-1) 0)
  simp [Real.smoothTransition.one_of_one_le] at h
  exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])).ne' h

/-- Non-example: a field with a kink is not admitted. -/
theorem kink_notMem_cylinderFields :
    (fun s t => ((Real.smoothTransition (-s) * |Real.sin (Real.pi * t)| : ℝ) : ℂ)) ∉
      cylinderFields := by
  rintro ⟨h, -, -, -⟩
  have h1 : Differentiable ℝ fun t : ℝ =>
      Complex.reCLM ((Real.smoothTransition (-(-1)) * |Real.sin (Real.pi * t)| : ℝ) : ℂ) :=
    (Complex.reCLM.contDiff.comp (h.comp (contDiff_prodMk_right (-1 : ℝ)))).differentiable (by simp)
  exact not_differentiableAt_abs_sin (by
    simpa [Real.smoothTransition.one_of_one_le] using h1 0)

end GaugeAnalysis

end
