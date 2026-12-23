/-
The function on the slices of a tube which is harmonic near the axis.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeModel

/-!
# The function which is harmonic near the axis

`FurtherProofs.InstantonKnot.tubePotential R` is smooth. It is a harmonic polynomial up to the
distance `R / 2` and zero from the distance `R` on. Its first derivatives are bounded by a multiple
of `R` and its Laplacian is bounded, with the same constant for every `R`.
-/

open scoped ContDiff Laplacian Topology

namespace FurtherProofs.InstantonKnot

variable {R : ℝ} {y : EuclideanSpace ℝ (Fin 3)}

theorem contDiff_tubePotential (R : ℝ) : ContDiff ℝ ∞ (tubePotential R) :=
  ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))).mul (by fun_prop)

theorem tubePotential_eq (hR : 0 < R) (hy : ‖y‖ ≤ R / 2) :
    tubePotential R y = y 0 ^ 2 / 2 - (y 1 ^ 2 + y 2 ^ 2) / 4 := by
  have h : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ R ^ 2 / 4 := by
    rw [← Fin.sum_univ_three fun i => y i ^ 2, ← EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg y]
  have h₀ : y 0 ^ 2 / R ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
  have h₁ : (y 1 ^ 2 + y 2 ^ 2) / R ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (y 0)]
  rw [tubePotential, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul, one_mul]

theorem tubePotential_eq_zero (hR : 0 < R) (hy : R ≤ ‖y‖) : tubePotential R y = 0 := by
  have h : R ^ 2 ≤ y 0 ^ 2 + (y 1 ^ 2 + y 2 ^ 2) := by
    rw [← add_assoc, ← Fin.sum_univ_three fun i => y i ^ 2, ← EuclideanSpace.real_norm_sq_eq]
    nlinarith
  have h' : 1 ≤ y 0 ^ 2 / R ^ 2 + (y 1 ^ 2 + y 2 ^ 2) / R ^ 2 := by
    rwa [← add_div, one_le_div (by positivity)]
  rw [tubePotential]
  rcases le_total (1 / 2) (y 0 ^ 2 / R ^ 2) with h₀ | h₀
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 - 4 * ((y 1 ^ 2 + y 2 ^ 2) / R ^ 2))
      (by linarith), mul_zero, zero_mul]

/-- The Laplacian vanishes up to the distance `R / 2` and from the distance `R` on. -/
theorem laplacian_tubePotential (hR : 0 < R) (hy : ¬(R / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R)) :
    Δ (tubePotential R) y = 0 := by
  rcases not_and_or.1 hy with h | h
  · let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun y =>
      2⁻¹ * y 0 ^ 2 - 4⁻¹ * (y 1 ^ 2 + y 2 ^ 2)
    have h1 : tubePotential R =ᶠ[𝓝 y] q := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (not_le.1 h)] with z hz
      exact (tubePotential_eq hR hz.le).trans (by ring)
    let p (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (p 0).smulRight (p 0) - (2⁻¹ : ℝ) • ((p 1).smulRight (p 1) + (p 2).smulRight (p 2))
    have h2 : fderiv ℝ q = L := funext fun z => by
      have hp (i : Fin 3) : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => z i) (p i) z :=
        (p i).hasFDerivAt
      have h3 := (((hp 0).pow 2).const_mul 2⁻¹).sub
        ((((hp 1).pow 2).add ((hp 2).pow 2)).const_mul 4⁻¹)
      refine h3.fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
      simp [L, p]
      ring
    rw [(InnerProductSpace.laplacian_congr_nhds h1).self_of_nhds,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
        (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp only [iteratedFDeriv_two_apply, h2, L.fderiv, Fin.sum_univ_three]
    simp [L, p]
    norm_num
  · have h1 : tubePotential R =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.1 h)] with z hz
      exact tubePotential_eq_zero hR hz.le
    rw [(InnerProductSpace.laplacian_congr_nhds h1).self_of_nhds]
    exact congrFun InnerProductSpace.laplacian_const y

/-- The functions for all `R` are one function in other units. -/
theorem tubePotential_eq_smul (hR : R ≠ 0) (y : EuclideanSpace ℝ (Fin 3)) :
    tubePotential R y = R ^ 2 • tubePotential 1 (R⁻¹ • y) := by
  have h₀ : (R⁻¹ * y 0) ^ 2 = y 0 ^ 2 / R ^ 2 := by field_simp
  have h₁ : (R⁻¹ * y 1) ^ 2 + (R⁻¹ * y 2) ^ 2 = (y 1 ^ 2 + y 2 ^ 2) / R ^ 2 := by field_simp
  simp only [tubePotential, PiLp.smul_apply, smul_eq_mul, h₀, h₁, one_pow, div_one]
  field_simp

theorem exists_tubePotential_le : ∃ C : ℝ, ∀ R > 0, ∀ y : EuclideanSpace ℝ (Fin 3),
    ‖fderiv ℝ (tubePotential R) y‖ ≤ C * R ∧ |Δ (tubePotential R) y| ≤ C := by
  have h := contDiff_tubePotential 1
  have hc : HasCompactSupport (tubePotential 1) :=
    .intro (isCompact_closedBall 0 1) fun y hy => tubePotential_eq_zero one_pos (by
      simpa using (not_le.1 fun h => hy (mem_closedBall_zero_iff.2 h)).le)
  obtain ⟨A, hA⟩ := (h.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  have h₂ : ContDiff ℝ (2 : ℕ) (tubePotential 1) := contDiff_infty.1 h 2
  obtain ⟨B, hB⟩ := (h₂.continuous_iteratedFDeriv le_rfl).bounded_above_of_compact_support
    (hc.iteratedFDeriv 2)
  refine ⟨max A (3 * B), fun R hR y => ?_⟩
  have hf : tubePotential R = fun y => R ^ 2 • tubePotential 1 (R⁻¹ • y) :=
    funext fun y => tubePotential_eq_smul hR.ne' y
  constructor
  · have h₁ : DifferentiableAt ℝ (fun y => tubePotential 1 (R⁻¹ • y)) y :=
      (h.comp (contDiff_id.const_smul R⁻¹)).differentiable (by simp) y
    rw [hf, fderiv_fun_const_smul h₁, fderiv_comp_smul, smul_smul, norm_smul,
      show R ^ 2 * R⁻¹ = R by field_simp, Real.norm_of_nonneg hR.le, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hA _).trans (le_max_left _ _)) hR.le
  · have h₁ : ContDiffAt ℝ (2 : ℕ) (fun y => tubePotential 1 (R⁻¹ • y)) y :=
      (h₂.comp (contDiff_id.const_smul R⁻¹)).contDiffAt
    let v := EuclideanSpace.basisFun (Fin 3) ℝ
    have hv (i : Fin 3) : |iteratedFDeriv ℝ 2 (tubePotential 1) (R⁻¹ • y) ![v i, v i]| ≤ B := by
      refine ((iteratedFDeriv ℝ 2 (tubePotential 1) (R⁻¹ • y)).le_opNorm _).trans ?_
      simpa [Fin.prod_univ_two, v] using hB (R⁻¹ • y)
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ v, hf]
    simp only [iteratedFDeriv_const_smul_apply' h₁, iteratedFDeriv_comp_const_smul R⁻¹ h₂]
    have e : R ^ 2 * R⁻¹ ^ 2 = 1 := by field_simp
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
      ((Finset.sum_const B).trans_le ?_))
    · rw [smul_smul, e, one_smul]
      exact hv i
    · simp

end FurtherProofs.InstantonKnot
