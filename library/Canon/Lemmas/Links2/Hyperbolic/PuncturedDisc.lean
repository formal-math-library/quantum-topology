import Canon.Lemmas.Links2.Hyperbolic.ImmersedCurve
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Mathlib.Analysis.Complex.Periodic

/-!
# The punctured disc as a quotient of the half-plane

The map `z ↦ exp (2πiz)` makes the punctured unit disc the quotient of the half-plane by the
integral translations.  The file also describes the group that the opposite of the unit translation
generates in `SL(2, ℝ)`.
-/

open UpperHalfPlane Manifold Function.Periodic
open TopologicalSpace (Opens)
open scoped Manifold ContDiff MatrixGroups

namespace Teichmuller

/-- The unit disc without its centre. -/
def puncturedDisc : Opens ℂ :=
  ⟨{w | w ≠ 0 ∧ ‖w‖ < 1}, isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)⟩

/-- The projection `z ↦ exp (2πiz)` of the half-plane to the punctured disc. -/
noncomputable def cuspProj (z : ℍ) : puncturedDisc :=
  ⟨qParam 1 z, qParam_ne_zero z, norm_qParam_lt_one one_pos z.im_pos⟩

/-- The coordinate of the half-plane is a local diffeomorphism. -/
theorem isLocalDiffeomorph_coe : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((↑) : ℍ → ℂ) := fun z =>
  isLocalDiffeomorphAt_of_symm_contMDiffOn (chartAt ℂ z) contMDiffOn_chart contMDiffOn_chart_symm
    (mem_chart_source ℂ z)

/-- The derivative of `z ↦ exp (2πiz)`. -/
theorem hasDerivAt_qParam (z : ℂ) :
    HasDerivAt (qParam 1) (2 * Real.pi * Complex.I * qParam 1 z) z := by
  unfold qParam
  have := ((hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I)).div_const (1 : ℝ) |>.cexp
  simpa [mul_comm] using this

/-- The projection to the punctured disc is a local diffeomorphism. -/
theorem isLocalDiffeomorph_cuspProj : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ cuspProj :=
  isLocalDiffeomorph_codRestrict_opens (f := fun z : ℍ => qParam 1 z) (fun z =>
    (isLocalDiffeomorph_coe z).comp _ _ (isLocalDiffeomorphAt_of_analyticAt
      (differentiable_qParam.analyticAt _) (by
        rw [(hasDerivAt_qParam z).deriv]
        simp [Real.pi_ne_zero, qParam_ne_zero]))) puncturedDisc fun z => (cuspProj z).2

/-- The projection covers the punctured disc. -/
theorem surjective_cuspProj : Function.Surjective cuspProj := fun ⟨w, hw0, hw1⟩ => by
  refine ⟨⟨invQParam 1 w, ?_⟩, Subtype.ext (qParam_right_inv one_ne_zero hw0)⟩
  rw [im_invQParam]
  exact mul_pos_of_neg_of_neg (by simp [neg_div, Real.pi_pos])
    (Real.log_neg (norm_pos_iff.2 hw0) hw1)

/-- The fibres of the projection are the orbits of the integral translations. -/
theorem cuspProj_eq_iff (z w : ℍ) : cuspProj z = cuspProj w ↔ ∃ n : ℤ, (w : ℂ) = z + n := by
  have h0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [eq_comm, Subtype.ext_iff]
  change Complex.exp _ = Complex.exp _ ↔ _
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ⟨fun h => mul_left_cancel₀ h0 ?_, fun h => ?_⟩
  · simp only [Complex.ofReal_one, div_one] at h
    rw [h]
    ring
  · rw [h]
    simp only [Complex.ofReal_one, div_one]
    ring

/-- The powers of the opposite of the unit translation. -/
theorem neg_trans_zpow (n : ℤ) : (-trans 1) ^ n = if Even n then trans n else -trans n := by
  split_ifs with h
  · rw [h.neg_zpow, trans_zpow, mul_one]
  · rw [(Int.not_even_iff_odd.1 h).neg_zpow, trans_zpow, mul_one]

/-- The powers of the opposite of the unit translation act as translations. -/
theorem neg_trans_zpow_smul (n : ℤ) (z : ℍ) : (((-trans 1) ^ n • z : ℍ) : ℂ) = z + n := by
  rw [neg_trans_zpow]
  split_ifs
  · rw [trans_smul_coe, Complex.ofReal_intCast]
  · rw [neg_smul_eq, trans_smul_coe, Complex.ofReal_intCast]

/-- The even translations are powers of the opposite of the unit translation. -/
theorem trans_mem_zpowers_iff (n : ℤ) : trans n ∈ Subgroup.zpowers (-trans 1) ↔ Even n := by
  refine ⟨fun ⟨m, hm⟩ => ?_, fun h => ⟨n, by simp [neg_trans_zpow, h]⟩⟩
  have h1 : (-trans 1) ^ m = trans n := hm
  rw [neg_trans_zpow] at h1
  split_ifs at h1 with h
  · have h2 := congrArg (fun A : SL(2, ℝ) => A 0 1) h1
    simp only [trans_apply] at h2
    exact Int.cast_injective h2 ▸ h
  · have h2 := congrArg (fun A : SL(2, ℝ) => A 1 1) h1
    norm_num [trans_apply] at h2

/-- The opposites of the odd translations are powers of the opposite of the unit translation. -/
theorem neg_trans_mem_zpowers_iff (n : ℤ) :
    -trans n ∈ Subgroup.zpowers (-trans 1) ↔ ¬ Even n := by
  refine ⟨fun ⟨m, hm⟩ => ?_, fun h => ⟨n, by simp [neg_trans_zpow, h]⟩⟩
  have h1 : (-trans 1) ^ m = -trans n := hm
  rw [neg_trans_zpow] at h1
  split_ifs at h1 with h
  · have h2 := congrArg (fun A : SL(2, ℝ) => A 1 1) h1
    norm_num [trans_apply] at h2
  · have h2 := congrArg (fun A : SL(2, ℝ) => A 0 1) (neg_injective h1)
    simp only [trans_apply] at h2
    exact Int.cast_injective h2 ▸ h

/-- The derivative of the projection in polar coordinates. -/
theorem deriv_qParam_eq (z : ℍ) : 2 * Real.pi * Complex.I * qParam 1 z =
    ((2 * Real.pi * Real.exp (-(2 * Real.pi * z.im)) : ℝ) : ℂ) *
      (Circle.exp (Real.pi / 2 + 2 * Real.pi * z.re) : ℂ) := by
  have h1 : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have h2 : 2 * Real.pi * Complex.I * z / (1 : ℝ) = ((-(2 * Real.pi * z.im) : ℝ) : ℂ) +
      ((2 * Real.pi * z.re : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp, h1, Circle.coe_exp, qParam, h2,
    Complex.exp_add]
  push_cast
  ring

end Teichmuller
