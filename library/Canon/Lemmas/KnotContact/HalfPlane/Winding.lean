/-
Boundary conditions on the half plane that turn, and their solvable equations.
-/
import Canon.Lemmas.KnotContact.HalfPlane.Kernel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Equations with a turning boundary line

`winding α` is `exp (α L)` with `L` a logarithm of the half plane cut off about the origin.  The
factor `winding α` turns real values on the boundary into values on lines that turn by `α π`, and
`windingPotential α` is the term of order zero of compact support that it kills.  So the equation
with that condition and that term is the equation with real boundary values.

## Main statements

* `KnotContact.winding_equation`: the conjugation.
* `KnotContact.exists_real_solution`: solutions with real boundary values and given decay.
-/

open Set Filter StableMappingClass.Moduli
open scoped ContDiff Topology ComplexConjugate
open Complex (I)

noncomputable section

namespace KnotContact

/-- A logarithm on the closed half plane, cut off about the origin. -/
def cutLog (z : ℂ) : ℂ :=
  Real.smoothTransition (‖z‖ - 1) • halfLog z

/-- The turning factor. -/
def winding (α : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (α * cutLog z)

/-- The term of order zero that the turning factor kills. -/
def windingPotential (α : ℝ) (z : ℂ) : ℂ :=
  -(α : ℂ) * (fderivWithin ℝ cutLog upperHalf z 1 + I * fderivWithin ℝ cutLog upperHalf z I)

theorem cutLog_of_two_le {z : ℂ} (h : 2 ≤ ‖z‖) : cutLog z = halfLog z := by
  rw [cutLog, Real.smoothTransition.one_of_one_le (by linarith), one_smul]

theorem cutLog_of_le_one {z : ℂ} (h : ‖z‖ ≤ 1) : cutLog z = 0 := by
  rw [cutLog, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

theorem winding_of_le_one (α : ℝ) {z : ℂ} (h : ‖z‖ ≤ 1) : winding α z = 1 := by
  simp [winding, cutLog_of_le_one h]

theorem winding_ne_zero (α : ℝ) (z : ℂ) : winding α z ≠ 0 := Complex.exp_ne_zero _

theorem winding_neg (α : ℝ) (z : ℂ) : winding (-α) z = (winding α z)⁻¹ := by
  rw [winding, winding, ← Complex.exp_neg]
  push_cast
  ring_nf

theorem contDiffOn_cutLog : ContDiffOn ℝ ∞ cutLog upperHalf := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  rcases eq_or_ne z 0 with rfl | h0
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with v hv
    exact cutLog_of_le_one (mem_ball_zero_iff.1 hv).le
  · exact (Real.smoothTransition.contDiff.contDiffAt.comp z
      ((contDiffAt_norm ℝ h0).sub contDiffAt_const)).smul
      ((((analyticAt_clog (mem_slitPlane hz h0)).contDiffAt.comp z
        (contDiffAt_const.mul contDiffAt_id)).add contDiffAt_const).restrict_scalars ℝ)

theorem contDiffOn_winding (α : ℝ) : ContDiffOn ℝ ∞ (winding α) upperHalf :=
  (Complex.contDiff_exp (𝕜 := ℝ)).comp_contDiffOn (contDiffOn_const.mul contDiffOn_cutLog)

theorem contDiffOn_windingPotential (α : ℝ) :
    ContDiffOn ℝ ∞ (windingPotential α) upperHalf := by
  have h : ∀ v : ℂ, ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ cutLog upperHalf z v) upperHalf :=
    fun v => (contDiffOn_cutLog.fderivWithin uniqueDiffOn_upperHalf (by simp)).clm_apply
      contDiffOn_const
  exact contDiffOn_const.mul ((h 1).add (contDiffOn_const.mul (h I)))

theorem windingPotential_far (α : ℝ) {z : ℂ} (hz : z ∈ upperHalf) (h : 3 ≤ ‖z‖) :
    windingPotential α z = 0 := by
  have h0 : z ≠ 0 := fun e => by simp [e] at h; linarith
  have hd : HasFDerivWithinAt cutLog
      ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ) upperHalf z := by
    refine ((hasDerivAt_halfLog hz h0).hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt.congr_of_eventuallyEq ?_ (cutLog_of_two_le (by linarith))
    have : {v : ℂ | 2 < ‖v‖} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds (show 2 < ‖z‖ by linarith)
    filter_upwards [mem_nhdsWithin_of_mem_nhds this] with v hv using cutLog_of_two_le hv.le
  rw [windingPotential, hd.fderivWithin (uniqueDiffOn_upperHalf z hz)]
  simp [← mul_assoc]

/-- The factor carries the plain equation to the one with the term of order zero. -/
theorem winding_equation (α : ℝ) (c : ℂ) {η : ℂ → ℂ} {z : ℂ} (hz : z ∈ upperHalf)
    (hη : DifferentiableWithinAt ℝ η upperHalf z) :
    fderivWithin ℝ (fun v => c * winding α v * η v) upperHalf z 1 +
        I * fderivWithin ℝ (fun v => c * winding α v * η v) upperHalf z I +
        windingPotential α z * (c * winding α z * η z) =
      c * winding α z *
        (fderivWithin ℝ η upperHalf z 1 + I * fderivWithin ℝ η upperHalf z I) := by
  have hL := ((contDiffOn_cutLog z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hG : HasFDerivWithinAt (fun v => c * winding α v)
      (c • (winding α z • ((α : ℂ) • fderivWithin ℝ cutLog upperHalf z))) upperHalf z :=
    ((hL.const_mul (α : ℂ)).cexp).const_mul c
  rw [(hG.fun_mul hη.hasFDerivWithinAt).fderivWithin (uniqueDiffOn_upperHalf z hz)]
  simp only [windingPotential, add_apply, smul_apply, smul_eq_mul]
  ring

theorem winding_ofReal (α s : ℝ) :
    winding α s = (Real.exp (α * (cutLog s).re) : ℂ) *
      Complex.exp ((α * (cutLog s).im : ℝ) * I) := by
  rw [winding, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  conv_lhs => rw [← Complex.re_add_im (cutLog s)]
  push_cast
  ring

theorem cutLog_im_pos {s : ℝ} (hs : 2 ≤ s) : (cutLog (s : ℂ)).im = 0 := by
  rw [cutLog_of_two_le (by simpa [abs_of_nonneg (show (0 : ℝ) ≤ s by linarith)] using hs)]
  have e : (s : ℂ) = Complex.exp (Real.log s : ℝ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by linarith)]
  rw [e, halfLog_exp (by simp) (by simp [Real.pi_pos.le])]
  simp

theorem cutLog_im_neg {s : ℝ} (hs : s ≤ -2) : (cutLog (s : ℂ)).im = Real.pi := by
  rw [cutLog_of_two_le (by simp [abs_of_nonpos (show s ≤ 0 by linarith)]; linarith)]
  have e : (s : ℂ) = Complex.exp ((Real.log (-s) : ℝ) + Real.pi * I) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
    simp
  rw [e, halfLog_exp (by simp [Real.pi_pos.le]) (by simp)]
  simp

/-- Far out in strip coordinates the factor is `exp (α w)`. -/
theorem isExpBound_winding (α : ℝ) (n : ℕ) :
    IsExpBound n α fun w => winding α (Complex.exp w) := by
  refine (isExpBound_exp α n).congr_far (R := 1)
    (((contDiffOn_winding α).of_le (by exact_mod_cast le_top)).comp
      (Complex.contDiff_exp (𝕜 := ℝ) (n := n)).contDiffOn mapsTo_exp_upperHalf)
    fun w hw hr => ?_
  have h2 : (2 : ℝ) ≤ ‖Complex.exp w‖ := by
    rw [Complex.norm_exp]
    linarith [Real.add_one_le_exp w.re]
  rw [winding, cutLog_of_two_le h2, halfLog_exp hw.1 hw.2]

/-- A power of `exp w + c`. -/
theorem isExpBound_pow_exp_add (c : ℂ) (m n : ℕ) :
    IsExpBound n m fun w : ℂ => (Complex.exp w + c) ^ m := by
  induction m with
  | zero => simpa using isExpBound_const n (1 : ℂ)
  | succ m ih =>
    have h1 : IsExpBound n 1 fun w : ℂ => Complex.exp w + c := by
      have := (isExpBound_exp 1 n).add ((isExpBound_const n c).mono le_rfl zero_le_one)
      simp only [Complex.ofReal_one, one_mul] at this
      exact this
    simpa [pow_succ, Nat.cast_succ] using ih.mul h1

/-- A power of the inverse of `exp w + I`. -/
theorem isExpBound_pow_inv_exp_add_I (m n : ℕ) :
    IsExpBound n (-(m : ℝ)) fun w : ℂ => ((Complex.exp w + I) ^ m)⁻¹ := by
  induction m with
  | zero => simpa using isExpBound_const n (1 : ℂ)
  | succ m ih =>
    have hne : ∀ w ∈ endStrip, Complex.exp w + I ≠ 0 := fun w hw e => by
      have h0 : 0 ≤ (Complex.exp w).im := mapsTo_exp_upperHalf hw
      have h1 := congrArg Complex.im e
      simp at h1
      linarith
    have := ih.mul (isExpBound_inv_exp_add hne n)
    rw [show -((m + 1 : ℕ) : ℝ) = -(m : ℝ) + -1 by push_cast; ring]
    simpa [pow_succ, mul_comm] using this

/-- Solutions of `∂u/∂x + i ∂u/∂y = g` with real boundary values: if `g` is below the rate `m - β`
at infinity, `1 ≤ β < 2`, there is one below the rate `m + 1 - β`. -/
theorem exists_real_solution (m : ℕ) {β : ℝ} (hβ : 1 ≤ β) (hβ2 : β < 2) {g : ℂ → ℂ}
    (hg : ContDiffOn ℝ ∞ g upperHalf)
    (hb : IsExpBelow ((m : ℝ) - β) fun w => g (Complex.exp w)) :
    ∃ η : ℂ → ℂ, ContDiffOn ℝ ∞ η upperHalf ∧ (∀ s : ℝ, (η s).im = 0) ∧
      (∀ z ∈ upperHalf,
        fderivWithin ℝ η upperHalf z 1 + I * fderivWithin ℝ η upperHalf z I = g z) ∧
      IsExpBelow ((m : ℝ) + (1 - β)) fun w => η (Complex.exp w) := by
  have hne : ∀ z ∈ upperHalf, z + I ≠ 0 := fun z (hz : 0 ≤ z.im) e => by
    have h1 := congrArg Complex.im e
    simp at h1
    linarith
  set h : ℂ → ℂ := fun z => g z * ((z + I) ^ m)⁻¹ with hh
  have hP : ∀ c : ℂ, ContDiff ℝ ∞ fun z : ℂ => (z + c) ^ m := fun c =>
    (contDiff_id.add contDiff_const).pow m
  have hs : IsSymbol β h := by
    refine ⟨hg.mul ((hP I).contDiffOn.inv fun z hz => pow_ne_zero _ (hne z hz)), ?_⟩
    simpa [h, sub_add_eq_add_sub] using hb.mul fun n => isExpBound_pow_inv_exp_add_I m n
  have hs' : IsSymbol β fun z => conj (h z) := hs.clm_comp Complex.conjCLE.toContinuousLinearMap
  set U := halfTransform (LinearIsometryEquiv.refl ℝ ℂ) h
  set V := halfTransform Complex.conjLIE fun z => conj (h z)
  have hU := contDiffOn_halfTransform .refl hβ hβ2 hs
  have hV := contDiffOn_halfTransform .conj hβ hβ2 hs'
  refine ⟨fun z => (z + I) ^ m * U z + (z + -I) ^ m * V z,
    ((hP I).contDiffOn.mul hU).add ((hP (-I)).contDiffOn.mul hV), fun s => ?_, fun z hz => ?_, ?_⟩
  · have e : V s = conj (U s) := by
      simp only [U, V, halfTransform, map_mul, ← integral_conj]
      simp [map_div₀, map_ofNat]
    simp only [e, show ((s : ℂ) + -I) = conj ((s : ℂ) + I) by simp, ← map_pow, ← map_mul]
    rw [Complex.add_conj]
    exact Complex.ofReal_im _
  · have hu := uniqueDiffOn_upperHalf z hz
    have dU := ((hU z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have dV := ((hV z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have dP : ∀ c : ℂ, HasFDerivWithinAt (fun v : ℂ => (v + c) ^ m)
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun v : ℂ => (v + c) ^ m) z)
          ).restrictScalars ℝ) upperHalf z := fun c =>
      (((differentiableAt_id.add_const c).pow m).hasDerivAt.hasFDerivAt.restrictScalars
        ℝ).hasFDerivWithinAt
    have eU := halfTransform_equation .refl hβ hβ2 hs hz
    have eV := halfTransform_equation .conj hβ hβ2 hs' hz
    rw [((dP I).fun_mul dU |>.fun_add ((dP (-I)).fun_mul dV)).fderivWithin hu]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply]
    have eg : (z + I) ^ m * h z = g z := by
      have := hne z hz
      simp only [h]
      field_simp
    linear_combination (z + I) ^ m * eU + (z + -I) ^ m * eV + eg +
      ((U z) * deriv (fun v : ℂ => (v + I) ^ m) z + (V z) * deriv (fun v : ℂ => (v + -I) ^ m) z) *
        Complex.I_mul_I
  · have hA := (isExpBelow_halfTransform .refl hβ hβ2 hs).mul fun n => isExpBound_pow_exp_add I m n
    have hB := (isExpBelow_halfTransform .conj hβ hβ2 hs').mul
      fun n => isExpBound_pow_exp_add (-I) m n
    refine (((hA.add hB).mono (by linarith)).congr fun w _ => ?_)
    simp [U, V, mul_comm]

end KnotContact

end
