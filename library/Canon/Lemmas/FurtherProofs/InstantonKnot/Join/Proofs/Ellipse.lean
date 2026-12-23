/-
The inside of an ellipse about the slit.
-/
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ellipses about the slit

The double covering of the plane carries large circles to ellipses about the slit.  The inside of
such an ellipse is a disc: outside a circle the covering continues to a diffeomorphism of the plane.

## Main result

* `FurtherProofs.InstantonKnot.Join.exists_ellipse`: the diffeomorphism.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Real MeasureTheory Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

/-- A bounded smooth function which continues `x ↦ x⁻¹`. -/
private theorem exists_inv_extension : ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ x ≥ 1, k x = x⁻¹) ∧
    ∀ x ≥ 0, |k x| ≤ 5 ∧ |deriv k x| * x ≤ 2 := by
  let m (x : ℝ) : ℝ := smoothTransition (2 * x - 1) * (x ^ 2)⁻¹
  have hm0 {x : ℝ} (hx : x ≤ 2⁻¹) : m x = 0 :=
    mul_eq_zero_of_left (smoothTransition.zero_of_nonpos (by linarith)) _
  have hm : ContDiff ℝ ∞ m := contDiff_iff_contDiffAt.2 fun x => by
    rcases lt_or_ge x 2⁻¹ with h | h
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((eventually_le_nhds h).mono fun y hy => hm0 hy)
    · exact ((smoothTransition.contDiff.comp (by fun_prop)).contDiffAt).mul
        ((contDiffAt_id.pow 2).inv (pow_ne_zero 2 (by positivity)))
  have hm1 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ m x ∧ m x * x ≤ 2 ∧ m x ≤ 4 := by
    have h1 : 0 ≤ m x := mul_nonneg (smoothTransition.nonneg _) (by positivity)
    rcases le_total x 2⁻¹ with h | h
    · simp [hm0 h]
    have h2 : x * x⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have h3 : x⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos h
    have h4 : 0 < x⁻¹ := by positivity
    have h5 : m x ≤ x⁻¹ * x⁻¹ := by
      refine (mul_le_of_le_one_left (by positivity) (smoothTransition.le_one _)).trans_eq ?_
      rw [sq, mul_inv]
    exact ⟨h1, by nlinarith, by nlinarith⟩
  have hd (x : ℝ) : HasDerivAt (fun x => 1 - ∫ y in (1 : ℝ)..x, m y) (-m x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hm.continuous.intervalIntegrable 1 x)
      hm.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
        hm.continuous.continuousAt).const_sub 1
  have h1 (x : ℝ) (hx : x ≥ 1) : 1 - ∫ y in (1 : ℝ)..x, m y = x⁻¹ := by
    have h2 : ∫ y in (1 : ℝ)..x, m y = -x⁻¹ - -(1 : ℝ)⁻¹ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => -y⁻¹) (fun y hy => ?_)
        (hm.continuous.intervalIntegrable 1 x)
      rw [uIcc_of_le hx] at hy
      have h3 : m y = (y ^ 2)⁻¹ := by
        rw [← one_mul (y ^ 2)⁻¹,
          ← smoothTransition.one_of_one_le (x := 2 * y - 1) (by linarith [hy.1])]
      rw [h3, ← neg_neg (y ^ 2)⁻¹]
      exact (hasDerivAt_inv (by linarith [hy.1])).neg
    rw [h2]
    ring
  refine ⟨fun x => 1 - ∫ y in (1 : ℝ)..x, m y, contDiff_infty_iff_deriv.2
    ⟨fun x => (hd x).differentiableAt, ?_⟩, h1, fun x hx => ⟨?_, ?_⟩⟩
  · rw [show deriv _ = _ from funext fun x => (hd x).deriv]
    exact hm.neg
  · beta_reduce
    rcases le_total 1 x with h | h
    · rw [h1 x h, abs_of_pos (by positivity)]
      exact (inv_le_one_of_one_le₀ h).trans (by norm_num)
    · have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := x) (f := m)
        (C := 4) fun y hy => by
          rw [uIoc_of_ge h] at hy
          obtain ⟨h3, -, h4⟩ := hm1 y (hx.trans hy.1.le)
          rwa [norm_of_nonneg h3]
      rw [norm_eq_abs, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 h)] at h2
      have h3 := abs_le.1 h2
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨h3, h4, -⟩ := hm1 x hx
    rw [(hd x).deriv, abs_neg, abs_of_nonneg h3]
    exact h4

/-- **The inside of an ellipse** about the slit is a disc. -/
theorem exists_ellipse : ∃ ψ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, ∀ z : ℂ, exp (-(2 * π)) ≤ ‖z‖ →
    ψ z = fold ((exp (4 * π) : ℝ) * z) := by
  obtain ⟨k, hk, hk1, hkb⟩ := exists_inv_extension
  set A := exp (4 * π) with hA
  have hA0 : 0 < A := exp_pos _
  have hA1 : 10 ≤ A := by linarith [add_one_le_exp (4 * π), pi_gt_three]
  let g (z : ℂ) : ℂ := (-(A⁻¹ * k (A * ‖z‖ ^ 2))) • conj z
  have hg : ContDiff ℝ ∞ g := (contDiff_const.mul
    (hk.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))).neg.smul Complex.conjCLE.contDiff
  have hL : LipschitzWith (9 / 10) g := by
    refine lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable (by simp)) fun z => ?_
    have h1 := (((((hk.differentiable (by simp) (A * ‖z‖ ^ 2)).hasDerivAt.comp_hasFDerivAt z
      ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul A)).const_mul A⁻¹).neg).smul
        Complex.conjCLE.hasFDerivAt)
    rw [← NNReal.coe_le_coe, coe_nnnorm, show fderiv ℝ g z = _ from h1.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun v => ?_
    obtain ⟨h2, h3⟩ := hkb (A * ‖z‖ ^ 2) (by positivity)
    have h4 := abs_real_inner_le_norm z v
    have h5 : 0 ≤ |deriv k (A * ‖z‖ ^ 2)| := abs_nonneg _
    have h6 : A⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) hA1
    change ‖(-(A⁻¹ * k (A * ‖z‖ ^ 2))) • conj v +
      (-(A⁻¹ * (deriv k (A * ‖z‖ ^ 2) * (A * (2 • inner ℝ z v))))) • conj z‖ ≤ (9 / 10 : ℝ) * ‖v‖
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, RCLike.norm_conj, RCLike.norm_conj, norm_neg, norm_neg, nsmul_eq_mul]
    simp only [norm_mul, norm_eq_abs, abs_inv, abs_of_pos hA0, Nat.cast_ofNat, abs_two]
    have h7 : A⁻¹ * A = 1 := inv_mul_cancel₀ hA0.ne'
    calc A⁻¹ * |k (A * ‖z‖ ^ 2)| * ‖v‖ +
          A⁻¹ * (|deriv k (A * ‖z‖ ^ 2)| * (A * (2 * |inner ℝ z v|))) * ‖z‖
        ≤ A⁻¹ * |k (A * ‖z‖ ^ 2)| * ‖v‖ +
          A⁻¹ * (|deriv k (A * ‖z‖ ^ 2)| * (A * (2 * (‖z‖ * ‖v‖)))) * ‖z‖ := by gcongr
      _ = A⁻¹ * (|k (A * ‖z‖ ^ 2)| + 2 * (|deriv k (A * ‖z‖ ^ 2)| * (A * ‖z‖ ^ 2))) * ‖v‖ := by ring
      _ ≤ 10⁻¹ * (5 + 2 * 2) * ‖v‖ := by gcongr
      _ = 9 / 10 * ‖v‖ := by ring
  refine ⟨(SmoothPerturbation.diffeomorph g hL (by norm_num) hg).trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (A / 2) (by positivity))).toDiffeomorph,
    fun z hz => ?_⟩
  change (A / 2) • (z + g z) = _
  have hz1 : 1 ≤ A * ‖z‖ ^ 2 := by
    have h1 : A * exp (-(2 * π)) ^ 2 = 1 := by
      rw [hA, ← exp_nat_mul, ← exp_add, exp_eq_one_iff]
      push_cast
      ring
    rw [← h1]
    gcongr
  simp only [g]
  rw [hk1 _ hz1, fold, Complex.inv_def]
  have hz0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ((exp_pos _).trans_le hz).ne'
  have hA' : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hA0.ne'
  simp [Complex.normSq_eq_norm_sq, abs_of_pos hA0]
  field_simp
  ring

end FurtherProofs.InstantonKnot.Join
