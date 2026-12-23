/-
The exponents of the cylinders of a setting of compactness.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderWindow
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SameTargets
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The exponents of cylinders

The covectors of a cylinder are multiplied by a power of the radius.  The exponent is not zero: a
curve that is constant along rays is constant, so its half circles have no action.  A map whose
covectors grow like a power of the radius has no energy for any target that the scalings keep.

## Main results

* `KnotContact.Compactness.IsCurve.fderivWithin_mul_I`: differentials are complex linear.
* `KnotContact.Compactness.IsSetting.exists_exponent`: the exponents are not zero.
* `KnotContact.Compactness.Target.density_eq_zero`: homogeneous maps have no energy.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R κ : ℝ} {V : Cylinders ι} {W : ℂ → Phase}
  {z : ℂ}

/-- **The differential of a curve** is complex linear. -/
theorem IsCurve.fderivWithin_mul_I {J : Phase → Phase →L[ℝ] Phase} {S D : Set ℂ} {u : ℂ → Phase}
    (hu : IsCurve J L S D u) (hJ : ∀ x ∈ punctured, ∀ v, J x (J x v) = -v) (hz : z ∈ D ∩ S)
    (v : ℂ) : fderivWithin ℝ u S z (v * Complex.I) = J (u z) (fderivWithin ℝ u S z v) := by
  have h0 : fderivWithin ℝ u S z 1 = -J (u z) (fderivWithin ℝ u S z Complex.I) :=
    eq_neg_of_add_eq_zero_left (hu.holomorphic z hz)
  have h1 : J (u z) (fderivWithin ℝ u S z 1) = fderivWithin ℝ u S z Complex.I := by
    rw [h0, map_neg, hJ _ (hu.mapsTo hz), neg_neg]
  have h2 (v : ℂ) : fderivWithin ℝ u S z v =
      v.re • fderivWithin ℝ u S z 1 + v.im • fderivWithin ℝ u S z Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg _ (by simp [Complex.re_add_im])
  rw [h2 (v * Complex.I), h2 v, map_add, map_smul, map_smul, h1, h0]
  simp [add_comm]

/-- The derivative of a homogeneous map along the rays. -/
theorem fderivWithin_self (hκ : ∀ a : ℝ, 0 < a → W (a * z) = scaleFibre (a ^ κ) (W z))
    (hW : DifferentiableWithinAt ℝ W upperHalf z) (hz : z ∈ upperHalf) :
    fderivWithin ℝ W upperHalf z z = (0, κ • (W z).2) := by
  have h1 := hW.hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun a : ℝ => (a : ℂ) * z) z (Ioi 0) 1 := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const z).hasDerivWithinAt
  rw [← one_mul z, ← Complex.ofReal_one] at h1
  have h3 := h1.comp_hasDerivWithinAt (f := fun a : ℝ => (a : ℂ) * z) 1 h2 fun a ha => by
    simpa [upperHalf] using mul_nonneg (le_of_lt ha) hz
  have h4 : HasDerivAt (fun a : ℝ => scaleFibre (a ^ κ) (W z)) (0, κ • (W z).2) 1 := by
    have h5 := (Real.hasDerivAt_rpow_const (x := 1) (p := κ) (.inl one_ne_zero)).smul_const (W z).2
    rw [Real.one_rpow, mul_one] at h5
    exact (hasDerivAt_const 1 (W z).1).prodMk h5
  have h5 := (h3.hasDerivAt (Ioi_mem_nhds one_pos)).unique (h4.congr_of_eventuallyEq
    ((eventually_gt_nhds one_pos).mono fun a ha => hκ a ha))
  simpa using h5

/-- **The exponents of cylinders** are not zero. -/
theorem IsSetting.exists_exponent (h : IsSetting 𝒯 L R V) (i : ι) : ∃ κ : ℝ, κ ≠ 0 ∧
    ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      V.map i (a * z) = scaleFibre (a ^ κ) (V.map i z) := by
  obtain ⟨κ, hκ⟩ := h.map_mul i
  refine ⟨κ, fun h0 => ?_, hκ⟩
  obtain ⟨T, hT, hu, hact⟩ := h.isBoundedCurve i
  refine h.action_ne_zero i ((hact 1 one_pos).symm.trans ?_)
  refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le Real.pi_pos.le] at ht
  have hz := halfCircle_mem zero_le_one ht 0
  have hz0 : ((0 : ℝ) : ℂ) + (1 : ℝ) * Complex.exp (t * Complex.I) ≠ 0 := by simp
  have h1 := hu.fderivWithin_mul_I (h.isFamily.apply_apply T hT) ⟨hz0, hz⟩
    (((0 : ℝ) : ℂ) + (1 : ℝ) * Complex.exp (t * Complex.I))
  have hd := hu.contDiffOn.differentiableOn (by simp) _ ⟨hz0, hz⟩
  rw [inter_comm, differentiableWithinAt_inter (hu.isOpen.mem_nhds hz0)] at hd
  rw [fderivWithin_self (fun a ha => hκ a ha _ hz hz0) hd hz, h0, zero_smul,
    show ((0, 0) : Phase) = 0 from rfl, map_zero, Complex.ofReal_zero, zero_add] at h1
  simp only [Complex.ofReal_zero, zero_add, Target.form]
  rw [h1]
  simp

namespace Target

variable {T : Target} {x : Phase}

/-- The directions of the scalings have no area for a target that the scalings keep. -/
theorem area_fibre (hT : ∀ c : ℝ, 0 < c → (T.scale c).IsSame T)
    (hw : DifferentiableAt ℝ T.weight x) (hx : x ∈ punctured) (c : ℝ) (w : Phase) :
    T.area x (0, c • x.2) w = 0 := by
  have h1 : HasDerivAt (fun a : ℝ => scaleFibre a x) ((0, x.2) : Phase) 1 := by
    have h2 := (hasDerivAt_id (1 : ℝ)).smul_const x.2
    rw [one_smul] at h2
    exact (hasDerivAt_const 1 x.1).prodMk h2
  have h2 : scaleFibre 1 x = x := by simp [scaleFibre]
  have h3 : HasDerivAt (fun a : ℝ => a * T.weight (scaleFibre a x))
      (1 * T.weight (scaleFibre 1 x) + 1 * fderiv ℝ T.weight x (0, x.2)) 1 := by
    refine (hasDerivAt_id (1 : ℝ)).mul (HasFDerivAt.comp_hasDerivAt (1 : ℝ) ?_ h1)
    rw [h2]
    exact hw.hasFDerivAt
  have h4 := h3.unique ((hasDerivAt_const (1 : ℝ) (T.weight x)).congr_of_eventuallyEq
    ((eventually_gt_nhds one_pos).mono fun a ha => (hT a ha).2 hx))
  rw [one_mul, one_mul, h2] at h4
  have h5 : fderiv ℝ T.weight x (0, x.2) = -T.weight x := by linarith
  have h6 : ((0, c • x.2) : Phase) = c • (0, x.2) := by simp
  have h7 : fderiv ℝ T.weight x (0, c • x.2) = -(c * T.weight x) := by
    rw [h6, map_smul, h5, smul_eq_mul, mul_neg]
  simp only [area, liouvillePairing, h7, inner_zero_right, real_inner_smul_left]
  ring

/-- **Homogeneous maps have no energy** for a target that the scalings keep. -/
theorem density_eq_zero (hT : ∀ c : ℝ, 0 < c → (T.scale c).IsSame T)
    (hw : DifferentiableAt ℝ T.weight (W z)) (hWz : W z ∈ punctured)
    (hκ : ∀ a : ℝ, 0 < a → W (a * z) = scaleFibre (a ^ κ) (W z))
    (hW : DifferentiableWithinAt ℝ W upperHalf z) (hz : z ∈ upperHalf) (hz0 : z ≠ 0) :
    T.density upperHalf W z = 0 := by
  have h1 := T.area_fibre hT hw hWz κ (fderivWithin ℝ W upperHalf z (z * Complex.I))
  rw [← fderivWithin_self hκ hW hz] at h1
  have h2 (v : ℂ) : fderivWithin ℝ W upperHalf z v = v.re • fderivWithin ℝ W upperHalf z 1 +
      v.im • fderivWithin ℝ W upperHalf z Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg _ (by simp [Complex.re_add_im])
  rw [h2 z, h2 (z * Complex.I)] at h1
  have h3 : Complex.normSq z * T.density upperHalf W z = 0 := by
    rw [← h1, Complex.normSq_apply]
    simp only [density, area, liouvillePairing, map_add, map_smul, smul_eq_mul, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im]
    ring
  exact (mul_eq_zero.1 h3).resolve_left (Complex.normSq_pos.2 hz0).ne'

end Target

end KnotContact.Compactness
