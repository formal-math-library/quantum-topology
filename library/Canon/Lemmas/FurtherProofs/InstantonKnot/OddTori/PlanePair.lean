/-
Harmonic pairs over the unit square.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Bivector
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Growth
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Square
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Harmonic pairs over the unit square

A connection on the plane and two sections with periodic scalar products are given.  If they are a
harmonic pair, that is a solution of the equation of Cauchy and Riemann, then their covariant
derivatives are bounded by the curvature.

## Main results

* `FurtherProofs.InstantonKnot.norm_sq_le_add_of_form`: the square of a section along a line.
* `FurtherProofs.InstantonKnot.setIntegral_norm_sq_le_of_pair`: harmonic pairs.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory
open FurtherProofs.PropertyP.Local (formCurvature)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {α : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℍ[ℝ]} {u v : ℝ × ℝ → ℍ[ℝ]} {du dv : ℝ × ℝ → ℝ × ℝ → ℍ[ℝ]}
  (hα : ContDiff ℝ ∞ α) (hu : ContDiff ℝ ∞ u)
  (hdu : ∀ z w, fderiv ℝ u z w + ⁅α z w, u z⁆ = du z w)

include hα hu hdu in
/-- **The square of a section along a line** changes by the integral of the covariant derivative. -/
theorem norm_sq_le_add_of_form (z w : ℝ × ℝ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : ‖u (z + b • w)‖ ^ 2 ≤ ‖u (z + a • w)‖ ^ 2 +
      ∫ s in (0 : ℝ)..1, 2 * (‖u (z + s • w)‖ * ‖du (z + s • w) w‖) := by
  have hu' := hu.continuous_fderiv (by simp)
  have hu0 := hu.continuous
  have hα0 := hα.continuous
  have h1 (s : ℝ) : HasDerivAt (fun s => ‖u (z + s • w)‖ ^ 2)
      (2 * ⟪u (z + s • w), fderiv ℝ u (z + s • w) w⟫) s :=
    ((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id s).smul_const w).const_add z)).norm_sq
  have h2 (s : ℝ) : ‖2 * ⟪u (z + s • w), fderiv ℝ u (z + s • w) w⟫‖ ≤
      2 * (‖u (z + s • w)‖ * ‖du (z + s • w) w‖) := by
    have h4 := inner_lie_left (α (z + s • w) w) (u (z + s • w)) (u (z + s • w))
    rw [real_inner_comm] at h4
    have h5 := inner_add_right (𝕜 := ℝ) (u (z + s • w)) (fderiv ℝ u (z + s • w) w)
      ⁅α (z + s • w) w, u (z + s • w)⁆
    rw [hdu] at h5
    rw [norm_mul, Real.norm_two, show ⟪u (z + s • w), fderiv ℝ u (z + s • w) w⟫ =
      ⟪u (z + s • w), du (z + s • w) w⟫ by linarith]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) zero_le_two
  have h3 : Continuous fun s : ℝ => 2 * (‖u (z + s • w)‖ * ‖du (z + s • w) w‖) := by
    simp only [← hdu, Ring.lie_def]
    fun_prop
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun s _ => h1 s)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have h5 := intervalIntegral.norm_integral_le_abs_of_norm_le (μ := volume) (a := a) (b := b)
    (.of_forall h2) (h3.intervalIntegrable _ _)
  have h6 (s : ℝ) : 0 ≤ 2 * (‖u (z + s • w)‖ * ‖du (z + s • w) w‖) := by positivity
  rw [← uIcc_of_le zero_le_one] at ha hb
  have h7 := intervalIntegral.abs_integral_mono_interval (μ := volume)
    (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc ha hb)) (ae_of_all _ h6)
    (h3.intervalIntegrable _ _)
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun s _ => h6 s)] at h7
  linarith [(le_abs_self _).trans (h5.trans h7)]

include hα hu in
/-- The derivative of the scalar product of a covariant derivative and a section. -/
private theorem exists_hasFDerivAt_inner (hv : ContDiff ℝ ∞ v) (w z : ℝ × ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun y => ⟪fderiv ℝ u y w + ⁅α y w, u y⁆, v y⟫) L z ∧ ∀ e,
      L e = ⟪fderiv ℝ (fderiv ℝ u) z e w + ⁅fderiv ℝ α z e w, u z⁆ + ⁅α z w, fderiv ℝ u z e⁆,
        v z⟫ + ⟪fderiv ℝ u z w + ⁅α z w, u z⁆, fderiv ℝ v z e⟫ := by
  have hd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ × ℝ → X}
      (hf : ContDiff ℝ ∞ f) : HasFDerivAt f (fderiv ℝ f z) z :=
    (hf.differentiable (by simp) z).hasFDerivAt
  have h1 : HasFDerivAt (fun y => fderiv ℝ u y w) ((fderiv ℝ (fderiv ℝ u) z).flip w) z := by
    simpa using (hd (hu.fderiv_right (m := ∞) (by simp))).clm_apply (hasFDerivAt_const w z)
  have h2 : HasFDerivAt (fun y => α y w) ((fderiv ℝ α z).flip w) z := by
    simpa using (hd hα).clm_apply (hasFDerivAt_const w z)
  refine ⟨_, (h1.add ((h2.mul' (hd hu)).sub ((hd hu).mul' h2))).inner ℝ (hd hv), fun e => ?_⟩
  refine (add_comm _ _).trans (congrArg₂ (· + ·) (congrArg (⟪·, v z⟫) ?_) rfl)
  change fderiv ℝ (fderiv ℝ u) z e w + (α z w * fderiv ℝ u z e + fderiv ℝ α z e w * u z -
    (u z * fderiv ℝ α z e w + fderiv ℝ u z e * α z w)) = _
  simp only [Ring.lie_def]
  abel

variable (hv : ContDiff ℝ ∞ v) (hdv : ∀ z w, fderiv ℝ v z w + ⁅α z w, v z⁆ = dv z w)
  (h1 : ∀ t, ⟪du (1, t) (0, 1), v (1, t)⟫ = ⟪du (0, t) (0, 1), v (0, t)⟫)
  (h2 : ∀ s, ⟪du (s, 1) (1, 0), v (s, 1)⟫ = ⟪du (s, 0) (1, 0), v (s, 0)⟫)
include hα hu hdu hv hdv h1 h2

/-- The integral identity of two sections. -/
private theorem setIntegral_pair :
    ∫ z in Icc 0 1, (⟪⁅formCurvature α z (1, 0) (0, 1), u z⁆, v z⟫ +
      (⟪du z (0, 1), dv z (1, 0)⟫ - ⟪du z (1, 0), dv z (0, 1)⟫)) = 0 := by
  choose L hL hLe using exists_hasFDerivAt_inner hα hu hv
  simp only [hdu] at hL hLe
  have h3 (z : ℝ × ℝ) : ⟪⁅formCurvature α z (1, 0) (0, 1), u z⁆, v z⟫ +
      (⟪du z (0, 1), dv z (1, 0)⟫ - ⟪du z (1, 0), dv z (0, 1)⟫) =
      L (0, 1) z (1, 0) + (-L (1, 0) z) (0, 1) := by
    have h4 : IsSymmSndFDerivAt ℝ u z :=
      hu.contDiffAt.isSymmSndFDerivAt (by simpa using ENat.LEInfty.out)
    have h5 (a b c : ℍ[ℝ]) : ⟪b, ⁅a, c⁆⟫ = -⟪⁅a, b⁆, c⟫ := by rw [inner_lie_left, neg_neg]
    have h6 (a b c d p q r s : ℍ[ℝ]) : ⁅c - d + ⁅a, b⁆, p⁆ - ⁅a, q + ⁅b, p⁆⁆ + ⁅b, r + ⁅a, p⁆⁆ =
        s + ⁅c, p⁆ + ⁅b, r⁆ - (s + ⁅d, p⁆ + ⁅a, q⁆) := by
      simp only [Ring.lie_def]
      noncomm_ring
    have h7 := congrArg (⟪·, v z⟫) (h6 (α z (1, 0)) (α z (0, 1)) (fderiv ℝ α z (1, 0) (0, 1))
      (fderiv ℝ α z (0, 1) (1, 0)) (u z) (fderiv ℝ u z (0, 1)) (fderiv ℝ u z (1, 0))
      (fderiv ℝ (fderiv ℝ u) z (1, 0) (0, 1)))
    rw [inner_add_left, inner_sub_left, inner_sub_left, hdu, hdu] at h7
    rw [neg_apply, hLe, hLe, h4.eq (0, 1) (1, 0), ← hdv, ← hdv, inner_add_right, inner_add_right,
      h5 (α z (1, 0)), h5 (α z (0, 1)), formCurvature]
    linarith
  have hc : Continuous fun z => ⟪⁅formCurvature α z (1, 0) (0, 1), u z⁆, v z⟫ +
      (⟪du z (0, 1), dv z (1, 0)⟫ - ⟪du z (1, 0), dv z (0, 1)⟫) := by
    have hF := PropertyP.continuous_formCurvature hα (1, 0) (0, 1)
    have hα0 := hα.continuous
    have hu0 := hu.continuous
    have hv0 := hv.continuous
    have hu' := hu.continuous_fderiv (by simp)
    have hv' := hv.continuous_fderiv (by simp)
    simp only [← hdu, ← hdv, Ring.lie_def]
    fun_prop
  have hL' (w : ℝ × ℝ) : Continuous fun y => ⟪du y w, v y⟫ :=
    continuous_iff_continuousAt.2 fun z => (hL w z).continuousAt
  have h4 := integral_divergence_prod_Icc_of_hasFDerivAt_of_le _ _ (L (0, 1))
    (fun z => -L (1, 0) z) 0 1 (by simp) (hL' (0, 1)).continuousOn (hL' (1, 0)).neg.continuousOn
    (fun x _ => hL (0, 1) x) (fun x _ => (hL (1, 0) x).neg)
    (by simpa only [h3] using hc.continuousOn.integrableOn_compact isCompact_Icc)
  simp only [h3]
  refine h4.trans ?_
  simp [h1, h2]

/-- **Harmonic pairs**: their covariant derivatives are bounded by the curvature. -/
theorem setIntegral_norm_sq_le_of_pair {r : ℝ} (hr : 0 < r)
    (hr1 : ∀ z, r • du z (1, 0) = -dv z (0, 1)) (hr2 : ∀ z, du z (0, 1) = r • dv z (1, 0)) :
    ∫ z in Icc 0 1, (r * ‖du z (1, 0)‖ ^ 2 + r⁻¹ * ‖du z (0, 1)‖ ^ 2) ≤
      ∫ z in Icc 0 1, 2 * (‖formCurvature α z (1, 0) (0, 1)‖ * (‖u z‖ * ‖v z‖)) := by
  have hF := PropertyP.continuous_formCurvature hα (1, 0) (0, 1)
  have hα0 := hα.continuous
  have hu0 := hu.continuous
  have hv0 := hv.continuous
  have hdu0 (w : ℝ × ℝ) : Continuous fun z => du z w := by
    have hu' := hu.continuous_fderiv (by simp)
    simp only [← hdu, Ring.lie_def]
    fun_prop
  have hi {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Icc 0 1) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have h3 (z : ℝ × ℝ) : ⟪du z (0, 1), dv z (1, 0)⟫ - ⟪du z (1, 0), dv z (0, 1)⟫ =
      r * ‖du z (1, 0)‖ ^ 2 + r⁻¹ * ‖du z (0, 1)‖ ^ 2 := by
    rw [← neg_eq_iff_eq_neg.2 (hr1 z), (inv_smul_eq_iff₀ hr.ne').2 (hr2 z) |>.symm, inner_neg_right,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have h4 := setIntegral_pair hα hu hdu hv hdv h1 h2
  have hc : Continuous fun z => ⟪⁅formCurvature α z (1, 0) (0, 1), u z⁆, v z⟫ := by
    simp only [Ring.lie_def]
    fun_prop
  simp only [h3] at h4
  rw [integral_add (hi hc) (hi (by fun_prop))] at h4
  rw [eq_neg_of_add_eq_zero_right h4, ← integral_neg]
  refine integral_mono (hi hc.neg) (hi (by fun_prop)) fun z => (neg_le_abs _).trans ?_
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h5 := mul_le_mul_of_nonneg_right
    (PropertyP.Local.norm_lie_le (formCurvature α z (1, 0) (0, 1)) (u z)) (norm_nonneg (v z))
  linarith

end FurtherProofs.InstantonKnot
