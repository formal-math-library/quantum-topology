/-
The Cauchy-Riemann equation on the unit disk with boundary conditions.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CauchyTransform
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The Cauchy-Riemann equation on the disk

The map `z ↦ i (1 + z) / (1 - z)` carries the unit disk to the upper half plane.  A solution of the
inhomogeneous equation in the half plane that is real on the real line gives one in the disk, times
any holomorphic function without zeros.

## Main results

* `Published2.HolomorphicPolygon.exists_weighted_solution`: solutions in the disk of the form
  `B z * N z` for a holomorphic function `B` without zeros, with `(1 - z) * N z` real on the circle.
* `Published2.HolomorphicPolygon.exists_tangent_solution`: solutions that are tangent to the circle.
-/

open scoped ContDiff Topology ComplexConjugate Real

open Complex Filter Metric Set

noncomputable section

namespace Published2.HolomorphicPolygon

/-- The map `z ↦ i (1 + z) / (1 - z)` of the disk to the upper half plane. -/
def toHalfPlane (z : ℂ) : ℂ := I * (1 + z) / (1 - z)

/-- Its inverse. -/
def toDisk (w : ℂ) : ℂ := (w - I) / (w + I)

theorem toDisk_toHalfPlane {z : ℂ} (hz : z ≠ 1) : toDisk (toHalfPlane z) = z := by
  have h : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
  unfold toDisk toHalfPlane
  rw [div_sub' h, div_add' _ _ _ h, div_div_div_cancel_right₀ h]
  rw [div_eq_iff (by ring_nf; simp)]
  ring

theorem im_toHalfPlane (z : ℂ) : (toHalfPlane z).im = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  unfold toHalfPlane
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, div_im]
  simp only [mul_im, mul_re, I_re, I_im, add_re, add_im, one_re, one_im, sub_re, sub_im,
    normSq_apply]
  rw [← sub_div]
  congr 1
  ring

theorem im_toHalfPlane_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (toHalfPlane z).im := by
  rw [im_toHalfPlane]
  have h : 1 - z ≠ 0 := sub_ne_zero.2 fun h => by simp [← h] at hz
  have := norm_pos_iff.2 h
  have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  positivity

theorem im_toHalfPlane_eq_zero {z : ℂ} (hz : ‖z‖ = 1) : (toHalfPlane z).im = 0 := by
  rw [im_toHalfPlane, hz]
  simp

theorem norm_toDisk_lt {w : ℂ} (hw : 0 < w.im) : ‖toDisk w‖ < 1 := by
  have h : w + I ≠ 0 := fun h => by
    have := congrArg im h
    simp at this
    linarith
  unfold toDisk
  rw [norm_div, div_lt_one (norm_pos_iff.2 h), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]
  nlinarith

theorem toHalfPlane_toDisk {w : ℂ} (hw : 0 < w.im) : toHalfPlane (toDisk w) = w := by
  have h : w + I ≠ 0 := fun h => by
    have := congrArg im h
    simp at this
    linarith
  unfold toDisk toHalfPlane
  have h2 : w + I - (w - I) ≠ 0 := by
    rw [show w + I - (w - I) = 2 * I by ring]
    simp
  rw [one_add_div h, one_sub_div h, mul_div_assoc', div_div_div_cancel_right₀ h, div_eq_iff h2]
  ring

theorem hasDerivAt_toHalfPlane {z : ℂ} (hz : z ≠ 1) :
    HasDerivAt toHalfPlane (2 * I / (1 - z) ^ 2) z := by
  have h : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
  have h1 : HasDerivAt (fun z : ℂ => I * (1 + z)) (I * 1) z :=
    ((hasDerivAt_id z).const_add 1).const_mul I
  have h2 : HasDerivAt (fun z : ℂ => 1 - z) (-1) z := (hasDerivAt_id z).const_sub 1
  have h3 := h1.fun_div h2 h
  rwa [show I * 1 * (1 - z) - I * (1 + z) * -1 = 2 * I by ring] at h3

theorem differentiableAt_toDisk {w : ℂ} (hw : 0 < w.im) : DifferentiableAt ℂ toDisk w := by
  have h : w + I ≠ 0 := fun h => by
    have := congrArg im h
    simp at this
    linarith
  exact (differentiableAt_id.sub_const I).fun_div (differentiableAt_id.add_const I) h

/-- The left side of the equation for a product of a holomorphic function and a function of the
half plane. -/
theorem dbar_mul_comp {A M : ℂ → ℂ} {z : ℂ} (hz : z ≠ 1) (hA : DifferentiableAt ℂ A z)
    (hM : DifferentiableAt ℝ M (toHalfPlane z)) :
    fderiv ℝ (fun z => A z * M (toHalfPlane z)) z I -
        I * fderiv ℝ (fun z => A z * M (toHalfPlane z)) z 1 =
      -I * A z * conj (2 * I / (1 - z) ^ 2) *
        (fderiv ℝ M (toHalfPlane z) 1 + I * fderiv ℝ M (toHalfPlane z) I) := by
  set c := 2 * I / (1 - z) ^ 2 with hc
  have h1 : HasFDerivAt A ((fderiv ℂ A z).restrictScalars ℝ) z :=
    hA.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt toHalfPlane
      ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ) z :=
    (hasDerivAt_toHalfPlane hz).hasFDerivAt.restrictScalars ℝ
  have h3 := h1.fun_mul (hM.hasFDerivAt.comp z h2)
  set L := fderiv ℝ M (toHalfPlane z) with hL
  have hLc : ∀ v : ℂ, L v = v.re * L 1 + v.im * L I := fun v => by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I by simp]
    rw [map_add, map_smul, map_smul]
    simp
  have hd : ∀ v : ℂ, (fderiv ℂ A z) v = v * (fderiv ℂ A z) 1 := fun v => by
    conv_lhs => rw [← mul_one v, ← smul_eq_mul, map_smul, smul_eq_mul]
  have e : ∀ v : ℂ, fderiv ℝ (fun z => A z * M (toHalfPlane z)) z v =
      A z * L (v * c) + M (toHalfPlane z) * (v * fderiv ℂ A z 1) := fun v => by
    have := DFunLike.congr_fun h3.fderiv v
    simp only [Function.comp_apply] at this
    rw [this]
    simp [hd v]
  rw [e, e, hLc (I * c), hLc (1 * c)]
  have hcc : conj c = c.re - c.im * I := by
    apply Complex.ext <;> simp
  rw [hcc]
  simp only [mul_re, mul_im, I_re, I_im, one_re, one_im]
  push_cast
  linear_combination (A z * (c.re * L I - c.im * L 1 - c.im * L I * I)) * I_sq

/-- A function smooth with compact support has a smooth primitive for the Cauchy-Riemann operator of
its sum with its mirror image, which is real on the real line and decays like `1 / |w|`. -/
theorem exists_real_solution {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ M : ℂ → ℂ, ContDiff ℝ ∞ M ∧
      (∀ w, fderiv ℝ M w 1 + I * fderiv ℝ M w I = φ w + conj (φ (conj w))) ∧
      (∀ w : ℂ, w.im = 0 → (M w).im = 0) ∧ ∃ C : ℝ, ∀ w, ‖M w‖ * (1 + ‖w‖) ≤ C := by
  obtain ⟨M, hM, heq, C, hC⟩ := FloerAnalysis.exists_dbar_eq hφ hc
  set c : ℂ →L[ℝ] ℂ := conjCLE.toContinuousLinearMap with hcdef
  have hc' : ∀ z, c z = conj z := fun z => rfl
  refine ⟨fun w => M w + c (M (c w)), hM.add (c.contDiff.comp (hM.comp c.contDiff)),
    fun w => ?_, fun w hw => ?_, C + C, fun w => ?_⟩
  · have h1 := (hM.differentiable (by simp) w).hasFDerivAt
    have h2 := (hM.differentiable (by simp) (c w)).hasFDerivAt
    have h3 : HasFDerivAt (fun w => c (M (c w))) (c.comp ((fderiv ℝ M (c w)).comp c)) w :=
      c.hasFDerivAt.comp w (h2.comp w c.hasFDerivAt)
    rw [(h1.fun_add h3).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply]
    rw [show c (1 : ℂ) = 1 by simp [hc'], show c I = -I by simp [hc'], map_neg]
    simp only [hc']
    have e := congrArg (starRingEnd ℂ) (heq (conj w))
    simp only [map_add, map_mul, conj_I, map_neg] at e ⊢
    linear_combination heq w + e
  · have : c w = w := by rw [hc', conj_eq_iff_im.2 hw]
    simp only [this, hc', add_im, conj_im]
    ring
  · have h1 := hC w
    have h2 := hC (c w)
    rw [hc', norm_conj] at h2
    have h3 : ‖M w + c (M (c w))‖ ≤ ‖M w‖ + ‖M (c w)‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [hc' (M (c w)), norm_conj]
    simp only [hc'] at h3 ⊢
    nlinarith [norm_nonneg w]

/-- **A function of the half plane on the disk.**  Divided by `1 - z`, a smooth function of the half
plane that is holomorphic near infinity and decays there is smooth at all points of the plane. -/
theorem exists_contDiff_eq_div {M : ℂ → ℂ} (hM : ContDiff ℝ ∞ M) {R C : ℝ} (hR : 0 ≤ R)
    (hd : ∀ w, R < ‖w‖ → DifferentiableAt ℂ M w) (hC : ∀ w, ‖M w‖ * (1 + ‖w‖) ≤ C) :
    ∃ N : ℂ → ℂ, ContDiff ℝ ∞ N ∧ ∀ z ≠ 1, N z = M (toHalfPlane z) / (1 - z) := by
  set f : ℂ → ℂ := fun z => M (toHalfPlane z) / (1 - z) with hf
  have hsub : ∀ {z : ℂ}, z ≠ 1 → 1 - z ≠ 0 := fun h => sub_ne_zero.2 h.symm
  have hbd : ∀ z ≠ 1, ‖f z‖ ≤ C := fun z hz => by
    have h1 := norm_pos_iff.2 (hsub hz)
    have h2 : 1 ≤ (1 + ‖toHalfPlane z‖) * ‖1 - z‖ := by
      rw [toHalfPlane, norm_div, norm_mul, norm_I, one_mul, one_add_mul, div_mul_cancel₀ _ h1.ne']
      have := norm_add_le (1 - z) (1 + z)
      rw [show 1 - z + (1 + z) = 2 by ring, RCLike.norm_two] at this
      linarith
    rw [hf]
    simp only [norm_div]
    rw [div_le_iff₀ h1]
    have h3 := hC (toHalfPlane z)
    have h4 : ‖M (toHalfPlane z)‖ ≤ ‖M (toHalfPlane z)‖ * (1 + ‖toHalfPlane z‖) * ‖1 - z‖ := by
      rw [mul_assoc]
      exact le_mul_of_one_le_right (norm_nonneg _) h2
    exact h4.trans (mul_le_mul_of_nonneg_right h3 h1.le)
  set ρ : ℝ := 1 / (R + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hfd : DifferentiableOn ℂ f (ball 1 ρ \ {1}) := fun z hz => by
    have hz1 : z ≠ 1 := hz.2
    have h1 := norm_pos_iff.2 (hsub hz1)
    have h2 : ‖1 - z‖ < ρ := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact hz.1
    have h3 : R < ‖toHalfPlane z‖ := by
      rw [toHalfPlane, norm_div, norm_mul, norm_I, one_mul, lt_div_iff₀ h1]
      have h4 := norm_add_le (1 - z) (1 + z)
      rw [show 1 - z + (1 + z) = 2 by ring, RCLike.norm_two] at h4
      have h5 : (R + 1) * ‖1 - z‖ < 1 := by
        rw [hρ, lt_div_iff₀ (by positivity)] at h2
        linarith
      linarith
    exact (((hd _ h3).comp z (hasDerivAt_toHalfPlane hz1).differentiableAt).fun_div
      ((differentiableAt_id).const_sub 1) (hsub hz1)).differentiableWithinAt
  have hb : BddAbove (norm ∘ f '' (ball 1 ρ \ {1})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hbd z hz.2
  refine ⟨Function.update f 1 (limUnder (𝓝[≠] 1) f), ?_, fun z hz => Function.update_of_ne hz _ _⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 1
  · subst hz
    exact (((differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 1 hρ0) hfd hb).contDiffOn
      isOpen_ball).contDiffAt (ball_mem_nhds 1 hρ0)).restrict_scalars ℝ
  · have h1 : ContDiffAt ℝ ∞ f z := by
      have h2 : DifferentiableOn ℂ toHalfPlane {1}ᶜ := fun z hz =>
        (hasDerivAt_toHalfPlane hz).differentiableAt.differentiableWithinAt
      have h3 : ContDiffAt ℝ ∞ toHalfPlane z :=
        ((h2.contDiffOn isOpen_compl_singleton).contDiffAt
          (isOpen_compl_singleton.mem_nhds hz)).restrict_scalars ℝ
      rw [hf]
      simp only [div_eq_mul_inv]
      exact (hM.contDiffAt.comp z h3).mul ((contDiffAt_const.sub contDiffAt_id).inv (hsub hz))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
    exact Function.update_of_ne hw _ _

/-- The polar form of `1 - exp (i t)`. -/
theorem one_sub_exp (t : ℝ) :
    1 - cexp (t * I) = (2 * Real.sin (-(t / 2)) : ℝ) * (cexp (t / 2 * I) * I) := by
  have h1 : cexp (t * I) = cexp (t / 2 * I) * cexp (t / 2 * I) := by
    rw [← exp_add]
    ring_nf
  have h2 : cexp (-(t / 2) * I) * cexp (t / 2 * I) = 1 := by
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  push_cast
  rw [h1, Complex.sin_neg, Complex.sin]
  linear_combination -h2 + (cexp (-(t / 2) * I) * cexp (t / 2 * I) -
    cexp (t / 2 * I) * cexp (t / 2 * I)) * I_sq

/-- **The equation with a weight.**  For a holomorphic function `B` without zeros in the unit disk,
the inhomogeneous equation has, for a right-hand side with compact support in the open disk, a
solution of the form `B z * N z`, where `N` is smooth and `i √z N z` real on the circle. -/
theorem exists_weighted_solution {B φ : ℂ → ℂ} (hB : DifferentiableOn ℂ B (ball 0 1))
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, B z ≠ 0) (hφ : ContDiff ℝ ∞ φ)
    (hs : ∃ r < 1, ∀ z, r < ‖z‖ → φ z = 0) :
    ∃ N : ℂ → ℂ, ContDiff ℝ ∞ N ∧ (∀ t : ℝ, (cexp (t / 2 * I) * I * N (cexp (t * I))).im = 0) ∧
      ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (fun z => B z * N z) z I -
        I * fderiv ℝ (fun z => B z * N z) z 1 = φ z := by
  classical
  obtain ⟨r, hr, hs⟩ := hs
  have hne1 : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 1 := fun z hz h => by simp [h] at hz
  set A : ℂ → ℂ := fun z => B z / (1 - z) with hAdef
  have hA : DifferentiableOn ℂ A (ball 0 1) := fun z hz => (hB z hz).fun_div
    ((differentiableWithinAt_id).const_sub 1) (sub_ne_zero.2 (hne1 z hz).symm)
  have hA0 : ∀ z ∈ ball (0 : ℂ) 1, A z ≠ 0 := fun z hz =>
    div_ne_zero (h0 z hz) (sub_ne_zero.2 (hne1 z hz).symm)
  set K : Set ℂ := toHalfPlane '' closedBall 0 r with hK
  have hne : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ 1 := fun z hz h => by
    have := mem_closedBall_zero_iff.1 hz
    rw [h, norm_one] at this
    linarith
  have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn fun z hz =>
    (hasDerivAt_toHalfPlane (hne z hz)).continuousAt.continuousWithinAt
  have hKH : K ⊆ {w | 0 < w.im} := by
    rintro _ ⟨z, hz, rfl⟩
    exact im_toHalfPlane_pos ((mem_closedBall_zero_iff.1 hz).trans_lt hr)
  set Φ : ℂ → ℂ := fun w => if 0 < w.im then
    I * φ (toDisk w) / (A (toDisk w) * conj (2 * I / (1 - toDisk w) ^ 2)) else 0 with hΦ
  have hzero : ∀ w ∉ K, Φ w = 0 := fun w hw => by
    simp only [hΦ]
    split_ifs with h
    · rw [hs (toDisk w) (not_le.1 fun h' => hw ⟨toDisk w, mem_closedBall_zero_iff.2 h',
        toHalfPlane_toDisk h⟩)]
      simp
    · rfl
  have hcd : ContDiff ℝ ∞ Φ := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ K
    · have hwH := hKH hw
      have hd : ContDiffAt ℝ ∞ toDisk w := by
        have hdo : DifferentiableOn ℂ toDisk {w | 0 < w.im} := fun w hw =>
          (differentiableAt_toDisk hw).differentiableWithinAt
        exact ((hdo.contDiffOn (isOpen_lt continuous_const continuous_im)).contDiffAt
          ((isOpen_lt continuous_const continuous_im).mem_nhds hwH)).restrict_scalars ℝ
      have hz := norm_toDisk_lt hwH
      have hz' : toDisk w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz
      have hAd : ContDiffAt ℝ ∞ A (toDisk w) :=
        ((hA.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz')).restrict_scalars ℝ
      have h1 : 1 - toDisk w ≠ 0 := sub_ne_zero.2 fun h => by simp [← h] at hz
      have hB : ContDiffAt ℝ ∞ (fun w => conj (2 * I / (1 - toDisk w) ^ 2)) w := by
        simp only [div_eq_mul_inv]
        exact conjCLE.contDiff.contDiffAt.comp w (contDiffAt_const.mul
          (((contDiffAt_const.sub hd).pow 2).inv (pow_ne_zero 2 h1)))
      have hmain : ContDiffAt ℝ ∞ (fun w => I * φ (toDisk w) /
          (A (toDisk w) * conj (2 * I / (1 - toDisk w) ^ 2))) w := by
        simp only [div_eq_mul_inv _ (A (toDisk _) * _)]
        exact (contDiffAt_const.mul (hφ.contDiffAt.comp w hd)).mul (((hAd.comp w hd).mul hB).inv
          (mul_ne_zero (hA0 _ hz') ((map_ne_zero _).2 (div_ne_zero (by simp) (pow_ne_zero 2 h1)))))
      refine hmain.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hwH] with v hv
      exact if_pos hv
    · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hw] with v hv
      exact hzero v hv
  obtain ⟨M, hM, heq, hre, C, hC⟩ := exists_real_solution hcd
    (HasCompactSupport.of_support_subset_isCompact hKc fun w hw =>
      by_contra fun h => hw (hzero w h))
  obtain ⟨R, hR, hRK⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ w, R < ‖w‖ → w ∉ K := by
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
    refine ⟨max R 0, le_max_right _ _, fun w hw hwK => ?_⟩
    exact absurd ((mem_closedBall_zero_iff.1 (hR hwK)).trans (le_max_left _ _)) (not_le.2 hw)
  obtain ⟨N, hN, hNM⟩ := exists_contDiff_eq_div hM hR (fun w hw => by
    refine differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hM.differentiable (by simp) w, ?_⟩
    have h := heq w
    rw [hzero w (hRK w hw), hzero (conj w) (hRK _ (by rwa [norm_conj])), map_zero, add_zero] at h
    rw [smul_eq_mul]
    linear_combination -I * h + fderiv ℝ M w I * I_sq) hC
  refine ⟨N, hN, fun t => ?_, fun z hz => ?_⟩
  · -- away from the point `1` by the value of `M`, there by continuity
    have h1 : ∀ t : ℝ, Real.sin (-(t / 2)) ≠ 0 → (cexp (t / 2 * I) * I * N (cexp (t * I))).im = 0 :=
      fun t ht => by
      have h2 := one_sub_exp t
      have h3 : cexp (t * I) ≠ 1 := fun h => by
        rw [h, sub_self, eq_comm, mul_eq_zero, ofReal_eq_zero] at h2
        exact h2.elim (mul_ne_zero two_ne_zero ht) (mul_ne_zero (exp_ne_zero _) I_ne_zero)
      have h4 := hre _ (im_toHalfPlane_eq_zero (norm_exp_ofReal_mul_I t))
      rw [← mul_div_cancel₀ (M _) (sub_ne_zero.2 (Ne.symm h3)), ← hNM _ h3, h2, mul_assoc,
        im_ofReal_mul] at h4
      exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero two_ne_zero ht)
    have h5 : Dense {t : ℝ | Real.sin (-(t / 2)) = 0}ᶜ := by
      refine Set.Countable.dense_compl ℝ ((countable_range fun n : ℤ => -(2 * (n * π))).mono ?_)
      intro t ht
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 ht
      exact ⟨n, by simp only [hn]; ring⟩
    have h6 : IsClosed {t : ℝ | (cexp (t / 2 * I) * I * N (cexp (t * I))).im = 0} :=
      isClosed_eq (continuous_im.comp (by fun_prop)) continuous_const
    exact h6.closure_subset_iff.2 h1 (h5 t)
  · have hz1 := mem_ball_zero_iff.1 hz
    have hz' : z ≠ 1 := hne1 z hz
    have hpos := im_toHalfPlane_pos hz1
    have he : (fun z => B z * N z) =ᶠ[𝓝 z] fun z => A z * M (toHalfPlane z) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz'] with v hv
      rw [hNM v hv, hAdef]
      ring
    rw [he.fderiv_eq, dbar_mul_comp hz' ((hA z hz).differentiableAt (isOpen_ball.mem_nhds hz))
      (hM.differentiable (by simp) _), heq _]
    have h1 : 1 - z ≠ 0 := sub_ne_zero.2 hz'.symm
    have h2 : conj (2 * I / (1 - z) ^ 2) ≠ 0 :=
      (map_ne_zero _).2 (div_ne_zero (by simp) (pow_ne_zero 2 h1))
    have h4 : Φ (conj (toHalfPlane z)) = 0 := if_neg (by rw [conj_im]; linarith)
    rw [h4, map_zero, add_zero]
    simp only [hΦ, if_pos hpos, toDisk_toHalfPlane hz']
    generalize conj (2 * I / (1 - z) ^ 2) = D at h2
    have h3 := hA0 z hz
    field_simp
    simp

/-- **Solutions tangent to the circle.**  For a right-hand side with compact support in the open
disk the inhomogeneous equation has a smooth solution whose values on the unit circle are tangent to
it. -/
theorem exists_tangent_solution {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∃ r < 1, ∀ z, r < ‖z‖ → φ z = 0) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ (∀ z, ‖z‖ = 1 → (g z * conj z).re = 0) ∧
      ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ g z I - I * fderiv ℝ g z 1 = φ z := by
  set B : ℂ → ℂ := fun z => (1 - z) ^ 3 * (-I) with hB
  have hBd : Differentiable ℂ B :=
    ((differentiable_const _).sub differentiable_id).pow 3 |>.mul_const _
  obtain ⟨N, hN, hre, heq⟩ := exists_weighted_solution (B := B) hBd.differentiableOn
    (fun z hz => mul_ne_zero (pow_ne_zero 3 (sub_ne_zero.2 fun h => by simp [← h] at hz)) (by simp))
    hφ hs
  refine ⟨fun z => B z * N z, (hBd.contDiff.restrict_scalars ℝ).mul hN, fun z hz => ?_, heq⟩
  have h1 : ((1 - z) * N z).im = 0 := by
    have h := hre z.arg
    rw [← norm_mul_exp_arg_mul_I z, hz, ofReal_one, one_mul, one_sub_exp, mul_assoc,
      im_ofReal_mul, h, mul_zero]
  have h2 : (1 - z) * N z = ((1 - z) * N z).re := Complex.ext (by simp) (by simp [h1])
  have h3 : z * conj z = 1 := by rw [mul_conj, normSq_eq_norm_sq, hz]; simp
  have h4 : B z * N z * conj z = -I * ((2 * z.re - 2) * ((1 - z) * N z).re : ℝ) := by
    have h5 : z + conj z = 2 * z.re := by rw [add_conj]; push_cast; ring
    have h6 : B z * N z * conj z = -I * ((1 - z) ^ 2 * conj z) * ((1 - z) * N z) := by
      rw [hB]
      ring
    rw [h6, h2]
    push_cast
    simp only [ofReal_re]
    linear_combination (-I * ((1 - z) * N z).re) * (h5 + (z - 2) * h3)
  rw [h4]
  simp

/-- The quadratic interpolation of a vector that is tangent to the circle at one point is tangent to
it everywhere. -/
theorem re_interpolation {a b c z s : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hz : ‖z‖ = 1) (hab : a ≠ b) (hac : a ≠ c) (hs : (s * conj a).re = 0) :
    (s * ((z - b) * (z - c) / ((a - b) * (a - c))) * conj z).re = 0 := by
  have hinv : ∀ w : ℂ, ‖w‖ = 1 → w ≠ 0 ∧ conj w = w⁻¹ := fun w hw => by
    have h0 : w ≠ 0 := norm_pos_iff.1 (by rw [hw]; exact one_pos)
    refine ⟨h0, eq_inv_of_mul_eq_one_left ?_⟩
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, hw]
    simp
  obtain ⟨ha0, ha'⟩ := hinv a ha
  obtain ⟨hb0, hb'⟩ := hinv b hb
  obtain ⟨hc0, hc'⟩ := hinv c hc
  obtain ⟨hz0, hz'⟩ := hinv z hz
  have h1 := sub_ne_zero.2 hab
  have h2 := sub_ne_zero.2 hac
  set R := (z - b) * (z - c) * z⁻¹ / ((a - b) * (a - c) * a⁻¹) with hR
  have hreal : conj R = R := by
    have h3 : a⁻¹ - b⁻¹ ≠ 0 := sub_ne_zero.2 fun h => hab (inv_injective h)
    have h4 : a⁻¹ - c⁻¹ ≠ 0 := sub_ne_zero.2 fun h => hac (inv_injective h)
    rw [hR]
    simp only [map_div₀, map_mul, map_sub, map_inv₀, ha', hb', hc', hz', inv_inv]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    ring
  have h5 : s * ((z - b) * (z - c) / ((a - b) * (a - c))) * conj z = R.re * (s * conj a) := by
    rw [← (conj_eq_iff_re.1 hreal).symm, hR, ha', hz']
    field_simp
  rw [h5, re_ofReal_mul, hs, mul_zero]

/-- The same, with the solution zero at three given points of the circle. -/
theorem exists_tangent_solution_vanishing {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∃ r < 1, ∀ z, r < ‖z‖ → φ z = 0) {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧
      (∀ z, ‖z‖ = 1 → (g z * conj z).re = 0) ∧ g a = 0 ∧ g b = 0 ∧ g c = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ g z I - I * fderiv ℝ g z 1 = φ z := by
  obtain ⟨g, hg, ht, heq⟩ := exists_tangent_solution hφ hs
  set q : ℂ → ℂ := fun z => g a * ((z - b) * (z - c) / ((a - b) * (a - c))) +
    g b * ((z - a) * (z - c) / ((b - a) * (b - c))) +
    g c * ((z - a) * (z - b) / ((c - a) * (c - b))) with hq
  have hqd : Differentiable ℂ q := by
    have h : ∀ v w k l : ℂ, Differentiable ℂ fun z : ℂ => k * ((z - v) * (z - w) / l) :=
      fun v w k l => ((((differentiable_id.sub_const v).mul
        (differentiable_id.sub_const w)).div_const l).const_mul k)
    exact ((h _ _ _ _).add (h _ _ _ _)).add (h _ _ _ _)
  have h1 := sub_ne_zero.2 hab
  have h2 := sub_ne_zero.2 hac
  have h3 := sub_ne_zero.2 hbc
  have h1' := sub_ne_zero.2 hab.symm
  have h2' := sub_ne_zero.2 hac.symm
  have h3' := sub_ne_zero.2 hbc.symm
  refine ⟨fun z => g z - q z, hg.sub (hqd.contDiff.restrict_scalars ℝ), fun z hz => ?_, ?_, ?_, ?_,
    fun z hz => ?_⟩
  · rw [sub_mul (g z), sub_re, ht z hz]
    simp only [hq]
    rw [add_mul, add_mul, add_re, add_re, re_interpolation ha hb hc hz hab hac (ht a ha),
      re_interpolation hb ha hc hz hab.symm hbc (ht b hb),
      re_interpolation hc ha hb hz hac.symm hbc.symm (ht c hc)]
    simp
  · simp [hq, h1, h2]
  · simp [hq, h1', h3]
  · simp [hq, h2', h3']
  · have hqz : ∀ v : ℂ, fderiv ℝ q z v = v * deriv q z := fun v => by
      rw [((hqd z).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
      simp
    rw [fderiv_fun_sub (hg.differentiable (by simp) z) ((hqd z).restrictScalars ℝ)]
    simp only [sub_apply, hqz]
    rw [← heq z hz]
    ring

/-- A function that is holomorphic in the disk and continuous up to the circle, with imaginary
values there, is constant. -/
theorem eq_const_of_re_eq_zero {k : ℂ → ℂ} (hk : DiffContOnCl ℂ k (ball 0 1))
    (hre : ∀ z, ‖z‖ = 1 → (k z).re = 0) :
    ∃ r : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, k z = r * I := by
  have hb : Bornology.IsBounded (ball (0 : ℂ) 1) := isBounded_ball
  have hfr : ∀ w ∈ frontier (ball (0 : ℂ) 1), (k w).re = 0 := fun w hw => hre w <| by
    rwa [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
  have key : ∀ z ∈ ball (0 : ℂ) 1, (k z).re = 0 := fun z hz => by
    have h : ∀ c : ℝ, ‖cexp (c * k z)‖ ≤ 1 := fun c =>
      norm_le_of_forall_mem_frontier_norm_le hb
        (Complex.differentiable_exp.comp_diffContOnCl (hk.const_smul (c : ℂ)))
        (fun w hw => by simp [norm_exp, hfr w hw]) (subset_closure hz)
    have h1 := h 1
    have h2 := h (-1)
    simp only [norm_exp, re_ofReal_mul, Real.exp_le_one_iff] at h1 h2
    linarith
  have hd : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℂ k z = 0 := fun z hz => by
    have hd := (hk.differentiableOn z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    have h0 : HasFDerivAt (fun w => (k w).re)
        (reCLM.comp ((fderiv ℂ k z).restrictScalars ℝ)) z :=
      reCLM.hasFDerivAt.comp z (hd.hasFDerivAt.restrictScalars ℝ)
    have h1 : HasFDerivAt (fun w => (k w).re) (0 : ℂ →L[ℝ] ℝ) z :=
      (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw => key w hw)
    have e : ∀ v : ℂ, (fderiv ℂ k z v).re = 0 := fun v => DFunLike.congr_fun (h0.unique h1) v
    refine ContinuousLinearMap.ext fun w => Complex.ext (e w) ?_
    have e1 := e (-I * w)
    rw [← smul_eq_mul, map_smul, smul_eq_mul, neg_mul, neg_re, I_mul_re, neg_neg] at e1
    exact e1
  obtain ⟨c, hc⟩ := isOpen_ball.exists_is_const_of_fderiv_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected hk.differentiableOn hd
  have hc0 : c.re = 0 := by
    rw [← hc 0 (mem_ball_self one_pos)]
    exact key 0 (mem_ball_self one_pos)
  refine ⟨c.im, fun z hz => ?_⟩
  have h1 : EqOn k (fun _ => c) (closedBall 0 1) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact EqOn.of_subset_closure (fun z hz => hc z hz) hk.continuousOn continuousOn_const
      subset_closure subset_rfl
  rw [h1 hz]
  exact Complex.ext (by simp [hc0]) (by simp)

/-- A function that is holomorphic in the disk and continuous up to the circle, where it is tangent
to it, is an infinitesimal automorphism of the disk. -/
theorem eq_quadratic_of_tangent {h : ℂ → ℂ} (hh : DiffContOnCl ℂ h (ball 0 1))
    (ht : ∀ z, ‖z‖ = 1 → (h z * conj z).re = 0) :
    ∃ r : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, h z = h 0 - conj (h 0) * z ^ 2 + r * I * z := by
  have h0 : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 one_pos
  have hd : DiffContOnCl ℂ (fun z => dslope h 0 z + conj (h 0) * z) (ball 0 1) := by
    refine DiffContOnCl.add ⟨(Complex.differentiableOn_dslope h0).2 hh.differentiableOn, ?_⟩
      (differentiable_id.const_mul _).diffContOnCl
    exact (continuousOn_dslope (Filter.mem_of_superset h0 subset_closure)).2
      ⟨hh.continuousOn, hh.differentiableOn.differentiableAt h0⟩
  obtain ⟨r, hr⟩ := eq_const_of_re_eq_zero hd fun z hz => by
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [hz]; exact one_pos)
    have hz' : conj z = z⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [mul_comm, mul_conj, normSq_eq_norm_sq, hz]
      simp
    have h1 := ht z hz
    have h2 : dslope h 0 z + conj (h 0) * z =
        h z * conj z + (conj (h 0) * z - conj (conj (h 0) * z)) := by
      rw [dslope_of_ne _ hz0, slope_def_field, map_mul, conj_conj, hz']
      field_simp
      ring
    rw [h2, add_re, h1, sub_re, conj_re]
    simp
  refine ⟨r, fun z hz => ?_⟩
  have h1 := hr z hz
  by_cases hz0 : z = 0
  · simp [hz0]
  · simp only [dslope_of_ne _ hz0, slope_def_field, sub_zero] at h1
    field_simp at h1
    linear_combination h1

end Published2.HolomorphicPolygon

end
