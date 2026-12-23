/-
The inner coordinates of a pushed handle along a copy of its core.
-/
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.HandlePieces

/-!
# The inner coordinates along a copy of the core

Along a copy `y ↦ (y, b)` of the core the first inner coordinate is a radial change of the plane
that keeps the orientation and covers a disc, and for real `b` it is stationary in the imaginary
direction of the second coordinate.  So the pushed copy is a flat copy of the core of the target,
with the same orientation and the same imaginary normal.

## Main results

* `Kirby.ExoticTrace.det_fderiv_fst_core_pos`: the orientation.
* `Kirby.ExoticTrace.fderiv_fst_core_vertical`: the normal.
* `Kirby.ExoticTrace.exists_fst_core_eq`: the disc.
-/

open Set Metric Function Filter
open scoped Topology ContDiff

noncomputable section

namespace Kirby.ExoticTrace

variable {s δ : ℝ}

/-- The first inner coordinate is smooth. -/
theorem contDiff_fst_core (s δ : ℝ) : ContDiff ℝ ∞ fun q : ℂ × ℂ => (core s δ q).1 :=
  contDiff_iff_contDiffAt.2 fun q => contDiffAt_fst.comp q (contDiffAt_core s δ q)

/-- **The first inner coordinate keeps the orientation of the core.** -/
theorem det_fderiv_fst_core_pos (hs : 0 < s) (hs1 : s < 1) (hδ : 0 < δ) (b : ℂ) {w : ℂ}
    (hw : ‖w‖ < 2) : 0 < (fderiv ℝ (fun y => (core s δ (y, b)).1) w).det := by
  set κ : ℂ → ℂ := fun y => (core s δ (y, b)).1
  have hκ : ContDiff ℝ ∞ κ := (contDiff_fst_core s δ).comp (contDiff_id.prodMk contDiff_const)
  have hne : ∀ y : ℂ, ‖y‖ < 2 → (fderiv ℝ κ y).det ≠ 0 := fun y hy => by
    have h : HasFDerivAt (fun x => core s δ (x, b))
        ((fderiv ℝ (core s δ) (y, b)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) y :=
      HasFDerivAt.comp (g := core s δ) y
        ((contDiffAt_core s δ (y, b)).differentiableAt (by simp)).hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) y b)
    have h' : HasFDerivAt (fun x => core s δ (x, b)) ((fderiv ℝ κ y).prod 0) y :=
      ((hκ.differentiable (by simp) y).hasFDerivAt.prodMk (hasFDerivAt_const (δ • b) y))
        |>.congr_of_eventuallyEq (.of_forall fun _ => rfl)
    have hi : Injective (fderiv ℝ κ y) := fun u u' huu => by
      refine LinearMap.inl_injective (R := ℝ) (M₂ := ℂ)
        ((bijective_fderiv_core hs hs1 hδ (q := (y, b)) hy).1 ?_)
      have e := DFunLike.congr_fun (h.unique h') u
      have e' := DFunLike.congr_fun (h.unique h') u'
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, huu] at e e'
      exact e.trans e'.symm
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (fderiv ℝ κ y).toLinearMap
      ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ κ y).toLinearMap)).1 hi⟩)).ne_zero
  have h0 : (fderiv ℝ κ 0).det = 1 := by
    have he : κ =ᶠ[𝓝 0] id := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
      exact congrArg Prod.fst (core_of_le s δ (q := (y, b)) (mem_ball_zero_iff.1 hy).le)
    rw [he.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨y, hy, hy0⟩ := (convex_ball (0 : ℂ) 2).isPreconnected.intermediate_value
    (mem_ball_zero_iff.2 hw) (mem_ball_self two_pos)
    (ContinuousLinearMap.continuous_det.comp (hκ.continuous_fderiv (by simp))).continuousOn
    ⟨hle, by rw [comp_apply, h0]; exact zero_le_one⟩
  exact hne y (mem_ball_zero_iff.1 hy) hy0

/-- **At a real second coordinate the first one is stationary in the imaginary direction.** -/
theorem fderiv_fst_core_vertical (s δ : ℝ) (w : ℂ) {b : ℂ} (hb : b.im = 0) :
    fderiv ℝ (fun q => (core s δ q).1) (w, b) (0, Complex.I) = 0 := by
  set h : ℝ → ℂ := fun t => (core s δ (w, b + t • Complex.I)).1
  have hl : HasDerivAt (fun t : ℝ => ((w, b + t • Complex.I) : ℂ × ℂ)) (0, Complex.I) 0 :=
    (hasDerivAt_const (0 : ℝ) w).prodMk
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add b)
  have hd : HasDerivAt h (fderiv ℝ (fun q => (core s δ q).1) (w, b) (0, Complex.I)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := fun q => (core s δ q).1) (0 : ℝ)
      ((contDiff_fst_core s δ).differentiable (by simp) (w, b)).hasFDerivAt hl (by simp)
  have he : (fun t => h (-t)) = h := funext fun t => by
    have e : ‖δ • (b + (-t) • Complex.I)‖ = ‖δ • (b + t • Complex.I)‖ := by
      rw [norm_smul, norm_smul, Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
      simp [hb]
    simp only [h, core, rounding, e]
  have hn : HasDerivAt h (-fderiv ℝ (fun q => (core s δ q).1) (w, b) (0, Complex.I)) 0 := by
    have h2 := hd.scomp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) (by simp)
    rw [comp_def, he] at h2
    simpa using h2
  exact self_eq_neg.1 (hd.unique hn)

/-- **The first inner coordinate covers the disc** whose radius is the image of that of the
circle of depth `1/2`. -/
theorem exists_fst_core_eq (s δ : ℝ) (b : ℂ) {a : ℝ} (ha : 0 ≤ a) (had : depth s a = 1 / 2)
    {w : ℂ} (hw : ‖w‖ ≤ 2 - (√(1 + ‖δ • b‖ ^ 2))⁻¹ / 2) :
    ∃ y : ℂ, ‖y‖ ≤ a ∧ (core s δ (y, b)).1 = w := by
  have hR0 : 2 - rounding (depth s 0) (δ • b) = 0 := by
    rw [depth_of_le s (by norm_num), rounding_of_ge _ (by norm_num)]
    ring
  have hRa : 2 - rounding (depth s a) (δ • b) = 2 - (√(1 + ‖δ • b‖ ^ 2))⁻¹ / 2 := by
    rw [had, rounding_of_le _ (by norm_num)]
    ring
  have hc : Continuous fun r => 2 - rounding (depth s r) (δ • b) :=
    continuous_const.sub (contDiff_rounding.continuous.comp
      ((contDiff_depth s).continuous.prodMk continuous_const))
  obtain ⟨r, hr, hre⟩ := intermediate_value_Icc ha hc.continuousOn
    (show ‖w‖ ∈ Icc _ _ by rw [hR0, hRa]; exact ⟨norm_nonneg w, hw⟩)
  rcases eq_or_ne w 0 with rfl | hw0
  · exact ⟨0, by simpa using ha, by simp [core]⟩
  have hr0 : r ≠ 0 := fun h => by
    rw [h] at hre
    exact hw0 (norm_eq_zero.1 (hre.symm.trans hR0))
  have hn : ‖(r / ‖w‖) • w‖ = r := norm_div_norm_smul hw0 hr.1
  refine ⟨(r / ‖w‖) • w, hn.trans_le hr.2, ?_⟩
  show ((2 - rounding (depth s ‖(r / ‖w‖) • w‖) (δ • b)) / ‖(r / ‖w‖) • w‖) • (r / ‖w‖) • w =
    w
  rw [hn, show 2 - rounding (depth s r) (δ • b) = ‖w‖ from hre, smul_smul,
    div_mul_div_comm, mul_comm ‖w‖ r,
    div_self (mul_ne_zero hr0 (norm_ne_zero_iff.2 hw0)), one_smul]

end Kirby.ExoticTrace

end
