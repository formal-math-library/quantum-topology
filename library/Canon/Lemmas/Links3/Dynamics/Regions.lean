/-
The unit ball of the space, and an ellipse and two lines in the plane.
-/
import Canon.Lemmas.Links3.Dynamics.Fields
import Canon.Lemmas.Links3.Dynamics.Trajectory
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# The unit ball, an ellipse and two lines

The closed unit ball of `ℝ³` is the region `ballHeight ≥ 0`, the region inside an ellipse in `ℝ²` is
`ellipseHeight ≥ 0`.  The linear saddle enters the ball where `ballDivision` is negative and leaves
it where it is positive; between, its trajectories touch the ball from outside.
-/

open Filter Set
open scoped ContDiff Manifold Topology

namespace Published3.Dynamics

/-- The function `1 - x² - y² - z²`, which is nonnegative on the closed unit ball. -/
def ballHeight (x : ℝ × ℝ × ℝ) : ℝ :=
  1 - x.1 ^ 2 - x.2.1 ^ 2 - x.2.2 ^ 2

/-- The function `y² + z² - x²`. -/
def ballDivision (x : ℝ × ℝ × ℝ) : ℝ :=
  x.2.1 ^ 2 + x.2.2 ^ 2 - x.1 ^ 2

/-- The function `4 - x² - 4 y²`, which is nonnegative inside an ellipse. -/
def ellipseHeight (x : ℝ × ℝ) : ℝ :=
  4 - x.1 ^ 2 - 4 * x.2 ^ 2

/-- The function `x y`. -/
def ellipseDivision (x : ℝ × ℝ) : ℝ :=
  x.1 * x.2

/-- The velocity of the rotation of the plane. -/
def rotation (x : ℝ × ℝ) : ℝ × ℝ :=
  (-x.2, x.1)

theorem contDiff_ballHeight : ContDiff ℝ ∞ ballHeight := by
  unfold ballHeight
  fun_prop

theorem contDiff_ballDivision : ContDiff ℝ ∞ ballDivision := by
  unfold ballDivision
  fun_prop

theorem contDiff_ellipseHeight : ContDiff ℝ ∞ ellipseHeight := by
  unfold ellipseHeight
  fun_prop

theorem contDiff_ellipseDivision : ContDiff ℝ ∞ ellipseDivision := by
  unfold ellipseDivision
  fun_prop

theorem contDiff_rotation : ContDiff ℝ ∞ rotation := by
  unfold rotation
  fun_prop

theorem fderiv_ballHeight (x w : ℝ × ℝ × ℝ) : fderiv ℝ ballHeight x w =
    -2 * (x.1 * w.1 + x.2.1 * w.2.1 + x.2.2 * w.2.2) := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) x :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.1)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    hasFDerivAt_fst.comp x hasFDerivAt_snd
  have h3 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.2)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    hasFDerivAt_snd.comp x hasFDerivAt_snd
  have h4 : HasFDerivAt ballHeight _ x := (((h1.pow 2).const_sub 1).sub (h2.pow 2)).sub (h3.pow 2)
  rw [h4.fderiv]
  simp
  ring

theorem fderiv_ballDivision (x w : ℝ × ℝ × ℝ) : fderiv ℝ ballDivision x w =
    2 * (x.2.1 * w.2.1 + x.2.2 * w.2.2 - x.1 * w.1) := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) x :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.1)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    hasFDerivAt_fst.comp x hasFDerivAt_snd
  have h3 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.2)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    hasFDerivAt_snd.comp x hasFDerivAt_snd
  have h4 : HasFDerivAt ballDivision _ x := ((h2.pow 2).add (h3.pow 2)).sub (h1.pow 2)
  rw [h4.fderiv]
  simp
  ring

theorem fderiv_ellipseHeight (x w : ℝ × ℝ) : fderiv ℝ ellipseHeight x w =
    -2 * (x.1 * w.1 + 4 * (x.2 * w.2)) := by
  have h4 : HasFDerivAt ellipseHeight _ x :=
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 2).const_sub 4).sub
      (((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).pow 2).const_mul 4)
  rw [h4.fderiv]
  simp
  ring

theorem fderiv_ellipseDivision (x w : ℝ × ℝ) : fderiv ℝ ellipseDivision x w =
    x.1 * w.2 + x.2 * w.1 := by
  have h4 : HasFDerivAt ellipseDivision _ x :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
  rw [h4.fderiv]
  simp

theorem isCompact_ball : IsCompact {x : ℝ × ℝ × ℝ | 0 ≤ ballHeight x} := by
  refine (isCompact_closedBall (0 : ℝ × ℝ × ℝ) 1).of_isClosed_subset
    (isClosed_le continuous_const contDiff_ballHeight.continuous) fun x hx => ?_
  have hx' : 0 ≤ 1 - x.1 ^ 2 - x.2.1 ^ 2 - x.2.2 ^ 2 := hx
  rw [mem_closedBall_zero_iff, norm_prod_le_iff, norm_prod_le_iff]
  refine ⟨abs_le_one_iff_mul_self_le_one.2 ?_, abs_le_one_iff_mul_self_le_one.2 ?_,
    abs_le_one_iff_mul_self_le_one.2 ?_⟩ <;>
    nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2]

theorem isCompact_ellipse : IsCompact {x : ℝ × ℝ | 0 ≤ ellipseHeight x} := by
  refine (isCompact_closedBall (0 : ℝ × ℝ) 2).of_isClosed_subset
    (isClosed_le continuous_const contDiff_ellipseHeight.continuous) fun x hx => ?_
  have hx' : 0 ≤ 4 - x.1 ^ 2 - 4 * x.2 ^ 2 := hx
  rw [mem_closedBall_zero_iff, norm_prod_le_iff]
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.2]) two_pos.le,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.1]) two_pos.le⟩

/-- **Second derivative**: a function with `g 0 = g' 0 = 0` and `g'' 0 < 0` is negative at all other
points near zero. -/
theorem eventually_neg_of_second_deriv {g g' : ℝ → ℝ} {c : ℝ}
    (hg : ∀ᶠ t in 𝓝 0, HasDerivAt g (g' t) t) (h0 : g 0 = 0) (h1 : g' 0 = 0)
    (h2 : HasDerivAt g' c 0) (hc : c < 0) : ∀ᶠ t in 𝓝[≠] 0, g t < 0 := by
  have h3 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g' t / t < 0 := by
    have := (hasDerivAt_iff_tendsto_slope.1 h2).eventually (gt_mem_nhds hc)
    refine this.mono fun t ht => ?_
    simpa [slope_def_field, h1] using ht
  rw [eventually_nhdsWithin_iff] at h3 ⊢
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and hg)
  refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun t ht ht0 => ?_⟩
  simp only [Real.ball_eq_Ioo, zero_sub, zero_add] at h ht
  rcases lt_or_gt_of_ne (show t ≠ 0 from ht0) with h4 | h4
  · have h5 : ∀ r ∈ Icc t 0, r ∈ Ioo (-ε) ε := fun r hr => ⟨ht.1.trans_le hr.1, hr.2.trans_lt hε⟩
    obtain ⟨r, hr, h6⟩ := exists_hasDerivAt_eq_slope g g' h4
      (fun r hr => (h r (h5 r hr)).2.continuousAt.continuousWithinAt)
      (fun r hr => (h r (h5 r (Ioo_subset_Icc_self hr))).2)
    have h7 := (h r (h5 r (Ioo_subset_Icc_self hr))).1 hr.2.ne
    have h8 : 0 < g' r := by
      rcases div_neg_iff.1 h7 with h8 | h8
      exacts [h8.1, absurd h8.2 hr.2.le.not_gt]
    rw [h6, h0, zero_sub, zero_sub, neg_div_neg_eq] at h8
    rcases div_pos_iff.1 h8 with h9 | h9
    exacts [absurd h9.2 h4.le.not_gt, h9.1]
  · have h5 : ∀ r ∈ Icc 0 t, r ∈ Ioo (-ε) ε := fun r hr =>
      ⟨(neg_lt_zero.2 hε).trans_le hr.1, hr.2.trans_lt ht.2⟩
    obtain ⟨r, hr, h6⟩ := exists_hasDerivAt_eq_slope g g' h4
      (fun r hr => (h r (h5 r hr)).2.continuousAt.continuousWithinAt)
      (fun r hr => (h r (h5 r (Ioo_subset_Icc_self hr))).2)
    have h7 := (h r (h5 r (Ioo_subset_Icc_self hr))).1 hr.1.ne'
    have h8 : g' r < 0 := by
      rcases div_neg_iff.1 h7 with h8 | h8
      exacts [absurd h8.2 hr.1.le.not_gt, h8.1]
    rw [h6, h0, sub_zero, sub_zero] at h8
    rcases div_neg_iff.1 h8 with h9 | h9
    exacts [absurd h9.2 h4.le.not_gt, h9.1]

theorem contDiff_saddle : ContDiff ℝ ∞ saddle := by
  unfold saddle
  fun_prop

/-- The rate at which the saddle leaves the ball. -/
theorem mfderiv_ballHeight_saddle (x : ℝ × ℝ × ℝ) :
    (show ℝ from mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ballHeight x (saddle x)) =
      -2 * ballDivision x := by
  rw [mfderiv_eq_fderiv]
  refine (fderiv_ballHeight _ _).trans ?_
  simp only [saddle, ballDivision]
  ring

/-- The saddle crosses the set of tangency. -/
theorem mfderiv_ballDivision_saddle {x : ℝ × ℝ × ℝ} (hx : ballHeight x = 0) :
    (show ℝ from mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ballDivision x (saddle x)) = 2 := by
  rw [mfderiv_eq_fderiv]
  refine (fderiv_ballDivision _ _).trans ?_
  simp only [saddle, ballHeight] at hx ⊢
  linarith

/-- The unit sphere is smooth. -/
theorem mfderiv_ballHeight_ne_zero {x : ℝ × ℝ × ℝ} (hx : ballHeight x = 0) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ballHeight x ≠ 0 := by
  intro h
  rw [mfderiv_eq_fderiv] at h
  have h1 : fderiv ℝ ballHeight x x = 0 := by
    rw [h]
    rfl
  rw [fderiv_ballHeight] at h1
  simp only [ballHeight] at hx
  linarith

/-- The trajectories of the saddle touch the ball from outside. -/
theorem eventually_ballHeight_neg {γ : ℝ → ℝ × ℝ × ℝ}
    (h1 : IsMIntegralCurveAt (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) γ saddle 0) (h2 : ballHeight (γ 0) = 0)
    (h3 : ballDivision (γ 0) = 0) : ∀ᶠ t in 𝓝[≠] 0, ballHeight (γ t) < 0 := by
  refine eventually_neg_of_second_deriv (g' := fun t => -2 * ballDivision (γ t)) (c := -2 * 2)
    ?_ h2 (by simp [h3]) ?_ (by norm_num)
  · refine (eventually_eventually_nhds.2 h1).mono fun t ht => ?_
    exact (hasDerivAt_comp_trajectory (f := ballHeight) (γ := γ) (t := t)
      (contDiff_ballHeight.contMDiff.mdifferentiable (by simp) _) ht).congr_deriv
      (mfderiv_ballHeight_saddle _)
  · exact ((hasDerivAt_comp_trajectory (f := ballDivision) (γ := γ) (t := 0)
      (contDiff_ballDivision.contMDiff.mdifferentiable (by simp) _) h1).congr_deriv
      (mfderiv_ballDivision_saddle h2)).const_mul _

/-- The constant field crosses the two lines `x² = 1` of the plane. -/
theorem mfderiv_lines_ne_zero {x : ℝ × ℝ} (hx : x.1 ^ 2 = 1) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun x => x.1 ^ 2 - 1) x ((1, 0) : ℝ × ℝ) ≠ (0 : ℝ) := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => x.1 ^ 2 - 1) _ x :=
    ((hasFDerivAt_fst (𝕜 := ℝ)).pow 2).sub_const 1
  have h2 : x.1 ≠ 0 := by
    rintro h3
    simp [h3] at hx
  have h3 : fderiv ℝ (fun x : ℝ × ℝ => x.1 ^ 2 - 1) x (1, 0) = 2 * x.1 := by
    rw [h1.fderiv]
    simp
  rw [mfderiv_eq_fderiv]
  exact h3.trans_ne (mul_ne_zero two_ne_zero h2)

end Published3.Dynamics
