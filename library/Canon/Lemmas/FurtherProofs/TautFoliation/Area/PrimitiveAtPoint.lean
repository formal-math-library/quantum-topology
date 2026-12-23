/-
A function whose differential near a point is a given closed form.
-/
import Canon.Lemmas.Analysis.LogCutoff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Primitives cut off near a point

A one-form `a` on space that is closed near a point is the differential of a function there.  The
function can be cut off near the point such that its differential `dG` is nowhere much larger than
the form: `a - dG` is `a` times a number between zero and one, but for a small error.

## Main results

* `FurtherProofs.TautFoliation.exists_primitive_at_point`
-/

open Filter Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.TautFoliation

/-- **A primitive cut off near a point.** -/
theorem exists_primitive_at_point {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : V → V →L[ℝ] ℝ} {c : V} {ρ : ℝ} (hρ : 0 < ρ) (ha : ContDiff ℝ ∞ a)
    (hd : ∀ y ∈ Metric.ball c ρ, ∀ v w, fderiv ℝ a y v w = fderiv ℝ a y w v) {η : ℝ} (hη : 0 < η) :
    ∃ G : V → ℝ, ContDiff ℝ ∞ G ∧ tsupport G ⊆ Metric.closedBall c (ρ / 2) ∧
      (∀ᶠ y in 𝓝 c, fderiv ℝ G y = a y) ∧
      ∀ y v, |a y v - fderiv ℝ G y v| ≤ |a y v| + η * ‖v‖ := by
  obtain ⟨f, hf⟩ := (convex_ball c ρ).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball (ha.differentiable (by simp)).differentiableOn hd
  have hfs : ContDiffOn ℝ ∞ f (Metric.ball c ρ) := by
    refine (contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).2
      ⟨fun y hy => (hf y hy).differentiableAt.differentiableWithinAt, ?_⟩
    exact ha.contDiffOn.congr fun y hy => (hf y hy).fderiv
  -- a smaller ball on which the form is bounded
  obtain ⟨A, hA, r, hr, hrρ, har⟩ : ∃ A > 0, ∃ r > 0, r ≤ ρ / 2 ∧
      ∀ y ∈ Metric.closedBall c r, ‖a y‖ ≤ A := by
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
      (ha.continuous.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖a c‖)))
    exact ⟨‖a c‖ + 1, by positivity, min r (ρ / 2), by positivity, min_le_right _ _, fun y hy =>
      (h (Metric.closedBall_subset_closedBall (min_le_left _ _) hy)).le⟩
  have hrρ' : Metric.closedBall c r ⊆ Metric.ball c ρ :=
    Metric.closedBall_subset_ball (by linarith)
  have hfA : ∀ y ∈ Metric.closedBall c r, |f y - f c| ≤ A * ‖y - c‖ := fun y hy =>
    (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hf z (hrρ' hz)).hasFDerivWithinAt) har (Metric.mem_closedBall_self hr.le) hy
  obtain ⟨ε, w, hε, -, hw, hw1, hwε, hwr, hwη⟩ :=
    exists_logCutoff (show 0 < η / (2 * A) by positivity) (show 0 < r ^ 2 by positivity)
  have hq : ContDiff ℝ ∞ fun y : V => w (‖y - c‖ ^ 2) :=
    hw.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  set G : V → ℝ := fun y => w (‖y - c‖ ^ 2) * (f y - f c)
  have hGr : tsupport G ⊆ Metric.closedBall c r := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    by_contra h
    rw [mem_closedBall_iff_norm, not_le] at h
    exact left_ne_zero_of_mul hy (hwr _ (pow_le_pow_left₀ hr.le h.le 2))
  refine ⟨G, contDiff_iff_contDiffAt.2 fun y => ?_, hGr.trans
    (Metric.closedBall_subset_closedBall hrρ), ?_, fun y v => ?_⟩
  · by_cases hy : y ∈ Metric.ball c ρ
    · exact hq.contDiffAt.mul
        ((hfs.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).sub contDiffAt_const)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hrρ' (hGr h)))
  · have h1 : ∀ᶠ y in 𝓝 c, ‖y - c‖ ^ 2 < ε :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hε)
    filter_upwards [eventually_eventually_nhds.2 h1, Metric.ball_mem_nhds c hρ] with y hy hyρ
    have h2 : G =ᶠ[𝓝 y] fun y => f y - f c := hy.mono fun z hz => by
      simp only [G]
      rw [hwε _ hz.le, one_mul]
    rw [h2.fderiv_eq, fderiv_sub_const, (hf y hyρ).fderiv]
  · by_cases hy : y ∈ Metric.closedBall c r
    swap
    · rw [(notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hGr h)).fderiv_eq]
      simp
      positivity
    have h1 := ((hasFDerivAt_id y).sub_const c).norm_sq
    have h2 := ((hw.differentiable (by simp) (‖y - c‖ ^ 2)).hasDerivAt.comp_hasFDerivAt y h1).mul
      ((hf y (hrρ' hy)).sub_const (f c))
    have h3 : fderiv ℝ G y v = w (‖y - c‖ ^ 2) * a y v +
        (f y - f c) * (deriv w (‖y - c‖ ^ 2) * (2 * ⟪y - c, v⟫)) := by
      rw [show fderiv ℝ G y = _ from h2.fderiv]
      simp [inner_sub_left]
    have h4 : |‖y - c‖ ^ 2 * deriv w (‖y - c‖ ^ 2)| ≤ η / (2 * A) := by
      have h5 := hwη (‖y - c‖ ^ 2) (by positivity)
      rw [abs_of_nonpos h5.2]
      linarith
    have h5 : |(f y - f c) * (deriv w (‖y - c‖ ^ 2) * (2 * ⟪y - c, v⟫))| ≤ η * ‖v‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      calc |f y - f c| * (|deriv w (‖y - c‖ ^ 2)| * (2 * |⟪y - c, v⟫|))
          ≤ A * ‖y - c‖ * (|deriv w (‖y - c‖ ^ 2)| * (2 * (‖y - c‖ * ‖v‖))) := by
            gcongr
            exacts [hfA y hy, abs_real_inner_le_norm _ _]
        _ = 2 * A * |‖y - c‖ ^ 2 * deriv w (‖y - c‖ ^ 2)| * ‖v‖ := by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖y - c‖ ^ 2)]
            ring
        _ ≤ 2 * A * (η / (2 * A)) * ‖v‖ := by gcongr
        _ = η * ‖v‖ := by field_simp
    rw [h3, show a y v - (w (‖y - c‖ ^ 2) * a y v + (f y - f c) *
      (deriv w (‖y - c‖ ^ 2) * (2 * ⟪y - c, v⟫))) = (1 - w (‖y - c‖ ^ 2)) * a y v -
        (f y - f c) * (deriv w (‖y - c‖ ^ 2) * (2 * ⟪y - c, v⟫)) by ring]
    refine (abs_sub _ _).trans (add_le_add ?_ h5)
    obtain ⟨h6, h7⟩ := hw1 (‖y - c‖ ^ 2)
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

end FurtherProofs.TautFoliation

end
