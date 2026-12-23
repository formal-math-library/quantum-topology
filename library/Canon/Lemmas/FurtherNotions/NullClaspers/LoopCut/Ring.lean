/-
Neighbourhoods of the parallels of a standard solid torus.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Clasper.TreeSurgery.NodeShear

/-!
# Parallels of the core

The parallel of the core of a standard solid torus over a circle of radius `ρ` is described by its
height and by the ordinate of the circle, and so are its neighbourhoods.

## Main definitions

* `FurtherNotions.NullClaspers.LoopCut.ringHeight`, `arcRoot`: the height and the ordinate.

## Main results

* `FurtherNotions.NullClaspers.LoopCut.exists_near_ring`, `exists_near_axis`: neighbourhoods of the
  parallel and of the axis.
-/

open Set Clasper Clasper.TreeSurgery Metric
open SmoothReparam
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.NullClaspers.LoopCut

/-- The height, over its points with ordinate `y`, of the parallel of the core at slot `0` over the
circle of radius `ρ`. -/
def ringHeight (ρ y : ℝ) : ℝ := -(3 * (y / ρ) - 4 * (y / ρ) ^ 3) / 4

/-- The ordinate of the upper half of the circle of radius `ρ` about `0` over the abscissa `s`,
continued by a small positive constant. -/
def arcRoot (ρ τ s : ℝ) : ℝ := √(τ + step τ (2 * τ) (ρ ^ 2 - s ^ 2) * (ρ ^ 2 - s ^ 2 - τ))

variable {ρ τ s : ℝ}

/-- The square of the continued ordinate has a positive lower bound. -/
theorem arcRoot_arg_pos (hτ : 0 < τ) (u : ℝ) : τ ≤ τ + step τ (2 * τ) u * (u - τ) := by
  rcases le_total u τ with h | h
  · rw [step_of_le (by linarith) h, zero_mul, add_zero]
  · exact le_add_of_nonneg_right (mul_nonneg (step_nonneg _ _ _) (sub_nonneg.2 h))

/-- The continued ordinate is positive. -/
theorem arcRoot_pos (hτ : 0 < τ) : 0 < arcRoot ρ τ s :=
  Real.sqrt_pos.2 (hτ.trans_le (arcRoot_arg_pos hτ _))

/-- The continued ordinate is smooth. -/
theorem contDiff_arcRoot (hτ : 0 < τ) : ContDiff ℝ ∞ (arcRoot ρ τ) := by
  have h := contDiff_step τ (2 * τ)
  have : ContDiff ℝ ∞ fun s : ℝ => τ + step τ (2 * τ) (ρ ^ 2 - s ^ 2) * (ρ ^ 2 - s ^ 2 - τ) := by
    fun_prop
  exact this.sqrt fun s => (hτ.trans_le (arcRoot_arg_pos hτ _)).ne'

/-- Over the circle the ordinate is the right one. -/
theorem arcRoot_sq (hτ : 0 < τ) (h : 2 * τ ≤ ρ ^ 2 - s ^ 2) :
    arcRoot ρ τ s ^ 2 = ρ ^ 2 - s ^ 2 := by
  rw [arcRoot, Real.sq_sqrt (hτ.le.trans (arcRoot_arg_pos hτ _)), step_of_ge (by linarith) h]
  ring

/-- Elsewhere it is small. -/
theorem arcRoot_sq_le (hτ : 0 < τ) (h : ρ ^ 2 - s ^ 2 ≤ 2 * τ) : arcRoot ρ τ s ^ 2 ≤ 2 * τ := by
  rw [arcRoot, Real.sq_sqrt (hτ.le.trans (arcRoot_arg_pos hτ _))]
  have h0 := step_nonneg τ (2 * τ) (ρ ^ 2 - s ^ 2)
  have h1 := step_le_one τ (2 * τ) (ρ ^ 2 - s ^ 2)
  nlinarith

/-- The parallel of the core. -/
theorem stdTube_eq (hρ : 0 < ρ) (t : ℝ) : stdTube (t, ((20 * (ρ - 2) : ℝ) : ℂ)) =
    (ringHeight ρ (ρ * Real.sin t), 1 + ρ * Complex.exp (t * Complex.I)) := by
  have h := Real.sin_three_mul t
  refine Prod.ext ?_ ?_
  · simp only [stdTube, Complex.ofReal_im, ringHeight, mul_div_cancel_left₀ _ hρ.ne', h]
    ring
  · simp only [stdTube, Complex.ofReal_re]
    congr 3
    ring_nf

/-- The points of the parallel over the circle. -/
theorem exists_stdTube_eq (hρ : 0 < ρ) {ζ : ℂ} (h : ‖ζ - 1‖ = ρ) :
    ∃ t : ℝ, stdTube (t, ((20 * (ρ - 2) : ℝ) : ℂ)) = (ringHeight ρ ζ.im, ζ) := by
  refine ⟨(ζ - 1).arg, ?_⟩
  have e := Complex.norm_mul_exp_arg_mul_I (ζ - 1)
  rw [h] at e
  rw [stdTube_eq hρ, e, add_sub_cancel]
  have h1 := congrArg Complex.im e
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h1
  rw [h1]
  simp

/-- The height of a parallel depends continuously on the ordinate. -/
theorem continuous_ringHeight : Continuous (ringHeight ρ) := by
  unfold ringHeight
  fun_prop

/-- An open set around the parallel contains all points near it, in terms of the distance to the
axis through `1` and of the height. -/
theorem exists_near_ring {W : Set (ℝ × ℂ)} (hW : IsOpen W) (hρ : 0 < ρ)
    (hP : ∀ t : ℝ, stdTube (t, ((20 * (ρ - 2) : ℝ) : ℂ)) ∈ W) : ∃ ε > 0, ∀ p : ℝ × ℂ,
      |‖p.2 - 1‖ ^ 2 - ρ ^ 2| < ε → |p.1 - ringHeight ρ p.2.im| < ε → p ∈ W := by
  let F : ℝ × ℂ → ℝ := fun p => max |‖p.2 - 1‖ ^ 2 - ρ ^ 2| |p.1 - ringHeight ρ p.2.im|
  have hF : Continuous F := by
    have := continuous_ringHeight (ρ := ρ)
    have him := Complex.continuous_im
    fun_prop
  have hK : IsCompact {p | F p ≤ 1} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hF continuous_const) ?_
    obtain ⟨C, hC⟩ := (isCompact_closedBall (1 : ℂ) (ρ + 1)).exists_bound_of_continuousOn
      (f := fun ζ : ℂ => ringHeight ρ ζ.im)
      (continuous_ringHeight.comp Complex.continuous_im).continuousOn
    refine ((isCompact_Icc (a := -(C + 1)) (b := C + 1)).prod
      (isCompact_closedBall (1 : ℂ) (ρ + 1))).isBounded.subset fun p hp => ?_
    obtain ⟨h1, h2⟩ := max_le_iff.1 (show F p ≤ 1 from hp)
    have h3 : ‖p.2 - 1‖ ≤ ρ + 1 := by
      by_contra h
      have := (abs_le.1 h1).2
      nlinarith [not_le.1 h]
    have h4 : p.2 ∈ closedBall (1 : ℂ) (ρ + 1) := by rwa [mem_closedBall, dist_eq_norm]
    have h5 := abs_le.1 (hC _ h4)
    have h6 := abs_le.1 h2
    exact ⟨⟨by linarith, by linarith⟩, h4⟩
  rcases ({p | F p ≤ 1} \ W).eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, fun p h1 h2 => by_contra fun hp => ?_⟩
    exact h0.subset ⟨(max_lt h1 h2).le, hp⟩
  · obtain ⟨q, ⟨hq1, hqW⟩, hq⟩ := (hK.diff hW).exists_isMinOn h0 hF.continuousOn
    have hq0 : 0 < F q := by
      refine (le_max_of_le_left (abs_nonneg _)).lt_of_ne fun h => hqW ?_
      obtain ⟨h1, h2⟩ := max_le_iff.1 h.ge
      have h3 : ‖q.2 - 1‖ = ρ := by
        rw [← abs_of_nonneg (norm_nonneg (q.2 - 1)), ← abs_of_pos hρ, ← sq_eq_sq_iff_abs_eq_abs]
        exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)
      obtain ⟨t, ht⟩ := exists_stdTube_eq hρ h3
      rw [← sub_eq_zero.1 (abs_nonpos_iff.1 h2)] at ht
      have h4 := hP t
      rwa [ht] at h4
    refine ⟨min 1 (F q), lt_min one_pos hq0, fun p h1 h2 => by_contra fun hp => ?_⟩
    have h3 := max_lt h1 h2
    exact (hq ⟨(h3.trans_le (min_le_left _ _)).le, hp⟩).not_gt (h3.trans_le (min_le_right _ _))

/-- An open set around a piece of the horizontal axis contains all points near it. -/
theorem exists_near_axis {W : Set (ℝ × ℂ)} (hW : IsOpen W) {a b : ℝ} (hab : a ≤ b)
    (hJ : ∀ x ∈ Icc a b, ((0 : ℝ), (x : ℂ)) ∈ W) : ∃ ε > 0, ∀ p : ℝ × ℂ,
      |p.1| < ε → |p.2.im| < ε → p.2.re ∈ Ioc (a - ε) b → p ∈ W := by
  have hK : IsCompact ((fun x : ℝ => ((0 : ℝ), (x : ℂ))) '' Icc a b) :=
    isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, h⟩ := hK.exists_thickening_subset_open hW (by
    rintro _ ⟨x, hx, rfl⟩
    exact hJ x hx)
  refine ⟨δ / 2, half_pos hδ, fun p h1 h2 h3 => h (mem_thickening_iff.2
    ⟨_, ⟨max a p.2.re, ⟨le_max_left _ _, max_le hab h3.2⟩, rfl⟩, ?_⟩)⟩
  have h4 : |p.2.re - max a p.2.re| < δ / 2 := by
    rcases le_total a p.2.re with h | h
    · simpa [h] using half_pos hδ
    · rw [max_eq_left h, abs_of_nonpos (by linarith)]
      linarith [h3.1]
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨?_, ?_⟩
  · rw [Real.dist_eq, sub_zero]
    linarith
  · rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simpa using add_lt_add h4 h2

end FurtherNotions.NullClaspers.LoopCut

end
