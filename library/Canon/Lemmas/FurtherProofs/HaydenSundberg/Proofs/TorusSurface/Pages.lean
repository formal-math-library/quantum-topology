/-
The surface of two discs with bands in the pages of the open book of the third axis.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TorusSurface.Family

/-!
# Two discs with bands, page by page

In the half-plane at the angle `θ` the surface of two discs with `k` bands is at each time given by
the square roots of a function of the time.

## Main definitions

* `FurtherProofs.HaydenSundberg.bandRoot`: the square of the coordinates of the points.
* `FurtherProofs.HaydenSundberg.pagePoint`: the point of the page with a given coordinate.

## Main results

* `FurtherProofs.HaydenSundberg.bandEq_pagePoint`, `exists_pagePoint_eq`.
-/

open Set Filter Topology
open Braid.ClosedBraid (cyl cyl_apply_zero cyl_apply_one)

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ} {t θ : ℝ} {ζ : ℂ} {x : E3}

/-- The square of the coordinates of the points at the angle `θ` and the time `t`. -/
def bandRoot (k : ℕ) (t θ : ℝ) : ℂ :=
  restTime (levelTime t - 2) * (1 - Complex.exp (k * θ * Complex.I)) - 1

/-- The point at the angle `θ` and the time `t` with the coordinate `ζ`. -/
def pagePoint (t θ : ℝ) (ζ : ℂ) : E3 := cyl (√(levelTime t + ζ.re), -ζ.im) θ

theorem levelTime_nonneg (ht : 1 / 2 ≤ t) : 0 ≤ levelTime t := by
  rw [levelTime]
  rcases restTime_cases t with e | e | e <;> linarith [e]

theorem half_le_of_levelTime_nonneg (h : 0 ≤ levelTime t) : 1 / 2 ≤ t := by
  rw [levelTime] at h
  rcases restTime_cases t with e | e | e <;> linarith [e]

theorem bandRoot_of_levelTime_le (h : levelTime t ≤ 2) : bandRoot k t θ = -1 := by
  rw [bandRoot, restTime_of_nonpos (by linarith), Complex.ofReal_zero, zero_mul, zero_sub]

theorem norm_bandRoot_le_one : ‖bandRoot k t θ‖ ≤ 1 := by
  set w := restTime (levelTime t - 2)
  have hw := restTime_mem (levelTime t - 2)
  have e : bandRoot k t θ =
      -(((1 - w : ℝ) : ℂ) + (w : ℂ) * Complex.exp ((k * θ : ℝ) * Complex.I)) := by
    rw [bandRoot]
    push_cast
    ring
  rw [e, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hw.1, Real.norm_of_nonneg (sub_nonneg.2 hw.2)]
  linarith

/-- Up to the level `2` the coordinates of the points are the square roots of `-1`. -/
theorem re_eq_zero_of_sq_eq_neg_one (h : ζ ^ 2 = -1) : ζ.re = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [pow_two] at hr hi
  rcases mul_eq_zero.1 (show ζ.re * ζ.im = 0 by linarith) with hi | hi
  · exact hi
  · rw [hi] at hr
    nlinarith [mul_self_nonneg ζ.re]

/-- The points of the pages are off the axis after the time `1 / 2`. -/
theorem levelTime_add_re_nonneg (ht : 1 / 2 ≤ t) (hζ : ζ ^ 2 = bandRoot k t θ) :
    0 ≤ levelTime t + ζ.re ∧ (levelTime t + ζ.re = 0 → levelTime t = 0) := by
  have h0 := levelTime_nonneg ht
  rcases le_or_gt (levelTime t) 2 with h | h
  · rw [re_eq_zero_of_sq_eq_neg_one (hζ.trans (bandRoot_of_levelTime_le h)), add_zero]
    exact ⟨h0, id⟩
  · have h1 : ‖ζ‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).1 (by
      rw [← norm_pow, hζ]
      exact norm_bandRoot_le_one)
    have := (abs_le.1 ((Complex.abs_re_le_norm _).trans h1)).1
    exact ⟨by linarith, fun h' => by linarith⟩

theorem pageCoord_pagePoint (ht : 1 / 2 ≤ t) (hζ : ζ ^ 2 = bandRoot k t θ) :
    pageCoord (levelTime t, pagePoint t θ ζ) = ζ := by
  rw [pagePoint, pageCoord_cyl, Real.sq_sqrt (levelTime_add_re_nonneg ht hζ).1, add_sub_cancel_left,
    neg_neg]

/-- Every square root gives a point of the surface. -/
theorem bandEq_pagePoint (ht : 1 / 2 ≤ t) (hζ : ζ ^ 2 = bandRoot k t θ) :
    bandEq k (levelTime t, pagePoint t θ ζ) = 0 := by
  rcases le_or_gt (levelTime t) 2 with h | h
  · rw [bandEq, pageCoord_pagePoint ht hζ, hζ, bandRoot_of_levelTime_le h,
      restTime_of_nonpos (by linarith), Complex.ofReal_zero, zero_mul, neg_add_cancel, sub_zero]
  · obtain ⟨h0, h1⟩ := levelTime_add_re_nonneg ht hζ
    have hr : 0 < √(levelTime t + ζ.re) := Real.sqrt_pos.2 (h0.lt_of_ne fun e => by
      linarith [h1 e.symm])
    rw [bandEq, pageCoord_pagePoint ht hζ, hζ, pagePoint, axisDir_cyl hr, ← Complex.exp_nat_mul,
      bandRoot, mul_assoc]
    ring

/-- Every point of the surface is given by a square root. -/
theorem exists_pagePoint_eq (h : bandEq k (levelTime t, x) = 0) :
    1 / 2 ≤ t ∧ ∃ θ ∈ Ioc (-Real.pi) Real.pi, ∃ ζ, ζ ^ 2 = bandRoot k t θ ∧ pagePoint t θ ζ = x := by
  obtain ⟨r, θ, hθ, hr, hx⟩ := exists_cyl_eq x
  have hp : pageCoord (levelTime t, x) = ⟨r ^ 2 - levelTime t, -x 2⟩ := by
    conv_lhs => rw [← hx]
    exact pageCoord_cyl _ _ _ _
  have hζ : pageCoord (levelTime t, x) ^ 2 = bandRoot k t θ := by
    rcases hr.eq_or_lt with rfl | hr
    · have h0 : levelTime t = 0 := level_eq_zero_of_axis h (by
        rw [← hx]
        simp [cyl_apply_zero, cyl_apply_one, Complex.ext_iff])
      rw [bandRoot_of_levelTime_le (by rw [h0]; norm_num), eq_neg_iff_add_eq_zero, ← h, bandEq,
        restTime_of_nonpos (by linarith), Complex.ofReal_zero, zero_mul, sub_zero]
    · rw [bandEq, ← hx, axisDir_cyl hr, hx, ← Complex.exp_nat_mul, ← mul_assoc] at h
      rw [bandRoot]
      linear_combination h
  refine ⟨half_le_of_levelTime_nonneg ?_, θ, hθ, _, hζ, ?_⟩
  · by_contra! h0
    have := re_eq_zero_of_sq_eq_neg_one (hζ.trans (bandRoot_of_levelTime_le (by linarith)))
    rw [hp] at this
    have h' : r ^ 2 - levelTime t = 0 := this
    linarith [sq_nonneg r]
  · rw [pagePoint, hp, add_sub_cancel, Real.sqrt_sq hr, neg_neg, hx]

end FurtherProofs.HaydenSundberg

end
