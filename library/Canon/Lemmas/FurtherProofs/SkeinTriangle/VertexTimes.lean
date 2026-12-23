/-
The times of the vertices of the projective plane during three changes of a crossing.
-/
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Clock

/-!
# Times of the vertices

During three changes of a crossing each level of the projective plane, but one, has a time.  On the
line through the second and the third vertex the levels of the times between the changes are not
met.  The points nearer to the third vertex have the times up to the middle of the first change, and
those nearer to the second have the times from the middle of the last change on.

## Main results

* `FurtherProofs.SkeinTriangle.IsClock.share_one_le`: before the middle of the last change a point
  of the line is not nearer to the second vertex.
* `FurtherProofs.SkeinTriangle.IsClock.share_two_le`: after the middle of the first change it is
  not nearer to the third.
-/

open InstantonFloer.CubeExample
open Kirby (ProjectivePlane)
open FurtherProofs.InstantonKnot.Circuit
open scoped ContDiff Manifold
open Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

variable {τ : Fin 3 → ℝ} {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞}

/-- The angles on the line through the second and the third vertex. -/
private theorem angle_of_share_eq_zero {p : ProjectivePlane} (hp : imbalance p ≠ 0)
    (h0 : share 0 p = 0) : 2 * Real.pi / 3 ≤ |Complex.arg (angle p)| ∧
      ∃ a > 0, share 1 p - share 2 p = a * (angle p : ℂ).im := by
  have hs : share 2 p = 1 - share 1 p := by
    have h1 := sum_share p
    rw [Fin.sum_univ_three, h0] at h1
    linarith
  have h1 := re_angle_of_share_eq_zero 0 hp h0
  have h2 := re_angle_of_share_eq_zero 1 hp h0
  rw [Fin.sum_univ_three, h0, hs] at h1 h2
  have hS : 0 < 1 + (1 - share 1 p) ^ 2 + share 1 p ^ 2 := by positivity
  simp only [coe_root, Matrix.cons_val, map_one, mul_one, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, sub_zero, sub_sub_cancel, one_pow] at h1 h2
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff hS.ne'] at h1 h2
  refine ⟨not_lt.1 fun h3 => ?_, (1 + (1 - share 1 p) ^ 2 + share 1 p ^ 2) / √3, by positivity, ?_⟩
  · have h4 := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h3
    rw [Real.cos_abs, Complex.cos_arg (angle p).coe_ne_zero, Circle.norm_coe, div_one,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three] at h4
    nlinarith [share_nonneg 1 p, share_le_one 1 p]
  · rw [hs]
    field_simp
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination -(2 / 3) * √3 * h2 - √3 / 3 * h1 +
      (1 + (1 - share 1 p) ^ 2 + share 1 p ^ 2) * (angle p : ℂ).im / 3 * h3

namespace IsClock

variable (hc : IsClock τ c) (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0)
include hc h₁ h₀

/-- In the middle of a change the level is a turn of order three. -/
theorem apply_eq (j : Fin 3) : c (τ j + 1 / 2) = clock (5 / 2 - j) := by
  have h1 : change τ (τ j + 1 / 2) = j := match j with
    | 0 => by rw [change, if_neg (by linarith), if_neg (by linarith)]
    | 1 => by rw [change, if_neg (by linarith), if_pos (by linarith)]
    | 2 => by rw [change, if_pos (by linarith)]
  rw [(hc.eventually_eq j).self_of_nhds, tripleAxis, h1, inv_direction_turnAxis,
    add_sub_cancel_left, saddleTime_of_sq_le (by norm_num)]
  norm_num [turnTime_zero]

/-- The middle of the last change. -/
theorem arg_apply_zero : Complex.arg (c (τ 0 + 1 / 2)) = 2 * Real.pi / 3 := by
  have h1 : clock (5 / 2 - (0 : Fin 3)) = Circle.exp (2 * Real.pi / 3) :=
    Circle.exp_eq_exp.2 ⟨1, by simp; ring⟩
  rw [hc.apply_eq h₁ h₀, h1, Circle.arg_exp] <;> linarith [Real.pi_pos]

/-- The middle of the first change. -/
theorem arg_apply_two : Complex.arg (c (τ 2 + 1 / 2)) = -(2 * Real.pi / 3) := by
  have h1 : clock (5 / 2 - (2 : Fin 3)) = Circle.exp (-(2 * Real.pi / 3)) :=
    Circle.exp_eq_exp.2 ⟨1, by simp; ring⟩
  rw [hc.apply_eq h₁ h₀, h1, Circle.arg_exp] <;> linarith [Real.pi_pos]

/-- The levels turn in the positive direction. -/
theorem strictMono_arg : StrictMono fun t => Complex.arg (c t) := by
  have hs (t : ℝ) : t ∈ c.source := hc.source_eq ▸ mem_univ t
  have h1 : Continuous fun t => Complex.arg (c t) := continuous_iff_continuousAt.2 fun t => by
    refine ContinuousAt.comp (f := fun t => (c t : ℂ)) (Complex.continuousAt_arg
      (Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, (c t).coe_ne_zero⟩))
      (continuous_subtype_val.continuousAt.comp (c.contMDiffOn.continuousOn.continuousAt
        (c.open_source.mem_nhds (hs t))))
    exact hc.target_eq.le (c.map_source (hs t)) (Circle.injective_arg (h.trans (by simp)))
  refine (h1.strictMono_of_inj fun t u h =>
    c.injOn (hs t) (hs u) (Circle.injective_arg h)).resolve_right fun h => ?_
  have h2 : Complex.arg _ < Complex.arg _ := h (show τ 2 + 1 / 2 < τ 0 + 1 / 2 by linarith)
  rw [hc.arg_apply_zero h₁ h₀, hc.arg_apply_two h₁ h₀] at h2
  linarith [Real.pi_pos]

/-- **Before the middle of the last change** a point of the line is not nearer to the second
vertex. -/
theorem share_one_le {p : ProjectivePlane} (hp : imbalance p ≠ 0) (h0 : share 0 p = 0)
    (h : c.symm (angle p) < τ 0 + 1 / 2) : share 1 p ≤ 1 / 2 := by
  by_contra! h1
  obtain ⟨h2, a, ha, h3⟩ := angle_of_share_eq_zero hp h0
  have hs := sum_share p
  rw [Fin.sum_univ_three, h0] at hs
  have h4 : 0 < (angle p : ℂ).im := pos_of_mul_pos_right (h3 ▸ by linarith) ha.le
  have h5 : c (c.symm (angle p)) = angle p := c.right_inv (hc.target_eq.ge fun h5 => by
    simp [mem_singleton_iff.1 h5] at h4)
  have h6 : Complex.arg _ < Complex.arg _ := hc.strictMono_arg h₁ h₀ h
  rw [h5, hc.arg_apply_zero h₁ h₀] at h6
  exact (h2.trans_eq (abs_of_nonneg (Complex.arg_nonneg_iff.2 h4.le))).not_gt h6

/-- **After the middle of the first change** a point of the line is not nearer to the third
vertex. -/
theorem share_two_le {p : ProjectivePlane} (hp : imbalance p ≠ 0) (h0 : share 0 p = 0)
    (h : τ 2 + 1 / 2 < c.symm (angle p)) : share 2 p ≤ 1 / 2 := by
  by_contra! h1
  obtain ⟨h2, a, ha, h3⟩ := angle_of_share_eq_zero hp h0
  have hs := sum_share p
  rw [Fin.sum_univ_three, h0] at hs
  have h4 : (angle p : ℂ).im < 0 := neg_of_mul_neg_right (h3 ▸ by linarith) ha.le
  have h5 : c (c.symm (angle p)) = angle p := c.right_inv (hc.target_eq.ge fun h5 => by
    simp [mem_singleton_iff.1 h5] at h4)
  have h6 : Complex.arg _ < Complex.arg _ := hc.strictMono_arg h₁ h₀ h
  rw [h5, hc.arg_apply_two h₁ h₀] at h6
  rw [abs_of_neg (Complex.arg_neg_iff.2 h4)] at h2
  linarith

end IsClock

end FurtherProofs.SkeinTriangle
