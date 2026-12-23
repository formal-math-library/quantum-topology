import Canon.Lemmas.GaussDiagram.Formula.KinkFamily

/-!
# A kink with a self-tangency

The flat kinked curve with second coordinate `(b t - 1) ^ 2 - 1` for the bump `b`: it meets itself
once, at the parameters `±1/2`, and there the two velocities are equal.

## Main results

* `Knot.LongKnot.Kink.tangentKink_eq_iff`: the only double point.
* `Knot.LongKnot.Kink.not_linearIndependent_tangentKink`: it is not transversal.
-/

open scoped ContDiff

namespace Knot.LongKnot.Kink

/-- The flat kink that touches itself. -/
noncomputable def tangentKink (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t * (1 - bump t), (bump t - 1) ^ 2 - 1, 0]

/-- The touching kink is smooth. -/
theorem contDiff_tangentKink : ContDiff ℝ ∞ tangentKink := by
  refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
  fin_cases i
  · exact contDiff_id.mul (contDiff_const.sub contDiff_bump)
  · exact ((contDiff_bump.sub contDiff_const).pow 2).sub contDiff_const
  · exact contDiff_const

/-- The velocity of the touching kink. -/
theorem hasDerivAt_tangentKink (t : ℝ) :
    HasDerivAt tangentKink
      !₂[1 - bump t - t * deriv bump t, 2 * (bump t - 1) * deriv bump t, 0] t := by
  have hb : HasDerivAt bump (deriv bump t) t :=
    ((contDiff_bump.differentiable (by simp)) t).hasDerivAt
  have h : HasDerivAt (fun x => ![x * (1 - bump x), (bump x - 1) ^ 2 - 1, 0])
      ![1 - bump t - t * deriv bump t, 2 * (bump t - 1) * deriv bump t, 0] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact ((hasDerivAt_id t).mul (hb.const_sub 1)).congr_deriv (by simp; ring)
    · exact (((hb.sub_const 1).pow 2).sub_const 1).congr_deriv (by simp)
    · exact hasDerivAt_const _ _
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt t h

/-- The velocity of the touching kink vanishes nowhere. -/
theorem deriv_tangentKink_ne_zero (t : ℝ) : deriv tangentKink t ≠ 0 := by
  rw [(hasDerivAt_tangentKink t).deriv]
  intro hv
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hv
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hv
  simp [sub_eq_zero] at h0 h1
  rcases lt_or_ge |t| 1 with hlt | hge
  · rcases h1 with hb | hd
    · rcases eq_or_eq_neg_of_bump_eq (hb.trans bump_half.symm) hlt with rfl | rfl
      · rw [bump_half, deriv_bump_half] at h0; norm_num at h0
      · rw [bump_neg, bump_half, deriv_bump_neg_half] at h0; norm_num at h0
    · obtain rfl := eq_zero_of_deriv_bump_eq_zero hlt hd
      exact one_lt_bump_zero.ne (by linarith)
  · simp [bump_eq_zero hge, deriv_bump_eq_zero hge] at h0

/-- Outside `[-1, 1]` the touching kink is the line. -/
theorem tangentKink_eq_axis {t : ℝ} (h : 1 ≤ |t|) : tangentKink t = !₂[t, 0, 0] := by
  simp [tangentKink, bump_eq_zero h]

/-- The touching kink meets itself only at the parameters `±1/2`. -/
theorem tangentKink_eq_iff (s t : ℝ) :
    tangentKink s = tangentKink t ↔
      s = t ∨ ∃ b : Bool, s = branchParam b ∧ t = branchParam !b := by
  refine ⟨fun h => ?_, ?_⟩
  · have h0 : s * (1 - bump s) = t * (1 - bump t) := by
      simpa [tangentKink] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have h1 : (bump s - 1) ^ 2 = (bump t - 1) ^ 2 := by
      simpa [tangentKink] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    by_cases hst : s = t
    · exact Or.inl hst
    have hone : bump s = 1 ∧ bump t = 1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with e | e
      · have hb : bump t = bump s := by linarith
        rw [hb] at h0 ⊢
        have := (mul_eq_zero.1 (show (s - t) * (1 - bump s) = 0 by linear_combination h0))
        rcases this with h' | h'
        · exact absurd (sub_eq_zero.1 h') hst
        · exact ⟨by linarith, by linarith⟩
      · rcases mul_eq_zero.1 (show (s + t) * (1 - bump s) = 0 by linear_combination h0 - t * e)
          with h' | h'
        · have hb : bump s = bump t := by rw [show s = -t by linarith, bump_neg]
          exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith⟩
    have key : ∀ x, bump x = 1 → ∃ b, x = branchParam b := by
      intro x hx
      have hlt : |x| < 1 := by
        by_contra hc
        rw [bump_eq_zero (not_lt.1 hc)] at hx
        norm_num at hx
      rcases eq_or_eq_neg_of_bump_eq (hx.trans bump_half.symm) hlt with rfl | rfl
      · exact ⟨true, by simp [branchParam]⟩
      · exact ⟨false, by simp [branchParam]⟩
    obtain ⟨b, rfl⟩ := key s hone.1
    obtain ⟨b', rfl⟩ := key t hone.2
    refine Or.inr ⟨b, rfl, ?_⟩
    cases b <;> cases b' <;> first | rfl | exact absurd rfl hst
  · rintro (rfl | ⟨b, rfl, rfl⟩)
    · rfl
    · cases b <;>
        simp only [tangentKink, branchParam, Bool.not_true, Bool.not_false, ↓reduceIte,
          Bool.false_eq_true, bump_neg, bump_half] <;>
        simp

/-- At the double point the two velocities are dependent. -/
theorem not_linearIndependent_tangentKink (b : Bool) : ¬ LinearIndependent ℝ
    ![deriv tangentKink (branchParam b), deriv tangentKink (branchParam !b)] := by
  rw [LinearIndependent.pair_iff]
  intro h
  refine one_ne_zero (α := ℝ) (h 1 (-1) ?_).1
  rw [(hasDerivAt_tangentKink _).deriv, (hasDerivAt_tangentKink _).deriv]
  cases b <;>
    simp only [branchParam, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, bump_neg,
      bump_half, deriv_bump_half, deriv_bump_neg_half] <;>
    (ext i; fin_cases i <;> simp)

end Knot.LongKnot.Kink
