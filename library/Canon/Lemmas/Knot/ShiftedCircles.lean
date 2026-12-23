/-
Round circles, shifted and inclined.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.StandardCurves

/-!
# Inclined circles

The knots `t ↦ (c + r cos t, r sin t, a sin t)`, used as examples of transverse knots and of
closed braids about the vertical axis.

## Main definitions

* `Knot.inclinedCircle c r a hr`: this knot, for `r ≠ 0`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The closed curve `t ↦ (c + r cos t, r sin t, a sin t)`. -/
def inclinedCurve (c r a t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[c + r * Real.cos t, r * Real.sin t, a * Real.sin t]

/-- The velocity of the shifted curve. -/
theorem hasDerivAt_inclinedCurve (c r a t : ℝ) :
    HasDerivAt (inclinedCurve c r a) !₂[-(r * Real.sin t), r * Real.cos t, a * Real.cos t] t := by
  have h : HasDerivAt (fun s => ![c + r * Real.cos s, r * Real.sin s, a * Real.sin s])
      ![-(r * Real.sin t), r * Real.cos t, a * Real.cos t] t :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      · simpa using ((Real.hasDerivAt_cos t).const_mul r).const_add c
      · simpa using (Real.hasDerivAt_sin t).const_mul r
      · simpa using (Real.hasDerivAt_sin t).const_mul a
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h

/-- The shifted curves depend smoothly on their parameters and on the time. -/
theorem contDiff_inclinedCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c r a t : E → ℝ} (hc : ContDiff ℝ ∞ c) (hr : ContDiff ℝ ∞ r) (ha : ContDiff ℝ ∞ a)
    (ht : ContDiff ℝ ∞ t) : ContDiff ℝ ∞ fun x => inclinedCurve (c x) (r x) (a x) (t x) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hc.add (hr.mul (Real.contDiff_cos.comp ht))
  · exact hr.mul (Real.contDiff_sin.comp ht)
  · exact ha.mul (Real.contDiff_sin.comp ht)

/-- The knot `t ↦ (c + r cos t, r sin t, a sin t)` for `r ≠ 0`. -/
def inclinedCircle (c r a : ℝ) (hr : r ≠ 0) : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => inclinedCurve c r a)
    (fun _ => contDiff_inclinedCurve contDiff_const contDiff_const contDiff_const contDiff_id)
    (fun _ t => by simp [inclinedCurve])
    (fun _ t h => by
      rw [(hasDerivAt_inclinedCurve c r a t).deriv] at h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      simp [hr] at h0 h1
      have := Real.sin_sq_add_cos_sq t
      rw [h0, h1] at this
      norm_num at this)
    (fun i j s t h => by
      refine ⟨Subsingleton.elim i j, ?_⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      simp [inclinedCurve, hr] at h0 h1
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        (Real.Angle.cos_sin_inj h0 h1)
      exact ⟨k, by rw [hk]; ring⟩)

/-- The points of the shifted circle. -/
@[simp] theorem inclinedCircle_apply (c r a : ℝ) (hr : r ≠ 0) (i : Fin 1) (t : ℝ) :
    inclinedCircle c r a hr i t = inclinedCurve c r a t := rfl

/-- The velocity of the shifted circle. -/
theorem deriv_inclinedCircle (c r a : ℝ) (hr : r ≠ 0) (i : Fin 1) (t : ℝ) :
    deriv (inclinedCircle c r a hr i) t = !₂[-(r * Real.sin t), r * Real.cos t, a * Real.cos t] :=
  (hasDerivAt_inclinedCurve c r a t).deriv

/-- The unshifted unit circle in the plane is the standard unknot. -/
theorem inclinedCircle_eq_unknot : inclinedCircle 0 1 0 one_ne_zero = unknot := by
  ext i t j
  fin_cases j <;> simp [inclinedCurve, unknot, unknotCurve]

end Knot
