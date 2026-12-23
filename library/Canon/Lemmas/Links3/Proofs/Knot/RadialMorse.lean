import Canon.Bridge.Proofs.Knot.Link
import Canon.Lemmas.Links3.Proofs.Analysis.MorseOnLine
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Radial
import Canon.Published3.Knot.HeightFunction

/-!
# Knots on which the distance from the origin is Morse

Some proofs ask that a knot of period one avoids the origin and that the squared distance from the
origin has simple critical points on it.  The second condition is the official one, that this
function restricts to a Morse function on the same curve run with period `2π`.

## Main results

* `Published3.Links.RadialMorse.isRadialMorse_iff`
* `Published3.Links.RadialMorse.isRadialMorse_toPeriodOneKnot`
-/

open scoped Manifold ContDiff
open Real

namespace Published3.Links.RadialMorse

/-- A change of the unit of the parameter keeps the critical points simple. -/
theorem hasSimpleCriticalPoints_comp_mul_left {f : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) :
    (Canon.HasSimpleCriticalPoints fun t => f (c * t)) ↔ Canon.HasSimpleCriticalPoints f := by
  have h₁ : deriv (fun t => f (c * t)) = fun t => c * deriv f (c * t) :=
    funext fun t => deriv_comp_mul_left c f t
  have h₂ (t : ℝ) : deriv (deriv fun t => f (c * t)) t = c * (c * deriv (deriv f) (c * t)) := by
    rw [h₁, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  refine ⟨fun h t ht => ?_, fun h t ht => ?_⟩
  · have h₃ := h (c⁻¹ * t)
    rw [h₂, congrFun h₁, mul_inv_cancel_left₀ hc, ht] at h₃
    exact fun h₄ => h₃ (mul_zero c) (by rw [h₄, mul_zero, mul_zero])
  · rw [h₁] at ht
    rw [h₂]
    exact mul_ne_zero hc (mul_ne_zero hc (h _ ((mul_eq_zero.1 ht).resolve_left hc)))

/-- A knot of period one is in radial Morse position, in the sense of the proofs, exactly when it
avoids the origin and the squared distance from the origin restricts to a Morse function on the same
curve run with period `2π`. -/
theorem isRadialMorse_iff (K : Canon.Knot) : K.IsRadialMorse ↔ (∀ t, K.curve t ≠ 0) ∧
    IsMorseOn (fun x => ‖x‖ ^ 2) (Knot.Link.ofPeriodOne K.1 (finCongr K.2.symm)) := by
  have hc : (2 * π)⁻¹ ≠ 0 := by positivity
  have hs : ContDiff ℝ ∞ fun t => ‖K.curve ((2 * π)⁻¹ * t)‖ ^ 2 :=
    (K.contDiff_curve.comp (contDiff_const.mul contDiff_id)).norm_sq ℝ
  have he (i : Fin 1) :
      (fun t => ‖Knot.Link.ofPeriodOne K.1 (finCongr K.2.symm) i t‖ ^ 2) =
        fun t => ‖K.curve ((2 * π)⁻¹ * t)‖ ^ 2 :=
    funext fun t => by rw [Knot.Link.ofPeriodOne_apply, K.curve_apply]
  have hi : IsMorseOn (fun x => ‖x‖ ^ 2) (Knot.Link.ofPeriodOne K.1 (finCongr K.2.symm)) ↔
      Canon.HasSimpleCriticalPoints fun t => ‖K.curve t‖ ^ 2 := by
    rw [← hasSimpleCriticalPoints_comp_mul_left hc,
      hasSimpleCriticalPoints_iff (hs.differentiable (by simp))]
    exact ⟨fun h => he 0 ▸ (h 0).2, fun h i => (he i).symm ▸ ⟨hs, h⟩⟩
  rw [hi]
  exact ⟨fun h => ⟨h.ne_zero, h.simple⟩, fun h => ⟨h.1, h.2⟩⟩

/-- A knot of period `2π`, run with period one, is in radial Morse position exactly when it avoids
the origin and the squared distance from the origin restricts to a Morse function on it. -/
theorem isRadialMorse_toPeriodOneKnot (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.toPeriodOneKnot.IsRadialMorse ↔ (∀ t, K 0 t ≠ 0) ∧ IsMorseOn (fun x => ‖x‖ ^ 2) K := by
  have hc : 2 * π ≠ 0 := by positivity
  rw [isRadialMorse_iff]
  have h : (∀ t, K.toPeriodOneKnot.curve t ≠ 0) ↔ ∀ t, K 0 t ≠ 0 := by
    refine ⟨fun h t => ?_, fun h t => h _⟩
    have h' := h ((2 * π)⁻¹ * t)
    rwa [Knot.Link.toPeriodOneKnot_curve, mul_inv_cancel_left₀ hc] at h'
  rw [h]
  exact Iff.of_eq (congrArg (fun L => _ ∧ IsMorseOn _ L) K.ofPeriodOne_toPeriodOne)

end Published3.Links.RadialMorse
