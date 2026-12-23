/-
Velocities of curves on surfaces under smooth maps.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.Manifold.ConnectedSum.BallChart

/-!
# Velocities under smooth maps

The derivative of a smooth map of surfaces carries the velocity of a closed curve to the velocity of
the image curve.  So a diffeomorphism carries transverse curves to transverse curves.

## Main results

* `Published2.VelocityMap.velocity_comp`: the velocity of the image curve.
* `Published2.VelocityMap.transverse_comp`: transverse curves stay transverse.
-/

open HeegaardFloer
open scoped Manifold ContDiff ComplexConjugate

namespace Published2.VelocityMap

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T]
  [ChartedSpace ℂ T]

/-- The velocity of a smooth closed curve is the derivative of its parametrisation by angles. -/
private theorem velocity_eq {c : Circle → S} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (s : Circle) :
    velocity c s = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => c (s * Circle.exp θ)) 0 (1 : ℝ) := by
  have h : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => c (s * Circle.exp θ)) 0 :=
    (hc.comp (contMDiff_const.mul contMDiff_circleExp)).mdifferentiable (by simp) 0
  rw [h.mfderiv]
  simp [velocity, writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
  rfl

/-- The velocity of the image of a curve is the image of its velocity. -/
theorem velocity_comp {c : Circle → S} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {f : S → T}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) (s : Circle) :
    velocity (f ∘ c) s = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (c s) (velocity c s) := by
  have h : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => c (s * Circle.exp θ)) 0 :=
    (hc.comp (contMDiff_const.mul contMDiff_circleExp)).mdifferentiable (by simp) 0
  have h1 := mfderiv_comp_apply (0 : ℝ) (hf.mdifferentiable (by simp) _) h (1 : ℝ)
  rw [Circle.exp_zero, mul_one] at h1
  rw [velocity_eq (hf.comp hc), velocity_eq hc]
  exact h1

/-- An injective linear map of the plane keeps two vectors linearly independent. -/
private theorem im_conj_mul_ne_zero {L : ℂ →L[ℝ] ℂ} (hL : Function.Injective L) {v w : ℂ}
    (h : (conj v * w).im ≠ 0) : (conj (L v) * L w).im ≠ 0 := by
  intro h0
  have hv : L v ≠ 0 := fun h1 => h (by simp [hL (h1.trans (map_zero L).symm)])
  let r : ℝ := (conj (L v) * L w).re / Complex.normSq (L v)
  have hr : L w = r • L v := by
    refine mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 hv) ?_
    rw [mul_smul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.real_smul, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ (Complex.normSq_eq_zero.not.2 hv)]
    exact Complex.ext rfl (by simpa using h0)
  rw [← map_smul] at hr
  refine h ?_
  rw [hL hr, mul_smul_comm, ← Complex.normSq_eq_conj_mul_self]
  simp

/-- Transverse curves have transverse images under a diffeomorphism. -/
theorem transverse_comp {a b : Circle → S} (ha : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hb : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ b) (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) {s t : Circle}
    (hst : a s = b t) (h : (conj (velocity a s) * velocity b t).im ≠ 0) :
    (conj (velocity (e ∘ a) s) * velocity (e ∘ b) t).im ≠ 0 := by
  rw [velocity_comp ha e.contMDiff, velocity_comp hb e.contMDiff, hst]
  rw [← hst]
  exact im_conj_mul_ne_zero (e.mfderivToContinuousLinearEquiv (by simp) (a s)).injective h

end Published2.VelocityMap
