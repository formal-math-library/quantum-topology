/-
The degree of a map to the circle along a map of the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Degree
import Canon.Lemmas.Topology.CircleDegree

/-!
# Degrees along maps of the circle

A map to the circle has, along a map of the circle, the degree of the composite.

## Main results

* `FurtherProofs.PropertyP.hasDegree_circle`
-/

namespace FurtherProofs.PropertyP

/-- The degree of a map to the circle along a map of the circle is that of the composite. -/
theorem hasDegree_circle {X : Type*} [TopologicalSpace X] (u : C(X, Circle)) (c : C(Circle, X)) :
    HasDegree (fun x => (u x : ℂ)) (fun t => c (Circle.exp (2 * Real.pi * t)))
      (Circle.degree (u.comp c)) := by
  obtain ⟨G, hG⟩ := Circle.exists_lift (u.comp c)
  refine ⟨fun t => G (2 * Real.pi * t) / (2 * Real.pi), by fun_prop, fun t => ?_, fun t => ?_⟩
  · simp only [mul_add, mul_one, Circle.lift_add_two_pi G.continuous hG, add_div,
      mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  · have h := congrArg (fun z : Circle => (z : ℂ)) (hG (2 * Real.pi * t))
    rw [Circle.coe_exp] at h
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact h.symm.trans (congrArg Complex.exp (by push_cast; field_simp))

end FurtherProofs.PropertyP
