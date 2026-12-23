/-
The components of the sphere without one of two great circles.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.SpherePair

/-!
# The two sides of a great circle

Points on the same side of the real circle, and points on the same side of the unit circle, lie in
one component of the Riemann sphere without that circle.

## Main results

* `Published2.LinkFloer.Sphere.mem_component_real`,
  `Published2.LinkFloer.Sphere.mem_component_unit_of_lt`,
  `Published2.LinkFloer.Sphere.mem_component_unit_of_gt`
-/

open Set FloerAnalysis OnePoint HeegaardFloer HeegaardFloer.SphereMaslov
open Canon.Models.RiemannSphereOnePoint

namespace Published2.LinkFloer.Sphere

/-- Two points on the same side of the real line lie in one component of the sphere without the
real circle. -/
theorem mem_component_real {a b : ℂ} (h : 0 < a.im * b.im) :
    (a : OnePoint ℂ) ∈ connectedComponentIn (realCircle 0)ᶜ (b : OnePoint ℂ) := by
  refine (((convex_segment b a).isPreconnected.image _ OnePoint.continuous_coe.continuousOn)
    ).subset_connectedComponentIn ⟨b, left_mem_segment ℝ b a, rfl⟩ ?_
    ⟨a, right_mem_segment ℝ b a, rfl⟩
  rintro _ ⟨v, ⟨s, t, hs, ht, hst, rfl⟩, rfl⟩
  rw [mem_compl_iff, coe_mem_realCircle]
  intro h0
  have h1 : s * b.im + t * a.im = 0 := by simpa using h0
  have hb : b.im ≠ 0 := fun hb => by simp [hb] at h
  have h2 : s * (b.im * b.im) + t * (a.im * b.im) = 0 := by linear_combination b.im * h1
  have h3 := mul_self_pos.2 hb
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_add] at hst
    subst hst
    linarith
  · nlinarith [mul_pos hs h3, mul_nonneg ht h.le]

/-- Two points inside the unit circle lie in one component of the sphere without it. -/
theorem mem_component_unit_of_lt {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    (a : OnePoint ℂ) ∈ connectedComponentIn (unitCircle 0)ᶜ (b : OnePoint ℂ) := by
  refine (((convex_ball (0 : ℂ) 1).isPreconnected.image _ OnePoint.continuous_coe.continuousOn)
    ).subset_connectedComponentIn ⟨b, mem_ball_zero_iff.2 hb, rfl⟩ ?_ ⟨a, mem_ball_zero_iff.2 ha, rfl⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_compl_iff, coe_mem_unitCircle]
  exact (mem_ball_zero_iff.1 hv).ne

/-- Two points outside the unit circle lie in one component of the sphere without it. -/
theorem mem_component_unit_of_gt {a b : ℂ} (ha : 1 < ‖a‖) (hb : 1 < ‖b‖) :
    (a : OnePoint ℂ) ∈ connectedComponentIn (unitCircle 0)ᶜ (b : OnePoint ℂ) := by
  have inv : ∀ c : ℂ, 1 < ‖c‖ → (c : OnePoint ℂ) ∈
      sphereInv '' ((fun v : ℂ => (v : OnePoint ℂ)) '' Metric.ball 0 1) := fun c hc => by
    have h0 : c ≠ 0 := norm_pos_iff.1 (one_pos.trans hc)
    refine ⟨_, ⟨c⁻¹, mem_ball_zero_iff.2 (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc), rfl⟩, ?_⟩
    rw [sphereInv_coe_of_ne (inv_ne_zero h0), inv_inv]
  refine ((((convex_ball (0 : ℂ) 1).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    ).image _ continuous_sphereInv.continuousOn)).subset_connectedComponentIn (inv b hb) ?_ (inv a ha)
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  by_cases h0 : v = 0
  · subst h0
    rw [mem_compl_iff]
    exact fun h => infty_notMem_unitCircle (sphereInv_zero ▸ h)
  · rw [mem_compl_iff, sphereInv_coe_of_ne h0, coe_mem_unitCircle, norm_inv, inv_eq_one]
    exact (mem_ball_zero_iff.1 hv).ne

/-- The circles of the diagram of the two great circles. -/
theorem iUnion_lower_upper : (⋃ i, range (SpherePair.diagram.lower i)) = realCircle 0 ∧
    (⋃ j, range (SpherePair.diagram.upper j)) = unitCircle 0 :=
  ⟨(SpherePair.iUnion_range _).trans GreatCircles.range_realCurve,
    (SpherePair.iUnion_range _).trans GreatCircles.range_unitCurve⟩

end Published2.LinkFloer.Sphere
