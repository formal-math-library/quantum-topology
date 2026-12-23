/-
The singular set and the ball at infinity of a web, seen in the coordinates of space.
-/
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SphereFrames
import Canon.Lemmas.InstantonFloer.Webs.CircleWeb

/-!
# The web and the ball at infinity in the coordinates of space

A positive number is the radius of a ball at infinity for a web exactly if its product with the
norm of every point of the web is less than one, so the round unit circle allows exactly the radii
less than one.  A point of space that is outside the ball at infinity lies on the singular set
exactly if it lies on the web.

## Main results

* `GaugeAnalysis.WebSharp.isBallRadius_iff`: ball radii in the coordinates of space.
* `GaugeAnalysis.WebSharp.isBallRadius_circle_iff`: the radii allowed by the round circle.
* `GaugeAnalysis.WebSharp.toSphere_mem_sharpSet_iff`: the singular set away from infinity.
-/

open scoped RealInnerProductSpace
open Set Metric InstantonWeb InstantonWeb.SphereModel InstantonWeb.FoamSphere

noncomputable section

namespace GaugeAnalysis.WebSharp

open GaugeAnalysis.WebAtlas (norm_mul_norm_eq_one)

/-- A point of space other than the origin has coordinates at infinity. -/
theorem exists_fromInfinity_eq {x : Space} (hx : x ≠ 0) :
    ∃ y, fromInfinity y = toSphere x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  refine ⟨vec (x 0 / ‖x‖ ^ 2) (x 1 / ‖x‖ ^ 2) (-(x 2 / ‖x‖ ^ 2)), sphere_ext fun k => ?_⟩
  have hv : ‖vec (x 0 / ‖x‖ ^ 2) (x 1 / ‖x‖ ^ 2) (-(x 2 / ‖x‖ ^ 2))‖ ^ 2 = (‖x‖ ^ 2)⁻¹ := by
    rw [norm_sq_space, vec_zero, vec_one, vec_two]
    have := norm_sq_space x
    field_simp
    linear_combination -this
  fin_cases k <;> simp [fromInfinity, toSphere, hv] <;> field_simp

/-- A positive number is the radius of a ball at infinity disjoint from the web exactly if its
product with the norm of each point of the web is less than one. -/
theorem isBallRadius_iff (K : Web) (r : ℝ) :
    IsBallRadius K r ↔ 0 < r ∧ ∀ x ∈ K.carrier, r * ‖x‖ < 1 := by
  refine and_congr_right fun hr => ⟨fun h x hx => ?_, fun h => ?_⟩
  · by_contra hge
    have hx0 : x ≠ 0 := fun e => hge (by simp [e])
    obtain ⟨y, hy⟩ := exists_fromInfinity_eq hx0
    refine disjoint_left.1 h (mem_image_of_mem _ hx) ⟨y, mem_closedBall_zero_iff.2 ?_, hy⟩
    have e := norm_mul_norm_eq_one hy.symm
    nlinarith [norm_pos_iff.2 hx0, norm_nonneg y]
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    have h1 := norm_mul_norm_eq_one e.symm
    rw [mem_closedBall_zero_iff] at hy
    nlinarith [h x hx, norm_nonneg x]

/-- The round unit circle allows exactly the radii less than one. -/
theorem isBallRadius_circle_iff (r : ℝ) :
    IsBallRadius CircleWeb.circle r ↔ 0 < r ∧ r < 1 := by
  rw [isBallRadius_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h x hx => ?_⟩
  · have := h _ CircleWeb.right_mem_circle
    have e : ‖vec 1 0 0‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_space]
      simp
    simpa [e] using this
  · obtain ⟨h2, h01⟩ := hx
    have e : ‖x‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_space, h2]
      simpa using h01
    rwa [e, mul_one]

/-- Outside the ball at infinity the singular set is the web. -/
theorem toSphere_mem_sharpSet_iff (K : Web) {r : ℝ} (hr : 0 < r) {x : Space}
    (hx : r * ‖x‖ ≤ 1) : toSphere x ∈ sharpSet K r ↔ x ∈ K.carrier := by
  refine ⟨?_, fun h => Or.inl ⟨x, h, rfl⟩⟩
  rintro (⟨z, hz, e⟩ | ⟨y, hy, e⟩)
  · rw [← WebAtlas.signedPoint_true] at e
    rwa [← WebAtlas.signedPoint_injective _ e]
  · have h1 := norm_mul_norm_eq_one e.symm
    have hb : ‖y‖ ^ 2 ≤ (3 * r / 8) ^ 2 := by
      rw [norm_sq_space]
      rcases hy with ⟨h0, hq⟩ | ⟨h0, hq⟩ <;> rw [h0]
      · have : -(3 * r / 8) ≤ y 0 := by nlinarith [sq_nonneg (y 1)]
        nlinarith
      · have : y 0 ≤ 3 * r / 8 := by nlinarith [sq_nonneg (y 2)]
        nlinarith
    have hy' : ‖y‖ ≤ 3 * r / 8 :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hb
    nlinarith [norm_nonneg x]

end GaugeAnalysis.WebSharp

end
