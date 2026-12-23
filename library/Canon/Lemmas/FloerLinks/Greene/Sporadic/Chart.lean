/-
The chart of meridian angle and turns on the surface of genus two, with both passes of the tunnel.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Knot

/-!
# Points of the chart of the surface

The angle and the turns of a point off the right hole, or at its two ends on the axis, give a
point of the surface on both sides.  The two ends are the two points where curves in this chart
pass through the tunnel.

## Main results

* `FloerLinks.Greene.Sporadic.IsChartPoint`: the parameters used.
* `IsChartPoint.mem_sideOne`, `IsChartPoint.mem_sideTwo`: the points lie on both sides.
-/

open Filter Manifold3 Manifold3.TunnelOne
open scoped Topology

noncomputable section

namespace FloerLinks.Greene.Sporadic

open Knot.SphereTunnel (S3)
open SolidTorusBraid

/-- An angle and turns off the right hole, or on its boundary over one of its two ends. -/
def IsChartPoint (p : ℝ × ℝ) : Prop :=
  0 < holeFn p.1 p.2 ∨
    holeFn p.1 p.2 = 0 ∧ (meridRadius p.1 = lowEnd ∨ meridRadius p.1 = highEnd)

/-- The hole function is not negative at these points. -/
theorem IsChartPoint.nonneg {p : ℝ × ℝ} (h : IsChartPoint p) : 0 ≤ holeFn p.1 p.2 := by
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.ge

/-- The point of the surface lies on the first side. -/
theorem IsChartPoint.mem_sideOne {p : ℝ × ℝ} (h : IsChartPoint p) :
    surfacePoint p.1 p.2 ∈ sideOne :=
  surfacePoint_mem_sideOne h.nonneg

/-- Along the far end of the hole the hole function is a square. -/
theorem holeFn_farEnd {a : ℝ} (ha : meridRadius a = highEnd) (x : ℝ) :
    holeFn a x = 2 * (lowEnd + highEnd) * highEnd * Real.sin (Real.pi * x) ^ 2 := by
  rw [holeFn, ha, show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul, Real.sin_sq]
  ring

/-- The point of the surface lies on the second side. -/
theorem IsChartPoint.mem_sideTwo {p : ℝ × ℝ} (h : IsChartPoint p) :
    surfacePoint p.1 p.2 ∈ sideTwo := by
  obtain ⟨a, x⟩ := p
  rcases h with h | ⟨h0, hl | hh⟩
  · exact surfacePoint_mem_sideTwo (Or.inl h)
  · exact surfacePoint_mem_sideTwo (Or.inr hl)
  simp only at h0 hh ⊢
  have hh0 : 0 < highEnd := by linarith [highEnd_bounds.1]
  have hl0 : 0 < lowEnd := by linarith [lowEnd_bounds.1]
  have hsin : Real.sin (Real.pi * x) = 0 := by
    rw [holeFn_farEnd hh] at h0
    have hne : 2 * (lowEnd + highEnd) * highEnd ≠ 0 := by positivity
    simpa [hne] using h0
  have ht : Tendsto (fun n : ℕ => surfacePoint a (x + 1 / ((n : ℝ) + 2))) atTop
      (𝓝 (surfacePoint a x)) := by
    refine ((continuous_surfacePoint.comp (continuous_const.prodMk continuous_id)).tendsto x).comp
      ?_
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.add h0
  refine isClosed_closure.mem_of_tendsto ht
    (Eventually.of_forall fun n => surfacePoint_mem_sideTwo_of_pos ?_)
  have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
  have hc : Real.cos (Real.pi * x) ≠ 0 := fun h => by
    have := Real.sin_sq_add_cos_sq (Real.pi * x)
    rw [hsin, h] at this
    norm_num at this
  have hne : Real.sin (Real.pi * (x + 1 / ((n : ℝ) + 2))) ≠ 0 := by
    rw [mul_add, Real.sin_add, hsin, zero_mul, zero_add]
    refine mul_ne_zero hc (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    nlinarith [Real.pi_pos]
  rw [holeFn_farEnd hh]
  exact mul_pos (by positivity) (sq_pos_iff.2 hne)

/-- The chart as a map to the sphere. -/
def chartMap : C(ℝ × ℝ, S3) :=
  ⟨fun p => surfacePoint p.1 p.2, continuous_surfacePoint⟩

/-- The parameters of the points used. -/
def chartDomain : Set (ℝ × ℝ) := {p | IsChartPoint p}

/-- The chart into the first side. -/
def chartOne : C(↥chartDomain, ↥sideOne) :=
  ⟨fun p => ⟨chartMap p, p.2.mem_sideOne⟩,
    (chartMap.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The chart into the second side. -/
def chartTwo : C(↥chartDomain, ↥sideTwo) :=
  ⟨fun p => ⟨chartMap p, p.2.mem_sideTwo⟩,
    (chartMap.continuous.comp continuous_subtype_val).subtype_mk _⟩

end FloerLinks.Greene.Sporadic

end
