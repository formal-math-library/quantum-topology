import Canon.Lemmas.Skein.TangleDiagram.Examples

/-!
# Nested arcs of parabola in the half-plane

The parts in the half-plane of the parabolas `x₀ = r² - x₁²`, for positive `r`, are nested arcs
with their end points on the boundary line.  Each of them can be pushed into the boundary line,
with its end points fixed, inside the region that it cuts off.

## Main definitions and statements

* `Published2.NestedArcs.arc r`: the arc, run through from `(0, -r)` to `(0, r)`.
* `Published2.NestedArcs.push r`: the push into the boundary line.
* `Published2.NestedArcs.push_notMem_range_arc`: the push misses the arcs further out.
-/

open Set Skein HalfPlaneBand
open scoped Manifold

noncomputable section

namespace Published2.NestedArcs

/-- The push of the arc of the parabola `x₀ = r² - x₁²` into the boundary line: at the time `u` the
first coordinates are multiplied by `1 - u`. -/
def push (r : ℝ) (z : unitInterval × unitInterval) : EuclideanHalfSpace 2 :=
  pt ((1 - z.1) * (4 * r ^ 2 * (z.2 * (1 - z.2)))) (r * (2 * z.2 - 1))

/-- The part in the half-plane of the parabola `x₀ = r² - x₁²`, run through from `(0, -r)` to
`(0, r)`. -/
def arc (r : ℝ) (t : unitInterval) : EuclideanHalfSpace 2 :=
  push r (0, t)

/-- The first coordinate of a point of the push. -/
theorem push_val_zero (r : ℝ) (z : unitInterval × unitInterval) :
    (push r z).val 0 = (1 - z.1) * (4 * r ^ 2 * (z.2 * (1 - z.2))) := by
  have h : 0 ≤ (z.2 : ℝ) * (1 - z.2) := mul_nonneg z.2.2.1 (sub_nonneg.2 z.2.2.2)
  rw [push, pt_val_zero, max_eq_left (mul_nonneg (sub_nonneg.2 z.1.2.2) (by positivity))]

/-- The second coordinate of a point of the push. -/
theorem push_val_one (r : ℝ) (z : unitInterval × unitInterval) :
    (push r z).val 1 = r * (2 * z.2 - 1) :=
  pt_val_one _ _

/-- The push is continuous. -/
theorem continuous_push (r : ℝ) : Continuous (push r) := by
  refine (𝓡∂ 2).continuous_symm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i
  · exact (by fun_prop : Continuous fun z : unitInterval × unitInterval =>
      (1 - (z.1 : ℝ)) * (4 * r ^ 2 * (z.2 * (1 - z.2))))
  · exact (by fun_prop : Continuous fun z : unitInterval × unitInterval => r * (2 * (z.2 : ℝ) - 1))

/-- The push fixes the end points of the arc. -/
theorem push_ends (r : ℝ) (u : unitInterval) :
    push r (u, 0) = arc r 0 ∧ push r (u, 1) = arc r 1 := by
  constructor <;> simp [arc, push]

/-- At the end of the push the arc lies in the boundary line, which is one boundary edge. -/
theorem push_one_mem (r : ℝ) (t : unitInterval) :
    push r (1, t) ∈ connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (arc r 0) := by
  refine (isPreconnected_iff_preconnectedSpace.2
    connectedSpace_boundary_halfPlane.toPreconnectedSpace).subset_connectedComponentIn
      ?_ subset_rfl ?_
  · exact (Manifold.mem_boundary_euclideanHalfSpace_iff _).2 (by rw [arc, push_val_zero]; simp)
  · exact (Manifold.mem_boundary_euclideanHalfSpace_iff _).2 (by rw [push_val_zero]; simp)

/-- The push of an arc misses the arcs further out. -/
theorem push_notMem_range_arc {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (z : unitInterval × unitInterval) : push r z ∉ range (arc s) := by
  rintro ⟨t, e⟩
  have e0 := congrArg (fun z : EuclideanHalfSpace 2 => z.val 0) e
  have e1 := congrArg (fun z : EuclideanHalfSpace 2 => z.val 1) e
  simp only [arc, push_val_zero, push_val_one] at e0 e1
  have h0 : 0 ≤ (z.2 : ℝ) * (1 - z.2) := mul_nonneg z.2.2.1 (sub_nonneg.2 z.2.2.2)
  have h1 : (1 - (z.1 : ℝ)) * (4 * r ^ 2 * (z.2 * (1 - z.2))) ≤ 4 * r ^ 2 * (z.2 * (1 - z.2)) :=
    mul_le_of_le_one_left (by positivity) (by linarith [z.1.2.1])
  have h2 : r ^ 2 < s ^ 2 := by nlinarith
  have h3 : (s * (2 * t - 1)) ^ 2 = (r * (2 * z.2 - 1)) ^ 2 := by rw [e1]
  simp only [Set.Icc.coe_zero, sub_zero, one_mul] at e0
  linarith

/-- A path in the boundary line between the end points of an arc meets the arcs further in. -/
theorem exists_mem_range_arc {r s : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    {q : unitInterval → EuclideanHalfSpace 2} (hq : Continuous q)
    (hb : ∀ t, q t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (h0 : q 0 = arc r 0)
    (h1 : q 1 = arc r 1) : ∃ t, q t ∈ range (arc s) := by
  have hc : Continuous fun t => (q t).val 1 :=
    (EuclideanSpace.proj 1).continuous.comp (continuous_subtype_val.comp hq)
  have e0 : (q 0).val 1 = -r := by
    rw [h0, arc, push_val_one]
    simp
  have e1 : (q 1).val 1 = r := by
    rw [h1, arc, push_val_one]
    norm_num
  obtain ⟨t, ht⟩ := (isPreconnected_range hc).Icc_subset ⟨0, e0⟩ ⟨1, e1⟩
    (⟨by linarith, by linarith⟩ : s ∈ Icc (-r) r)
  refine ⟨t, 1, Subtype.ext ?_⟩
  have hb' : (q t).val 0 = 0 := (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 (hb t)
  ext i
  fin_cases i
  · change (arc s 1).val 0 = (q t).val 0
    rw [hb', arc, push_val_zero]
    simp
  · change (arc s 1).val 1 = (q t).val 1
    rw [arc, push_val_one]
    refine Eq.trans ?_ ht.symm
    norm_num

end Published2.NestedArcs
