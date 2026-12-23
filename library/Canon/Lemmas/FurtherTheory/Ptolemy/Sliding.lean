/-
Points of the standard simplex moved along the rays from its corners.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Order.Field

/-!
# Sliding along the rays from the corners

A point of the tetrahedron with a coordinate above `1/2` is moved along the ray from that corner.
For the parameter `1` this stretches the truncated tetrahedron over the whole one, collapsing each
truncation triangle to its corner, and for the parameter `-1/3` it takes the tetrahedron without
its corners back into the truncated one.

## Main definitions and results

* `FurtherTheory.slide`: the coordinates of the moved point.
* `FurtherTheory.slide_slide`: the inverse of a slide.
-/

noncomputable section

open Set

namespace FurtherTheory

/-- The rate at which a coordinate above `1/2` slides. -/
def slideRate (a : ℝ) : ℝ :=
  max 0 (2 * a - 1) / (1 - a)

/-- The point `x` moved along the ray from the corner whose coordinate is above `1/2`. -/
def slide (r : ℝ) (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  x i + r * ∑ k, slideRate (x k) * ((if k = i then 1 else 0) - x i)

lemma slideRate_of_le {a : ℝ} (ha : a ≤ 1 / 2) : slideRate a = 0 := by
  rw [slideRate, max_eq_left (by linarith), zero_div]

lemma slideRate_of_ge {a : ℝ} (ha : 1 / 2 ≤ a) : slideRate a = (2 * a - 1) / (1 - a) := by
  rw [slideRate, max_eq_right (by linarith)]

/-- A point with no coordinate above `1/2` stays. -/
lemma slide_of_le {x : Fin 4 → ℝ} (hx : ∀ k, x k ≤ 1 / 2) (r : ℝ) : slide r x = x := by
  funext i
  simp [slide, slideRate_of_le (hx _)]

/-- A point with a coordinate of at least `1/2` moves on the line through that corner. -/
lemma slide_of_ge {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) {k : Fin 4} (hk : 1 / 2 ≤ x k)
    (r : ℝ) (i : Fin 4) :
    slide r x i = x i + r * ((2 * x k - 1) / (1 - x k) * ((if k = i then 1 else 0) - x i)) := by
  rw [slide, Finset.sum_eq_single k, slideRate_of_ge hk]
  · intro j _ hj
    have : x j + x k ≤ 1 := by
      rw [← hx.2, ← Finset.sum_pair hj]
      exact Finset.sum_le_univ_sum_of_nonneg hx.1
    rw [slideRate_of_le (by linarith), zero_mul]
  · simp

/-- The largest coordinate of the moved point. -/
lemma slide_corner {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) {k : Fin 4} (hk : 1 / 2 ≤ x k)
    (h1 : x k ≠ 1) (r : ℝ) : slide r x k = x k + r * (2 * x k - 1) := by
  have : 1 - x k ≠ 0 := sub_ne_zero.2 h1.symm
  rw [slide_of_ge hx hk, if_pos rfl]
  field_simp

lemma sum_slide {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (r : ℝ) : ∑ i, slide r x i = 1 := by
  simp only [slide, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm, hx.2]
  simp [← Finset.mul_sum, Finset.sum_sub_distrib, hx.2]

/-- The moved point is in the simplex as long as it does not pass the corner. -/
lemma slide_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (h1 : ∀ k, x k ≠ 1) {r : ℝ}
    (hr : -1 ≤ r) (hr' : ∀ k, r * (2 * x k - 1) ≤ 1 - x k) : slide r x ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun i => ?_, sum_slide hx r⟩
  by_cases h : ∀ k, x k ≤ 1 / 2
  · rw [slide_of_le h]
    exact hx.1 i
  obtain ⟨k, hk⟩ := not_forall.1 h
  have hk := (not_le.1 hk).le
  have hlt : x k < 1 := lt_of_le_of_ne ((Finset.single_le_sum (fun j _ => hx.1 j)
    (Finset.mem_univ k)).trans_eq hx.2) (h1 k)
  rcases eq_or_ne k i with rfl | hki
  · rw [slide_corner hx hk (h1 k)]
    nlinarith
  · rw [slide_of_ge hx hk, if_neg hki]
    have h2 : r * ((2 * x k - 1) / (1 - x k)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one (by linarith)]
      exact hr' k
    nlinarith [hx.1 i]

/-- Slides are undone by slides. -/
lemma slide_slide {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (h1 : ∀ k, x k ≠ 1) {r r' : ℝ}
    (hr : -1 / 2 < r) (hr' : r' * (1 + 2 * r) = -r) (hm : slide r x ∈ stdSimplex ℝ (Fin 4))
    (hm1 : ∀ k, slide r x k ≠ 1) : slide r' (slide r x) = x := by
  by_cases h : ∀ k, x k ≤ 1 / 2
  · rw [slide_of_le h, slide_of_le h]
  obtain ⟨k, hk⟩ := not_forall.1 h
  have hk := (not_le.1 hk).le
  have hA : 1 - x k ≠ 0 := sub_ne_zero.2 (h1 k).symm
  have hb := slide_corner hx hk (h1 k) r
  have hB : 1 - slide r x k ≠ 0 := sub_ne_zero.2 (hm1 k).symm
  have hbk : 1 / 2 ≤ slide r x k := by rw [hb]; nlinarith
  funext i
  rw [slide_of_ge hm hbk]
  have hy := slide_of_ge hx hk r i
  set d : ℝ := if k = i then 1 else 0
  rw [hy, hb] at *
  have hB' : 1 - (x k + r * (2 * x k - 1)) ≠ 0 := hB
  field_simp
  linear_combination (2 * x k - 1) * (d - x i) * (1 - (x k + r * (2 * x k - 1))) * hr'

/-- Sliding commutes with permutations of the coordinates. -/
lemma slide_comp (e : Equiv.Perm (Fin 4)) (r : ℝ) (x : Fin 4 → ℝ) (i : Fin 4) :
    slide r (x ∘ e) i = slide r x (e i) := by
  unfold slide
  rw [← Equiv.sum_comp e fun k => slideRate (x k) * ((if k = e i then 1 else 0) - x (e i))]
  simp [e.injective.eq_iff]

/-- A point on a face stays on it. -/
lemma slide_eq_zero {x : Fin 4 → ℝ} {i : Fin 4} (hi : x i = 0) (r : ℝ) : slide r x i = 0 := by
  rw [slide, hi, Finset.sum_eq_zero, mul_zero, add_zero]
  intro k _
  rcases eq_or_ne k i with rfl | hk
  · rw [hi, slideRate_of_le (by norm_num), zero_mul]
  · simp [hk]

/-- Sliding is continuous off the corners. -/
lemma continuous_slide {X : Type*} [TopologicalSpace X] {r : X → ℝ} {x : X → Fin 4 → ℝ}
    (hr : Continuous r) (hx : ∀ k, Continuous fun p => x p k) (h1 : ∀ p k, x p k ≠ 1)
    (i : Fin 4) : Continuous fun p => slide (r p) (x p) i :=
  (hx i).add (hr.mul (continuous_finsetSum _ fun k _ =>
    ((continuous_const.max ((continuous_const.mul (hx k)).sub continuous_const)).div
      (continuous_const.sub (hx k)) fun p => sub_ne_zero.2 (h1 p k).symm).mul
        (continuous_const.sub (hx i))))

end FurtherTheory

end
