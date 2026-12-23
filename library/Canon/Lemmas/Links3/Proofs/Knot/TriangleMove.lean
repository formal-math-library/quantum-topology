/-
The two conditions for a triangle move on a polygon agree.
-/
import Canon.Lemmas.Knot.ClosedPolygon
import Canon.Other.Proofs.Lemmas.Knot.Polygon.TriangleMove
import Canon.Published.PolygonalKnot.TriangleMove
import Mathlib.Analysis.Convex.Join

/-!
# Free triangles on a polygon

`Canon.Polygon.IsFreeTriangle m p c` describes the triangle with the apex `c` on the last edge of a
polygon of 3-space by coordinates; `Published.PolygonalKnot.IsFreeTriangle K A B c` describes the
triangle on the edge from `A` to `B` of any set `K`, by the intersection of the two sets.  On the
last edge of a polygon they agree.

## Main statement

* `Published3.Links.TriangleMove.isFreeTriangle_iff`
-/

namespace Published3.Links.TriangleMove

open Set _root_.Knot

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The points of a triangle in the coordinates of its first corner. -/
theorem mem_triangle_iff {a b c x : E} :
    x ∈ convexHull ℝ {a, b, c} ↔
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ x = a + s • (b - a) + t • (c - a) := by
  constructor
  · rw [convexHull_insert (by simp), convexHull_pair]
    simp only [convexJoin, mem_singleton_iff, iUnion_iUnion_eq_left, mem_iUnion, exists_prop]
    rintro ⟨y, ⟨u, w, hu, hw, huw, rfl⟩, u', w', hu', hw', huw', rfl⟩
    refine ⟨w' * u, w' * w, mul_nonneg hw' hu, mul_nonneg hw' hw, ?_, ?_⟩
    · rw [← mul_add, huw, mul_one]
      linarith
    · obtain rfl : u = 1 - w := by linarith
      obtain rfl : u' = 1 - w' := by linarith
      module
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    have h := (convex_convexHull ℝ {a, b, c}).sum_mem (t := Finset.univ) (w := ![1 - s - t, s, t])
      (z := ![a, b, c]) (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three, sub_add_eq_add_sub])
      (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
    convert h using 1
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    module

/-- A point of a triangle lies on the first side only if its coordinate at the third corner is
zero. -/
theorem eq_zero_of_mem_segment {a b c : E}
    (h : ∀ s t : ℝ, s • (b - a) + t • (c - a) = 0 → s = 0 ∧ t = 0) {s t : ℝ}
    (hx : a + s • (b - a) + t • (c - a) ∈ segment ℝ a b) : t = 0 := by
  obtain ⟨u, w, -, -, huw, e⟩ := hx
  obtain rfl : u = 1 - w := by linarith
  refine (h (s - w) t ?_).2
  linear_combination (norm := module) -e

/-- On the last edge of a polygon of 3-space, open or closed, the two notions of a free triangle
agree. -/
theorem isFreeTriangle_iff (m : ℕ) (p : ℕ → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) :
    Canon.Polygon.IsFreeTriangle m p c ↔ Published.PolygonalKnot.IsFreeTriangle
      (⋃ i < m, segment ℝ (p i) (p (i + 1))) (p (m - 1)) (p m) c := by
  rw [Published.PolygonalKnot.IsFreeTriangle, ← affineIndependent_iff_not_collinear_set,
    affineIndependent_triangle_iff]
  constructor
  · rintro ⟨h, hd⟩
    have hm : m - 1 < m := Nat.sub_one_lt fun h0 => one_ne_zero (h 1 0 (by simp [h0])).1
    have hm' : m - 1 + 1 = m := Nat.succ_pred_eq_of_pos (pos_of_gt hm)
    refine ⟨h, Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hx, hx'⟩
      obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 hx'
      rcases (Nat.le_sub_one_of_lt hi).eq_or_lt with rfl | hi1
      · rwa [hm'] at hi'
      · rw [segment_eq_image'] at hi'
        obtain ⟨r, hr, rfl⟩ := hi'
        obtain ⟨s, t, hs, ht, hst, e⟩ := mem_triangle_iff.1 hx
        rcases ht.eq_or_lt with rfl | ht
        · rw [e, segment_eq_image']
          exact ⟨s, ⟨hs, by linarith⟩, by simp⟩
        · exact absurd e (hd i hi1 r hr s t hs ht hst)
    · exact subset_inter (segment_subset_convexHull (by simp) (by simp)) fun x hx =>
        mem_iUnion₂.2 ⟨m - 1, hm, by rwa [hm']⟩
  · rintro ⟨h, hd⟩
    refine ⟨h, fun i hi r hr s t hs ht hst e => ht.ne' (eq_zero_of_mem_segment h (s := s) ?_)⟩
    refine hd.subset ⟨mem_triangle_iff.2 ⟨s, t, hs, ht.le, hst, rfl⟩,
      mem_iUnion₂.2 ⟨i, hi.trans_le (Nat.sub_le m 1), ?_⟩⟩
    rw [segment_eq_image']
    exact ⟨r, hr, e⟩

end Published3.Links.TriangleMove
