/-
The ends of segments that meet only in common ends.
-/
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.CarriedStrands

/-!
# The ends of drawn segments

* `FoamCat.Sl2.mem_segment_left`, `FoamCat.Sl2.mem_segment_right`: horizontal and vertical segments.
* `FoamCat.Sl2.ThickSegments.IsEmbedded.eq_of_point_mem`: a point inside a segment is on no other
  one.
-/

open Set

namespace FoamCat.Sl2

/-- A horizontal segment. -/
theorem mem_segment_left {a b y : ℝ} (h : a ≤ b) {p : ℝ × ℝ} :
    p ∈ segment ℝ (a, y) (b, y) ↔ p.2 = y ∧ a ≤ p.1 ∧ p.1 ≤ b := by
  rw [← Prod.image_mk_segment_left, segment_eq_Icc h]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨p.1, hx, rfl⟩

/-- A vertical segment. -/
theorem mem_segment_right {x a b : ℝ} (h : a ≤ b) {p : ℝ × ℝ} :
    p ∈ segment ℝ (x, a) (x, b) ↔ p.1 = x ∧ a ≤ p.2 ∧ p.2 ≤ b := by
  rw [← Prod.image_mk_segment_right, segment_eq_Icc h]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨p.2, hy, rfl⟩

namespace ThickSegments

variable {S : ThickSegments} {e g : S.Index} {s : ℝ}

/-- The point with the ratio `0` is the tail. -/
@[simp]
theorem point_zero (e : S.Index) : S.point e 0 = S.tail e := AffineMap.lineMap_apply_zero _ _

/-- The point with the ratio `1` is the head. -/
@[simp]
theorem point_one (e : S.Index) : S.point e 1 = S.head e := AffineMap.lineMap_apply_one _ _

namespace IsEmbedded

variable (hS : S.IsEmbedded)
include hS

/-- The ratios of the ends of a segment are `0` and `1`. -/
theorem point_mem_ends_iff :
    S.point e s ∈ ({S.tail e, S.head e} : Set (ℝ × ℝ)) ↔ s = 0 ∨ s = 1 := by
  rw [mem_insert_iff, mem_singleton_iff, ← point_zero e, ← point_one e,
    (hS.point_injective e).eq_iff, (hS.point_injective e).eq_iff]

/-- A point inside a segment is on no other one. -/
theorem eq_of_point_mem (hs : s ∈ Ioo (0 : ℝ) 1) (h : S.point e s ∈ S.carrier g) : g = e := by
  by_contra hge
  have h₁ := (hS.meet g e hge ⟨h, mem_carrier.2 ⟨s, Ioo_subset_Icc_self hs, rfl⟩⟩).2
  exact (hS.point_mem_ends_iff.1 h₁).elim hs.1.ne' hs.2.ne

end IsEmbedded

end ThickSegments

end FoamCat.Sl2
