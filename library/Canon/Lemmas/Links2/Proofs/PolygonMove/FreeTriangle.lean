/-
Free triangles and triangle moves of closed polygons.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.LoopMoves
import Canon.Published.PolygonalKnot.TriangleMove

/-!
# Free triangles of closed polygons

The proof on tower maps puts a new vertex on an edge of a family of closed polygons when the
triangle on the edge and the new vertex is free.  If the polygons are simple and disjoint, this says
that the triangle is free on this edge in the official sense, and the family with the new vertex
arises by the triangle move.

## Main results

* `Published2.Links.PolygonMove.isFreeTriangle_iff`
* `Published2.Links.PolygonMove.points_insert`
-/

open Set
open Published.PolygonalKnot
open LowDimensionalTopology.Tower hiding IsFreeTriangle

namespace Published2.Links.PolygonMove

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points on a family of closed polygons. -/
def points (P : Loops k E) : Set E := ⋃ i, range (P.curve i)

theorem curve_mem_points (P : Loops k E) (i : Fin k) (t : ℝ) : P.curve i t ∈ points P :=
  mem_iUnion.2 ⟨i, t, rfl⟩

/-- The edges of a closed polygon as pieces of its curve. -/
theorem segment_eq_image_curve (P : Loops k E) (i : Fin k) (p : ℕ) :
    segment ℝ (P.pt i p) (P.pt i (p + 1)) = P.curve i '' Icc (p : ℝ) (p + 1) := by
  have he : ∀ t ∈ Icc (0 : ℝ) 1,
      P.pt i p + t • (P.pt i (p + 1) - P.pt i p) = P.curve i (p + t) := fun t ht => by
    simpa using (P.curve_edge i p ht).symm
  rw [segment_eq_image', image_congr he, ← image_image (P.curve i) fun t => (p : ℝ) + t,
    image_const_add_Icc, add_zero]

/-- Every point of a curve has a parameter in the period after a given one. -/
private theorem exists_mem_Ico (P : Loops k E) (l : Fin k) (a t : ℝ) :
    ∃ s ∈ Ico a (a + P.len l), P.curve l s = P.curve l t := by
  have hl : (0 : ℝ) < P.len l := Nat.cast_pos.2 (P.len_pos l)
  refine ⟨toIcoMod hl a t, toIcoMod_mem_Ico hl a t, ?_⟩
  rw [← P.curve_add_mul l _ (toIcoDiv hl a t), ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]

/-- The vertices are the points of the curve at the integers. -/
private theorem curve_natCast (P : Loops k E) (i : Fin k) (p : ℕ) :
    P.curve i p = P.pt i p ∧ P.curve i (p + 1) = P.pt i (p + 1) := by
  constructor
  · simpa using P.curve_edge i p (t := 0) ⟨le_rfl, zero_le_one⟩
  · simpa using P.curve_edge i p (t := 1) ⟨zero_le_one, le_rfl⟩

/-- In a simple family the other pieces of the curves meet an edge only in its ends. -/
private theorem eq_of_mem_segment {P : Loops k E} (hP : P.IsSimple) {i₀ : Fin k} {p : ℕ}
    {i : Fin k} {t : ℝ} (h : P.curve i t ∈ segment ℝ (P.pt i₀ p) (P.pt i₀ (p + 1))) :
    i = i₀ ∧ (t ∈ Icc ((p : ℝ) + 1) (p + P.len i₀) →
      P.curve i t = P.pt i₀ p ∨ P.curve i t = P.pt i₀ (p + 1)) := by
  rw [segment_eq_image_curve] at h
  obtain ⟨s, hs, hst⟩ := h
  obtain ⟨rfl, w, rfl⟩ := hP i₀ i s t hst
  refine ⟨rfl, fun ht => ?_⟩
  rw [Loops.per] at ht
  rw [← hst]
  have hlen : (1 : ℝ) ≤ P.len i₀ := Nat.one_le_cast.2 (P.len_pos i₀)
  have hw0 : -1 < w := by
    by_contra! hw
    have : (w : ℝ) ≤ -1 := by exact_mod_cast hw
    nlinarith [ht.1, hs.2]
  rcases eq_or_lt_of_le (show 0 ≤ w by omega) with rfl | hw
  · right
    rw [← (curve_natCast P i₀ p).2]
    congr 1
    have := ht.1
    simp only [Int.cast_zero, zero_mul, add_zero] at this
    exact le_antisymm hs.2 this
  · left
    rw [← (curve_natCast P i₀ p).1]
    congr 1
    have : (1 : ℝ) ≤ w := by exact_mod_cast hw
    refine le_antisymm ?_ hs.1
    nlinarith [ht.2]

/-- **Free triangles.** In a family of simple disjoint closed polygons, a triangle on an edge is free
in the sense of the proof exactly if the edge is not the last one of its polygon and the triangle is
free on it in the official sense. -/
theorem isFreeTriangle_iff {P : Loops k E} (hP : P.IsSimple) {i₀ : Fin k} {p : ℕ} {z : E} :
    LowDimensionalTopology.Tower.IsFreeTriangle P i₀ p z ↔
      p + 1 < P.len i₀ ∧ IsFreeTriangle (points P) (P.pt i₀ p) (P.pt i₀ (p + 1)) z := by
  obtain ⟨hx, hy⟩ := curve_natCast P i₀ p
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, affineIndependent_iff_not_collinear_set.1 h1, Subset.antisymm ?_ fun w hw =>
      ⟨segment_subset_convexHull (by simp) (by simp) hw, ?_⟩⟩
    · rintro w ⟨hw, hw'⟩
      obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hw'
      have hend : P.curve l t = P.pt i₀ p ∨ P.curve l t = P.pt i₀ (p + 1) →
          P.curve l t ∈ segment ℝ (P.pt i₀ p) (P.pt i₀ (p + 1)) := by
        rintro (h | h) <;> rw [h]
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      rcases ne_or_eq l i₀ with hl | rfl
      · exact hend (h2 l hl t hw)
      obtain ⟨s, hs, hst⟩ := exists_mem_Ico P l p t
      rcases le_total s (p + 1) with hs' | hs'
      · rw [segment_eq_image_curve]
        exact ⟨s, ⟨hs.1, hs'⟩, hst⟩
      · rw [← hst] at hw hend ⊢
        exact hend (h3 s ⟨hs', hs.2.le⟩ hw)
    · rw [segment_eq_image_curve] at hw
      obtain ⟨t, -, rfl⟩ := hw
      exact curve_mem_points P i₀ t
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, affineIndependent_iff_not_collinear_set.2 h1, fun i hi t ht => ?_, fun t ht ht' =>
      (eq_of_mem_segment hP (h2.le ⟨ht', curve_mem_points P i₀ t⟩)).2 ht⟩
    exact absurd (eq_of_mem_segment hP (h2.le ⟨ht, curve_mem_points P i t⟩)).1 hi

/-- **New vertices.** A new vertex between the ends of an edge of a family of simple disjoint closed
polygons pushes this edge. -/
theorem points_insert {P : Loops k E} (hP : P.IsSimple) (i₀ : Fin k) (p : ℕ) (z : E) :
    points (P.insert i₀ p z) = pushEdge (points P) (P.pt i₀ p) (P.pt i₀ (p + 1)) z := by
  have hleft : ∀ t ∈ Icc (0 : ℝ) 1,
      (P.insert i₀ p z).curve i₀ (p + t) ∈ segment ℝ (P.pt i₀ p) z := fun t ht => by
    rw [(P.curve_insert_window i₀ p z ht).1, segment_eq_image']
    exact ⟨t, ht, rfl⟩
  have hright : ∀ t ∈ Icc (0 : ℝ) 1,
      (P.insert i₀ p z).curve i₀ (p + 1 + t) ∈ segment ℝ z (P.pt i₀ (p + 1)) := fun t ht => by
    rw [(P.curve_insert_window i₀ p z ht).2, segment_eq_image']
    exact ⟨t, ht, rfl⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    rcases ne_or_eq i i₀ with hi | rfl
    · rw [P.curve_insert_of_ne i₀ p z hi]
      exact Or.inl ⟨curve_mem_points P i t, fun h => hi (eq_of_mem_segment hP h).1⟩
    obtain ⟨s, hs, hst⟩ := exists_mem_Ico (P.insert i p z) i p t
    rw [← hst]
    rw [P.len_insert_self, Nat.cast_succ] at hs
    rcases le_total s (p + 1) with h1 | h1
    · have := hleft (s - p) ⟨by linarith [hs.1], by linarith⟩
      rw [add_sub_cancel] at this
      exact Or.inr (Or.inl this)
    rcases le_total s (p + 1 + 1) with h2 | h2
    · have := hright (s - (p + 1)) ⟨by linarith, by linarith⟩
      rw [add_sub_cancel] at this
      exact Or.inr (Or.inr this)
    have h3 : s - 1 ∈ Icc ((p : ℝ) + 1) (p + P.len i) := ⟨by linarith, by linarith [hs.2]⟩
    have h4 := P.curve_insert_shift i p z h3
    rw [sub_add_cancel] at h4
    rw [h4]
    by_cases h5 : P.curve i (s - 1) ∈ segment ℝ (P.pt i p) (P.pt i (p + 1))
    · rcases (eq_of_mem_segment hP h5).2 h3 with h6 | h6 <;> rw [h6]
      exacts [Or.inr (Or.inl (left_mem_segment ℝ _ _)), Or.inr (Or.inr (right_mem_segment ℝ _ _))]
    · exact Or.inl ⟨curve_mem_points P i _, h5⟩
  · rintro (⟨hx, hx'⟩ | hx | hx)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      rcases ne_or_eq i i₀ with hi | rfl
      · rw [← P.curve_insert_of_ne i₀ p z hi]
        exact curve_mem_points _ i t
      obtain ⟨s, hs, hst⟩ := exists_mem_Ico P i p t
      rw [← hst] at hx' ⊢
      rcases le_total s (p + 1) with h1 | h1
      · refine absurd ?_ hx'
        rw [segment_eq_image_curve]
        exact ⟨s, ⟨hs.1, h1⟩, rfl⟩
      · rw [← P.curve_insert_shift i p z ⟨h1, hs.2.le⟩]
        exact curve_mem_points _ i _
    · rw [segment_eq_image'] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact mem_of_eq_of_mem (P.curve_insert_window i₀ p z ht).1.symm (curve_mem_points _ i₀ _)
    · rw [segment_eq_image'] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact mem_of_eq_of_mem (P.curve_insert_window i₀ p z ht).2.symm (curve_mem_points _ i₀ _)

end Published2.Links.PolygonMove
