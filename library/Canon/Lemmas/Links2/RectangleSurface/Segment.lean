/-
The fat graph with one edge and two vertices, and the fold of a circle to a segment.
-/
import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical
import Canon.Lemmas.Links2.CodedTree.CircleNorm
import Canon.Published2.CodedTree

/-!
# A segment as a fat graph, and a circle folded to a segment

The distance from the origin on the circle of length one is a contour function, and its tree is a
segment: the points `s` and `1 - s` are identified.

## Main definitions

* `FatGraph.segment`: the fat graph with two vertices and one edge between them.

## Main results

* `UnitAddCircle.isContour_norm_add`: the distance from any point of the circle is a contour
  function.
* `UnitAddCircle.treeSetoid_norm`: the points `s` and `1 - s` of the circle are folded together.
* `UnitAddCircle.cos_eq_cos_of_norm_eq`: points at the same distance from the origin have the same
  cosine.
-/

open Set Real

/-- The fat graph with two vertices and one edge between them. Each of its two links points to the
vertex of the same name. -/
def FatGraph.segment : FatGraph Bool Bool where
  reverse := not
  reverse_reverse := Bool.not_not
  reverse_ne i := by cases i <;> simp
  target := id
  next := 1
  target_next _ := rfl
  sameCycle i j h := (show i = j from h) ▸ .refl _ _
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := Iff.rfl
  markedVertices := ∅
  target_ne_markedVertices _ _ h := h.elim

namespace UnitAddCircle

/-- The distance from the origin at a point of the unit interval. -/
theorem norm_coe_of_mem_Icc {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖(r : UnitAddCircle)‖ = 1 / 2 - |r - 1 / 2| := by
  rcases le_total r (1 / 2) with h | h
  · rw [norm_coe_of_abs_le (by rwa [abs_of_nonneg hr.1]), abs_of_nonneg hr.1,
      abs_of_nonpos (by linarith)]
    ring
  · have h1 : (r : UnitAddCircle) = ((r - 1 : ℝ) : UnitAddCircle) := by
      rw [← AddCircle.coe_add_period 1 (r - 1), sub_add_cancel]
    have h2 : |r - 1| = 1 - r := by rw [abs_of_nonpos (by linarith [hr.2])]; ring
    rw [h1, norm_coe_of_abs_le (by linarith), h2, abs_of_nonneg (by linarith)]
    ring

/-- The distance from any point of the circle is a contour function. -/
theorem isContour_norm_add (c : UnitAddCircle) :
    Published2.CodedTree.IsContour fun x : UnitAddCircle => ‖x + c‖ := by
  refine ⟨by fun_prop, fun _ => norm_nonneg _, ⟨-c, by simp⟩, ?_⟩
  obtain ⟨s, hs, h⟩ := exists_norm_add_eq
  refine ⟨(· + c) ⁻¹' s, hs.preimage (add_left_injective c).injOn, fun x hx => ?_⟩
  obtain ⟨σ, hσ⟩ := h (x + c) hx
  exact ⟨σ, hσ.mono fun t ht => by rwa [add_right_comm]⟩

/-- The distance from the origin codes a segment: the points `s` and `1 - s` are folded together. -/
theorem treeSetoid_norm {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Published2.CodedTree.treeSetoid (fun t : ℝ => ‖(t : UnitAddCircle)‖) s (1 - s) := by
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h : |1 - s - 1 / 2| = |s - 1 / 2| := by
    rw [← abs_neg]
    ring_nf
  refine ⟨?_, fun r hr => ?_⟩
  · simp only [norm_coe_of_mem_Icc hs, norm_coe_of_mem_Icc hs', h]
  · have hr' : r ∈ Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1).ordConnected.uIcc_subset hs hs' hr
    simp only [norm_coe_of_mem_Icc hs, norm_coe_of_mem_Icc hr']
    have : |r - 1 / 2| ≤ |s - 1 / 2| := by
      rcases mem_uIcc.1 hr with h' | h'
      · rw [abs_of_nonpos (by linarith : s - 1 / 2 ≤ 0), abs_le]
        constructor <;> linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ s - 1 / 2), abs_le]
        constructor <;> linarith
    linarith

/-- Two points of the circle at the same distance from the origin have the same cosine. -/
theorem cos_eq_cos_of_norm_eq {s t : ℝ} (h : ‖(s : UnitAddCircle)‖ = ‖(t : UnitAddCircle)‖) :
    cos (2 * π * s) = cos (2 * π * t) := by
  have key : ∀ r : ℝ, cos (2 * π * r) = cos (2 * π * ‖(r : UnitAddCircle)‖) := fun r => by
    have h1 : ‖(r : UnitAddCircle)‖ = |r - round r| := by
      rw [AddCircle.norm_eq]
      simp
    have h2 : 2 * π * |r - round r| = |2 * π * (r - round r)| := by
      rw [abs_mul, abs_of_pos two_pi_pos]
    rw [h1, h2, cos_abs, mul_sub, mul_comm (2 * π) (round r : ℝ), cos_sub_int_mul_two_pi]
  rw [key s, key t, h]

end UnitAddCircle
