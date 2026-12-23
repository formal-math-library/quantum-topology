/-
The handedness of the three pictures of an unoriented skein triple.
-/
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Basic

/-!
# The handedness of the three pictures

The three pictures of an unoriented skein triple are the three pairs of opposite edges of a
tetrahedron, in a cyclic order.  Two facts show which of the two cyclic orders it is.

* The edges `v₀v₁`, `v₂v₃` of the picture of `K₂` and the edges `v₀v₃`, `v₁v₂` of the picture of
  `K₁` are the four sides of the skew quadrilateral `v₀v₁v₂v₃`.  The straight segments from the
  point `(1 - s) v₀ + s v₁` to the point `(1 - s) v₃ + s v₂` sweep out a twisted rectangle with
  these sides.  Along its core, from the midpoint of `v₀v₃` to the midpoint of `v₁v₂`, the
  segments make a right-handed quarter turn.  The segments between the two edges `v₀v₂`, `v₃v₁`
  of the picture of `K₀` sweep out a second twisted rectangle, with the same core; there they make
  a left-handed quarter turn.
* The edges of the picture of `K₂`, directed from `v₁` to `v₀` and from `v₂` to `v₃`, cross
  positively, and the picture of `K₀` joins the tail of each to the head of the other.

A frame `(a, b, c)` of `ℝ³` is positively oriented when its determinant in the standard basis is
positive.  A segment that moves along the direction `c`, from the direction `a` to the direction
`b`, makes a right-handed turn when `(a, b, c)` is positively oriented.

## Main results

* `Knot.det_tetraVertex_quarterTurn_pos`, `Knot.det_tetraVertex_quarterTurn_neg`: the quarter
  turns of the two twisted rectangles.
* `Knot.det_tetraVertex_crossing_pos`: the edges of the picture of `K₂` cross positively.
* `Knot.skeinPicture_zero_eq_segment`: the picture of `K₀` joins tails to heads.
-/

open Set Metric

noncomputable section

namespace Knot

/-- The determinant of three vectors of `ℝ³` in the standard basis, in coordinates. -/
theorem det_basisFun_eq (a b c : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![a, b, c] =
      a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 + a 1 * b 2 * c 0 + a 2 * b 0 * c 1 -
        a 2 * b 1 * c 0 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply]
  ring

/-- **The twisted rectangle between the pictures of `K₂` and `K₁` makes a right-handed quarter
turn.**  The segments from the edge `v₀v₁` to the edge `v₃v₂` begin with the edge from `v₀` to
`v₃` and end with the edge from `v₁` to `v₂`, and their midpoints run along the core from the
midpoint of `v₀v₃` to the midpoint of `v₁v₂`.  The first direction `v₃ - v₀`, the last direction
`v₂ - v₁` and the direction of the core form a positively oriented frame, and the first two are
perpendicular. -/
theorem det_tetraVertex_quarterTurn_pos :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![tetraVertex 3 - tetraVertex 0, tetraVertex 2 - tetraVertex 1,
          midpoint ℝ (tetraVertex 1) (tetraVertex 2) -
            midpoint ℝ (tetraVertex 0) (tetraVertex 3)] ∧
      inner ℝ (tetraVertex 3 - tetraVertex 0) (tetraVertex 2 - tetraVertex 1) = 0 := by
  have h3 : (0 : ℝ) < (√3)⁻¹ := by positivity
  constructor
  · rw [det_basisFun_eq]
    simp [tetraVertex, midpoint_eq_smul_add]
    ring_nf
    linarith [pow_pos h3 3]
  · simp [tetraVertex, inner, Fin.sum_univ_three]
    ring

/-- **The twisted rectangle between the pictures of `K₁` and `K₀` makes a left-handed quarter
turn** along the same core.  The segments from the edge `v₀v₂` to the edge `v₃v₁` begin with
the edge from `v₀` to `v₃` and end with the edge from `v₂` to `v₁`, and their midpoints run
along the core from the midpoint of `v₀v₃` to the midpoint of `v₂v₁`.  The first direction
`v₃ - v₀`, the last direction `v₁ - v₂` and the direction of the core form a negatively oriented
frame, and the first two are perpendicular. -/
theorem det_tetraVertex_quarterTurn_neg :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![tetraVertex 3 - tetraVertex 0, tetraVertex 1 - tetraVertex 2,
          midpoint ℝ (tetraVertex 2) (tetraVertex 1) -
            midpoint ℝ (tetraVertex 0) (tetraVertex 3)] < 0 ∧
      inner ℝ (tetraVertex 3 - tetraVertex 0) (tetraVertex 1 - tetraVertex 2) = 0 := by
  have h3 : (0 : ℝ) < (√3)⁻¹ := by positivity
  constructor
  · rw [det_basisFun_eq]
    simp [tetraVertex, midpoint_eq_smul_add]
    ring_nf
    linarith [pow_pos h3 3]
  · simp [tetraVertex, inner, Fin.sum_univ_three]
    ring

/-- **The two edges of the picture of `K₂` cross positively** when they are directed from `v₁`
to `v₀` and from `v₂` to `v₃`: the two directions and the vector from a point of the second
edge to a point of the first form a positively oriented frame.  An eye that sees the first edge
in front of the second then sees the direction of the first turn counterclockwise, through
less than a half turn, to the direction of the second. -/
theorem det_tetraVertex_crossing_pos :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![tetraVertex 0 - tetraVertex 1, tetraVertex 3 - tetraVertex 2,
          tetraVertex 1 - tetraVertex 2] := by
  have h3 : (0 : ℝ) < (√3)⁻¹ := by positivity
  rw [det_basisFun_eq]
  simp [tetraVertex]
  ring_nf
  linarith [pow_pos h3 3]

/-- **The picture of `K₀` joins tails to heads.**  For the edges of the picture of `K₂` directed
from `v₁` to `v₀` and from `v₂` to `v₃`, the picture of `K₀` is the edge from the tail `v₁` of
the first to the head `v₃` of the second together with the edge from the tail `v₂` of the
second to the head `v₀` of the first. -/
theorem skeinPicture_zero_eq_segment :
    skeinPicture 0 =
      segment ℝ (tetraVertex 1) (tetraVertex 3) ∪ segment ℝ (tetraVertex 2) (tetraVertex 0) := by
  rw [skeinPicture_zero, image_thirdTurn_image_thirdTurn_tetraEdgePair,
    segment_symm ℝ (tetraVertex 0) (tetraVertex 2), segment_symm ℝ (tetraVertex 3) (tetraVertex 1),
    union_comm]

end Knot
