/-
Coordinates of a half-plane in front of a side of the plane triangle.
-/
import Canon.Lemmas.Manifold.HalfLineShrink
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.Surface.IdealTriangulation.SmoothInverse

/-!
# Coordinates in front of a side of the triangle

The coordinates `(x, y)` of the half-plane `0 ≤ x` are laid over the plane triangle by an affine map
which sends the line `x = 0` to the line of the side `b`.  The triangle is the part
`x + |y| ≤ 26`, with the side `b + 2` where `y` is positive and the side `b + 1` where it is
negative.  The half-plane is squeezed into this part by a map that is the identity near the standard
half-disc.

## Main definitions

* `FurtherTheory.TriangleFrame.spread b`: the affine map.
* `FurtherTheory.TriangleFrame.squeeze`: the half-plane, squeezed.
-/

open scoped ContDiff
open Set Surface SmoothReparam

noncomputable section

namespace FurtherTheory.TriangleFrame

/-- The affine map of the plane that lays the coordinates `(x, y)` over the triangle: the point has
the barycentric coordinates `x / 26` for the vertex opposite to the side `b`, and
`(26 - x + y) / 52` and `(26 - x - y) / 52` for the ends of this side. -/
def spread (b : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  triangleToPlane fun i => ![(26 - z 0 + z 1) / 52, (26 - z 0 - z 1) / 52, z 0 / 26] (i - b)

/-- The linear part of the affine map. -/
def spreadLinear (b : Fin 3) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => triangleToPlane fun i =>
        ![(-v 0 + v 1) / 52, (-v 0 - v 1) / 52, v 0 / 26] (i - b)
      map_add' := fun v w => by
        ext i
        fin_cases b <;> fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by
        ext i
        fin_cases b <;> fin_cases i <;> simp <;> ring }

variable {b : Fin 3} {z w : EuclideanSpace ℝ (Fin 2)}

/-- The barycentric coordinates of the image. -/
theorem planeToTriangle_spread (b : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) :
    planeToTriangle (spread b z) b = (26 - z 0 + z 1) / 52 ∧
      planeToTriangle (spread b z) (b + 1) = (26 - z 0 - z 1) / 52 ∧
      planeToTriangle (spread b z) (b + 2) = z 0 / 26 := by
  fin_cases b <;> simp [spread, planeToTriangle] <;> ring

/-- The affine map and its linear part. -/
theorem spread_eq (b : Fin 3) : spread b = fun z => spreadLinear b z + spread b 0 := by
  funext z
  ext i
  fin_cases b <;> fin_cases i <;> simp [spread, spreadLinear] <;> ring

/-- The linear part is the derivative. -/
theorem hasFDerivAt_spread (b : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (spread b) (spreadLinear b) z := by
  rw [spread_eq]
  exact (spreadLinear b).hasFDerivAt.add_const _

/-- The affine map is smooth. -/
theorem contDiff_spread (b : Fin 3) : ContDiff ℝ ∞ (spread b) := by
  rw [spread_eq]
  exact (spreadLinear b).contDiff.add contDiff_const

/-- The affine map is injective. -/
theorem spread_injective (b : Fin 3) : Function.Injective (spread b) := fun z w e => by
  obtain ⟨h0, -, h2⟩ := planeToTriangle_spread b z
  obtain ⟨h0', -, h2'⟩ := planeToTriangle_spread b w
  rw [e] at h0 h2
  ext i
  fin_cases i
  · show z 0 = w 0
    linarith
  · show z 1 = w 1
    linarith

/-- The points in the triangle. -/
theorem spread_mem (h0 : 0 ≤ z 0) (h0' : z 0 < 26) (h1 : |z 1| < 26) (h : z 0 + |z 1| ≤ 26) :
    spread b z ∈ planeToTriangle ⁻¹' idealTriangle := by
  obtain ⟨e0, e1, e2⟩ := planeToTriangle_spread b z
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  have hcases : ∀ b i : Fin 3, i = b ∨ i = b + 1 ∨ i = b + 2 := by decide
  have h4 := le_abs_self (z 1)
  have h5 := neg_abs_le (z 1)
  refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · rcases hcases b i with rfl | rfl | rfl <;> linarith
  · simp [planeToTriangle, Fin.sum_univ_three]
    ring
  · rcases hcases b i with rfl | rfl | rfl <;> intro e <;> linarith

/-- The half-plane, squeezed into the part `x < 13`, `|y| < 13`. -/
def squeeze (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[shrink 13 (z 0), -shrink 13 (-shrink 13 (z 1))]

/-- The squeezing map is the identity near the standard half-disc. -/
theorem squeeze_eq (h0 : z 0 ≤ 13 / 4) (h1 : |z 1| ≤ 13 / 4) : squeeze z = z := by
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  ext i
  fin_cases i
  · exact shrink_of_le (by norm_num) h0
  · show -shrink 13 (-shrink 13 (z 1)) = z 1
    rw [shrink_of_le (by norm_num) h3, shrink_of_le (by norm_num) (by linarith), neg_neg]

end FurtherTheory.TriangleFrame
