/-
The circle triangulated by the boundary of a triangle: faces and open stars.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleAngle
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Sections
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Value

/-!
# The faces and the open stars of the triangulated circle

The triangulation `Gauge.circleTriangulation` of the circle `ℝ / ℤ` by the boundary of a triangle
has the faces of the polygon with three vertices, and its open stars
(`Gauge.IsReidemeisterTorsion.openStarB`) are the sets `Gauge.circleStar`, over which the angles
of `Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleAngle` are defined.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

open Manifold IsReidemeisterTorsion

/-- The faces of the triangulated circle are those of the polygon with three vertices. -/
theorem faces_circleTriangulation : faces circleTriangulation = polygonFaces 0 := by
  ext s
  rw [mem_faces]
  exact (by decide : ∀ s : Finset (Fin 3),
    (s.Nonempty ∧ s ≠ Finset.univ) ↔ s ∈ polygonFaces 0) s

/-- The nonempty proper sets of vertices are the faces of the triangulated circle. -/
theorem mem_faces_circleTriangulation {s : Finset (Fin 3)} (h : s.Nonempty ∧ s ≠ Finset.univ) :
    s ∈ faces circleTriangulation :=
  mem_faces.2 h

/-- The open stars of the triangulated circle. -/
theorem openStarB_circleTriangulation (s : Finset (Fin 3)) :
    openStarB circleTriangulation s = circleStar s :=
  rfl

/-- The open star of a face does not contain the point at which the circle is cut. -/
theorem ne_angle_circleCut {s : Finset (Fin 3)} (hs : s ∈ faces circleTriangulation)
    {q : FlatTorus 1} (hq : q ∈ openStarB circleTriangulation s) :
    q ≠ FlatTorus.angle (circleCut s) :=
  ne_angle_circleCut_of_mem_circleStar (mem_faces.1 hs) hq

/-- Over the open star of a face `s'` containing the face `s`, the angles used for `s` and for
`s'` agree, except for the vertex `0` and the edge `{0, 2}`, where they differ by a full turn. -/
theorem circleLift_circleCut {s s' : Finset (Fin 3)} (hs : s ∈ faces circleTriangulation)
    (hs' : s' ∈ faces circleTriangulation) (hss' : s ⊆ s') {q : FlatTorus 1}
    (hq : q ∈ openStarB circleTriangulation s') :
    circleLift (circleCut s) q =
      circleLift (circleCut s') q - if s = {0} ∧ s' = {0, 2} then 1 else 0 :=
  circleLift_circleCut_of_mem_circleStar (mem_faces.1 hs) (mem_faces.1 hs') hss' hq

/-- The edges of the triangulated circle. -/
theorem eq_of_mem_faces_circleTriangulation_of_card {s : Finset (Fin 3)}
    (hs : s ∈ faces circleTriangulation) (hcard : s.card = 2) :
    s = {0, 1} ∨ s = {1, 2} ∨ s = {0, 2} := by
  rw [faces_circleTriangulation, polygonFaces_zero] at hs
  exact (by decide : ∀ s : Finset (Fin 3), s ∈ circleFaces → s.card = 2 →
    s = {0, 1} ∨ s = {1, 2} ∨ s = {0, 2}) s hs hcard

end Gauge
