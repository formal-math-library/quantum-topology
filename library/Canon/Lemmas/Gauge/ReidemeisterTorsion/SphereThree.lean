/-
The sphere of dimension three, triangulated by the boundary of a simplex: faces and frames.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Acyclic
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Point
import Canon.Lemmas.Gauge.ReidemeisterTorsion.SphereValue
import Canon.Lemmas.Manifold.SphereTriangulation

/-!
# The triangulated sphere of dimension three and the trivial connection

The unit sphere of `ℝ⁴` is triangulated by the boundary of the simplex of dimension four
(`Manifold.sphereTriangulation 3`).  Its faces are the non-empty proper sets of the five
vertices, the complex `Gauge.IsReidemeisterTorsion.sphereFaces`, and the constant frames
`Gauge.suTwoFrame` are a system of frames of the trivial `SU(2)`-connection on it, with the
identity as transition matrices.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

open IsReidemeisterTorsion

/-- The faces of the triangulation of the sphere of dimension three by the boundary of the
simplex of dimension four are the non-empty proper sets of the five vertices. -/
theorem faces_sphereTriangulation : faces (Manifold.sphereTriangulation 3) = sphereFaces := by
  ext s
  rw [mem_faces]
  exact (by simp [sphereFaces] :
    ∀ s : Finset (Fin 5), (s.Nonempty ∧ s ≠ Finset.univ) ↔ s ∈ sphereFaces) s

/-- The constant frames `suTwoFrame` are a system of frames of the trivial `SU(2)`-connection
on the sphere of dimension three triangulated by the boundary of the simplex of dimension
four, with the identity as transition matrices. -/
theorem isFrameSystem_sphere_specialUnitaryGroup :
    IsFrameSystem (Connection.trivial (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (traceForm 2) (Manifold.sphereTriangulation 3)
      (fun s j => (openStarB (Manifold.sphereTriangulation 3) s).indicator fun _ => suTwoFrame j)
      (fun _ _ => 1) := by
  have hFS := isFrameSystem_trivial (I := 𝓡 3) (Manifold.sphereTriangulation 3) (fun _ => 1)
    (fun _ => by simp)
  simp only [rotatedFrame_one, Matrix.transpose_one, mul_one] at hFS
  exact hFS

end Gauge
