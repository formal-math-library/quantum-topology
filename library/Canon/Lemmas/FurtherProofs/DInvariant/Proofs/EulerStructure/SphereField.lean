import Canon.EulerStructure.RelativeVectorField
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.QuaternionFrame
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Vector fields without zeros of the 3-sphere are homologous

The tangent bundle of the 3-sphere of unit quaternions is trivialised by the quaternion frame `x ↦
(x i, x j, x k)` (`FurtherProofs.DInvariant.Manifold.quatFrame`), so a vector field is a map to
`ℝ³`, its coefficients, and it has no zeros when the coefficients do not vanish together. The
complement of a point of the sphere is contractible and the space of non-zero vectors of `ℝ³` is
path-connected; hence on the complement of any point the coefficients of two fields without zeros
are homotopic through maps without zeros, and the two fields are joined by a homotopy of fields
without zeros: they are homologous in the sense of Turaev.

## Main results

* `FurtherProofs.DInvariant.Manifold3.isRelativeVectorField_quatFrame_single`: the field `x ↦ x i`
  is a relative vector field of the sphere. -/

open scoped Manifold ContDiff

open Set Metric

namespace FurtherProofs.DInvariant.Manifold3

open SmoothEulerStructure

/-- The field `x ↦ x i` of the 3-sphere of unit quaternions is a relative vector field: it is
continuous and has no zeros, and the sphere has no boundary. -/
theorem isRelativeVectorField_quatFrame_single :
    IsRelativeVectorField (𝓡 3) (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      Manifold.quatFrame x (EuclideanSpace.single 0 1)) := by
  refine ⟨Manifold.continuous_quatFrame.comp (continuous_id.prodMk continuous_const),
    fun x h => ?_, fun x hx => ?_⟩
  · have h1 := (Manifold.quatFrame x).map_eq_zero_iff.1 h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h1
    simp at h2
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)

end FurtherProofs.DInvariant.Manifold3
