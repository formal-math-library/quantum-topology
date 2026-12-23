import Canon.Lemmas.Links2.EmbeddingSpace.LocalSign
import Canon.Lemmas.Links2.Proofs.Manifold.LocalDegreeOne
import Canon.Lemmas.Topology.ConeExtension
import Canon.Other.Proofs.Manifold.SurfaceOrientation

/-!
# Local signs of maps of the plane

The official local sign of a map into an oriented manifold is read in a chart. For the standard
orientation of `ℝⁿ` it is one exactly where the map has local degree one. So it is one for a map of
the complex plane, in real coordinates, where the map preserves the orientation of the plane in the
sense of the proofs, provided that it is continuous near the point.

## Main results

* `Published2.Links.EmbeddingSpace.hasLocalSign_euclidean_iff`
* `Published2.Links.EmbeddingSpace.isPlaneOrientationPreservingAt_iff`
-/

open Complex Filter Topology
open Manifold (Orientation)

namespace Published2.Links.EmbeddingSpace

/-- A map of `ℝⁿ` to itself has local sign one for the standard orientation exactly where it has
local degree one. -/
theorem hasLocalSign_euclidean_iff {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)} :
    (Orientation.euclidean n).HasLocalSign g y 1 ↔ IsOrientationPreservingAt g y := by
  constructor
  · rintro ⟨A, hA, h⟩
    have hA := (_root_.Orientation.map_eq_iff_det_pos _ A (Fintype.card_fin _)).1
      (hA.resolve_right fun h => absurd h.1 (by norm_num)).2
    have h' := ((A.toContinuousLinearEquiv : _ →L[ℝ] _).isOrientationPreservingAt_of_det_pos hA
      (A.symm (g y))).comp (g := fun z => A.symm (g z)) h
    exact h'.congr (.of_forall fun z => A.apply_symm_apply (g z))
  · exact (Published2.EmbeddingSpace.hasLocalSign_id _).comp_isOrientationPreservingAt

/-- A map of the complex plane that is continuous near a point preserves the orientation of the
plane there, in the sense of the proofs, exactly when it has local sign one in real coordinates. -/
theorem isPlaneOrientationPreservingAt_iff {f : ℂ → ℂ} {z : ℂ}
    (hf : ∀ᶠ w in 𝓝 z, ContinuousAt f w) :
    Canon.IsPlaneOrientationPreservingAt f z ↔ (Orientation.euclidean 2).HasLocalSign
      (orthonormalBasisOneI.repr ∘ f ∘ orthonormalBasisOneI.repr.symm)
      (orthonormalBasisOneI.repr z) 1 := by
  rw [hasLocalSign_euclidean_iff]
  refine LocalDegree.isOrientationPreservingAt_iff_of_continuousAt ?_
  have h := orthonormalBasisOneI.repr.symm.continuous.tendsto (orthonormalBasisOneI.repr z)
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact (h.eventually hf).mono fun x hx =>
    orthonormalBasisOneI.repr.continuous.continuousAt.comp
      (hx.comp orthonormalBasisOneI.repr.symm.continuous.continuousAt)

end Published2.Links.EmbeddingSpace
