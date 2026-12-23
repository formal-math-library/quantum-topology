import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery

/-!
# From a zero-framed tube of a torus knot to its invariant tube

A surgery on the torus knot `T(p, q)` with coefficient `P / Q` in a zero-framed tube that preserves
orientation is the surgery with coefficient `(P - p q Q) / Q` in the invariant tube, and is
homeomorphic to a smooth manifold that carries gluing data along the invariant tube.

## Main results

* `Manifold3.TorusKnotSurgery.isDehnSurgery_of_isOrientedDehnSurgery`: an oriented surgery on the
  3-sphere is a Dehn surgery.
-/

open scoped Manifold ContDiff

open Set Metric

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3.TorusKnotSurgery

open _root_.Manifold3

open Knot

/-- An oriented surgery on the 3-sphere is a Dehn surgery of topological spaces. -/
theorem isDehnSurgery_of_isOrientedDehnSurgery {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
    {a b : Fin n → ℤ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M}
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T a b oM) :
    IsDehnSurgery T a b M := by
  obtain ⟨hM, -, e, g, r, s, he, -, -, hgs, hgo, hcov, hdet, hglue⟩ := h
  exact SurgeryData.isDehnSurgery he.isEmbedding hgs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hgo i x)) hcov hdet hglue

end FurtherProofs.DInvariant.Manifold3.TorusKnotSurgery
