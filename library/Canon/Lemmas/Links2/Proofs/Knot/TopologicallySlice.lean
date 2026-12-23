import Canon.Bridge.Proofs.Knot.SphereCarrier
import Canon.Lemmas.Links3.Proofs.Knot.TopologicallySlice
import Canon.TopManifold.SliceKnot

/-!
# Topologically slice knots in space and in the three-sphere

The proofs on slice knots are about knots of `ℝ³`, the official ones lie in the `3`-sphere.  A knot
of `ℝ³` is topologically slice in the sense of the proofs exactly when its image in the `3`-sphere
officially is.  The two notions of a slice disc are compared in
`Published3.Links.isTopologicallySliceIn_iff`.

## Main results

* `Published2.Links.TopologicallySlice.isTopologicallySlice_iff`: knots of the proofs.
* `Published2.Links.TopologicallySlice.isTopologicallySlice_toPeriodOneKnot_iff`: official knots.
-/

open TopManifold
open scoped Manifold

namespace Published2.Links.TopologicallySlice

/-- A knot of `ℝ³` is topologically slice in the sense of the proofs exactly when its image in the
`3`-sphere officially is. -/
theorem isTopologicallySlice_iff {K : Canon.Knot} :
    K.IsTopologicallySlice ↔ IsTopologicallySliceKnot K.1.sphereImage := by
  refine (Published3.Links.isTopologicallySliceIn_iff _).trans
    (iff_of_eq (congrArg IsTopologicallySlice ?_))
  ext p
  exact ⟨fun ⟨q, hq, h⟩ => ⟨q, hq, h⟩, fun ⟨q, hq, h⟩ => ⟨q, hq, h⟩⟩

/-- An official knot of `ℝ³`, run once in the time one, is topologically slice in the sense of the
proofs exactly when the corresponding official knot of the `3`-sphere is topologically slice. -/
theorem isTopologicallySlice_toPeriodOneKnot_iff
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    K.toPeriodOneKnot.IsTopologicallySlice ↔ IsTopologicallySliceKnot K.toSphere.carrier := by
  rw [isTopologicallySlice_iff, ← Knot.Link.sphereImage_toPeriodOne]
  rfl

end Published2.Links.TopologicallySlice
