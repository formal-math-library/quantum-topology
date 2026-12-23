/-
The oriented cylinder is glued from two copies of itself.
-/
import Canon.Lemmas.InstantonFloer.CylinderHalves
import Canon.Lemmas.InstantonFloer.OrientedCylinder

/-!
# Gluing two oriented cylinders

The cylinder `[0, 1] × Y` over a closed oriented manifold is glued from two copies of itself: the
first copy goes onto the lower half `[0, 1/2] × Y` by `(t, y) ↦ (t / 2, y)`, the second onto the
upper half `[1/2, 1] × Y` by `(t, y) ↦ ((1 + t) / 2, y)`.

* `InstantonFloer.orientedCylinder_isGluing`: the oriented cylinder is glued from two copies of
  itself along the two halves.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Manifold.ProdOverHalfSpace

noncomputable section

namespace InstantonFloer

open OrientedCylinder

/-- The oriented cylinder over a closed manifold is glued from two copies of itself: the first
onto the lower half by `(t, y) ↦ (t / 2, y)`, the second onto the upper half by
`(t, y) ↦ ((1 + t) / 2, y)`. -/
theorem orientedCylinder_isGluing {m : ℕ} (M : BordismB.ClosedOrientedManifold m)
    (o : HQFT.ManifoldOrientation (𝓡 m) M.carrier) :
    (orientedCylinder M o).IsGluing (orientedCylinder M o) (orientedCylinder M o)
      (lowerHalf : Space m M.carrier → Space m M.carrier)
      (upperHalf : Space m M.carrier → Space m M.carrier) :=
  ⟨isClosedEmbedding_lowerHalf, contMDiff_lowerHalf, injective_mfderiv_lowerHalf,
    isPreserving_lowerHalf o, isClosedEmbedding_upperHalf, contMDiff_upperHalf,
    injective_mfderiv_upperHalf, isPreserving_upperHalf o, range_lowerHalf_union_range_upperHalf,
    range_lowerHalf_inter_range_upperHalf_ends M, lowerHalf_ends_inr M, lowerHalf_ends_inl M,
    upperHalf_ends_inr M⟩

end InstantonFloer
