import Canon.Bordism.Basic
import Canon.Manifold.Orientation.Euclidean

/-!
# Balls and moves in a bordism

A ball is a positively oriented embedding of the model space in the interior of a bordism; a move
is an orientation-preserving diffeomorphism of a bordism which fixes its boundary.

## Main definitions

* `BordismB.IsBall W i`: `i` embeds the model space positively in the bordism.
* `BordismB.IsMove W g`: `g` preserves orientation and fixes the boundary.
-/

open Set Function Filter Topology Metric Module

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.BordismB

open _root_.BordismB

open FurtherProofs.DInvariant

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}

/-- `i` embeds `ℝ^(m + 1)` in the bordism `W`, preserving orientation. -/
def IsBall (W : BordismB M N) (i : EuclideanSpace ℝ (Fin (m + 1)) → W.carrier) : Prop :=
  IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡∂ (m + 1)) ∞ i ∧ Injective i ∧
    (Manifold.Orientation.euclidean (m + 1)).Preserves W.orientation i

/-- A ball is an open embedding. -/
theorem IsBall.isOpenEmbedding {i : EuclideanSpace ℝ (Fin (m + 1)) → W.carrier}
    (hi : W.IsBall i) : IsOpenEmbedding i :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap hi.1.contMDiff.continuous hi.2.1 hi.1.isOpenMap

/-- A ball lies in the interior. -/
theorem IsBall.isInteriorPoint {i : EuclideanSpace ℝ (Fin (m + 1)) → W.carrier}
    (hi : W.IsBall i) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    (𝓡∂ (m + 1)).IsInteriorPoint (i v) :=
  ((hi.1 v).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint

/-- A ball misses the boundary. -/
theorem IsBall.notMem_boundary {i : EuclideanSpace ℝ (Fin (m + 1)) → W.carrier}
    (hi : W.IsBall i) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    i v ∉ (𝓡∂ (m + 1)).boundary W.carrier :=
  fun h => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (i v)).1
    (hi.isInteriorPoint v) h

end FurtherProofs.DInvariant.BordismB
