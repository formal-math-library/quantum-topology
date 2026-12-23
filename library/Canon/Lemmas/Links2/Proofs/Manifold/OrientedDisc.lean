import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc
import Canon.Published3.Manifold.EmbeddedBall

/-!
# Oriented discs in an oriented manifold

The connected sums of the proofs are formed along embedded copies of `ℝⁿ` whose differential sends
the standard frame to positive frames. These are the official embedded balls,
`Published3.IsEmbeddedBall`.
-/

open Function Manifold Topology

open scoped Manifold ContDiff

namespace Published2.Links.Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Oriented discs are embedded balls**, for all oriented smooth manifolds of dimension `n`, with
or without boundary, and all maps from `ℝⁿ` to them. -/
theorem isOrientedDisc_iff (o : Canon.ManifoldOrientation I M) (φ : EuclideanSpace ℝ (Fin n) → M) :
    Canon.IsOrientedDisc o φ ↔
      Published3.IsEmbeddedBall (_root_.Manifold.Orientation.ofOther o) φ := by
  have ho : (_root_.Manifold.Orientation.euclidean n).Preserves
      (_root_.Manifold.Orientation.ofOther o) φ ↔
        Canon.IsOrientationPreserving (Canon.standardOrientation n) o φ := by
    rw [← _root_.Manifold.Orientation.preserves_toOther_iff,
      _root_.Manifold.Orientation.toOther_euclidean, _root_.Manifold.Orientation.toOther_ofOther]
  refine ⟨fun h => ⟨h.isOpenEmbedding.injective, h.isLocalDiffeomorph,
    ho.2 h.preservesOrientationAt⟩, fun ⟨hi, hl, h⟩ => ?_⟩
  exact .of_isOrientationPreserving (.of_continuous_injective_isOpenMap hl.contMDiff.continuous hi
    hl.isOpenMap) hl (ho.1 h)

end Published2.Links.Manifold
