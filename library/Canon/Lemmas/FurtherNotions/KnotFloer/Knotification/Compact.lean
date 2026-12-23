/-
A one-handle keeps a three-manifold compact and connected.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.LinkNeck
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.NeckCompact

/-!
# Joined components in compact and connected manifolds

## Main results

* `FurtherNotions.KnotFloer.JoinsComponents.compactSpace_connectedSpace`: a manifold stays compact and
  connected when two components of a link are joined.
-/

open scoped Manifold ContDiff

namespace FurtherNotions.KnotFloer

/-- A one-handle keeps a manifold compact and connected. -/
theorem JoinsComponents.compactSpace_connectedSpace {X Y : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace X]
    [ConnectedSpace X] {l : ℕ} {o : Manifold.Orientation (𝓡 3) X} {L : Knot.Link (𝓡 3) X (l + 1)}
    {o' : Manifold.Orientation (𝓡 3) Y} {L' : Knot.Link (𝓡 3) Y l}
    (h : JoinsComponents o L o' L') : CompactSpace Y ∧ ConnectedSpace Y := by
  obtain ⟨i, G, b, a, hn, -⟩ := h.exists_isLinkNeck
  exact ⟨compactSpace_of_isNeck hn.toIsNeck, connectedSpace_of_isNeck hn.toIsNeck⟩

end FurtherNotions.KnotFloer
