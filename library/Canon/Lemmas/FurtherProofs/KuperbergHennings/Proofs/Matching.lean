/-
Every closed connected oriented 3-manifold has matching diagrams.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.ArcMonodromy
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BookArcDiagram
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BookSurgery
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BridgeMatching
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunBookDiagram

/-!
# Matching diagrams of every 3-manifold

A closed connected oriented 3-manifold is surgery on the closure of a pure braid framed zero, and it
is the open book of this braid.  The surgery link has a plane diagram over the page in which each
component first passes under the others and then over them, and the open book has a framed Heegaard
diagram with the same crossings and the same numbers.

## Main results

* `FurtherProofs.KuperbergHennings.hasMatchingDiagrams`.
-/

open scoped ContDiff Manifold

namespace FurtherProofs.KuperbergHennings

/-- **Every closed connected oriented 3-manifold has matching diagrams.** -/
theorem hasMatchingDiagrams {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M) :
    HasMatchingDiagrams o o := by
  obtain ⟨n, w, hn, hw, L, hL, hM, hN⟩ := exists_isSurgery_and_forall_isOrientedBook (by simp) o
  obtain ⟨d, hd, hd', h, m, A, a, Ψ, N, ha, hΨ, hN', hb⟩ := exists_isArcCode hw
  obtain ⟨D⟩ := nonempty_trivialBookDiagram n
  obtain ⟨X, hX, hD⟩ := D.exists_hasArcDiagram hn hΨ
  obtain ⟨φ, hφ⟩ := hN X (hb X hX)
  rw [funext hN'] at hD
  exact .of_hasArcDiagram hw hL hM hd hd'.le h A ha (hD.map_diffeomorph φ hφ)

end FurtherProofs.KuperbergHennings
