/-
Diagrams with dots read on the nodes of a four-manifold.
-/
import Canon.Bridge.Proofs.Kirby.PairPresentation
import Canon.HandleCalculus.KirbyDiagram
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LevelCopy
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LinkSum

/-!
# Readings of nodes

A diagram is a reading of a node when its dotted circles, as a link of framings zero in space,
surger space to the level of the node so that the framed circles go to the framed cores of the
tubes.  The directions and the numbers of the components are not remembered.

## Main definitions

* `HandleCalculus.IsReading`: the diagram is read on the node.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold)

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The diagram `D` is read on the node `N` of `(M, o)`: a link `F` of framings and linking numbers
zero with framed loops `G` is glued onto the oriented level so that `G` goes to the framed cores
of the tubes, and `F` with `G` is a model in space of `D` with the dots on `F`. -/
def IsReading (N : Cerf.Node M) (o : Manifold.Orientation (𝓡 4) M) (D : KirbyDiagram) : Prop :=
  ∃ (Y : ClosedOrientedManifold 3) (j : Y.carrier → M)
    (T : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier) (F G : SpatialFramedLink)
    (e : Fin N.count ≃ Fin G.numComponents) (hFG : F.IsApart G)
    (b : Fin D.numComponents → Bool) (q : Fin D.numComponents ≃ Fin (F.join G hFG).numComponents),
    IsLevelCopy N o Y j ∧ (∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T i t) = nodeBand N i t) ∧
      IsPairPresentation Y T F G e ∧ F.linkingMatrix = 0 ∧
      SpatialModel ⟨D.link.toLink.reorient b, D.link.framing⟩ (F.join G hFG) q ∧
      ∀ i, i ∈ D.dotted ↔ (q i).val < F.numComponents

end HandleCalculus

end
