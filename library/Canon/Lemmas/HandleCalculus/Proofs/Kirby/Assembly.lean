/-
The Kirby calculus of closed 4-manifolds, assembled.
-/
import Canon.HandleCalculus.KirbyMove
import Canon.Lemmas.HandleCalculus.KirbyDiagram.Closedness
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Chains.Cases
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.ReadingBasic
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Main
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Basic
import Canon.Lemmas.Kirby.DottedBasic
import Canon.Manifold.OrientedDiffeomorphic

/-!
# Moves of diagrams and diffeomorphisms of closed manifolds

Diagrams of diffeomorphic manifolds are related by moves, as the readings of nodes of one
manifold are.  The converse is `HandleCalculus.diffeomorphic_of_moveEquivalent`, in the module on
one manifold for related diagrams.

## Main results

* `HandleCalculus.moveEquivalent_of_diffeomorphic`: one manifold, related diagrams.
-/

open Canon (IsMorseFunction)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- **One manifold, related diagrams**: diagrams of diffeomorphic manifolds are related by
moves. -/
theorem moveEquivalent_of_diffeomorphic {D D' : KirbyDiagram}
    {X X' : Manifold.OrientedManifold.{0} (𝓡 4)}
    (h : D.Presents X.carrier X.orientation) (h' : D'.Presents X'.carrier X'.orientation)
    (hd : X.orientation.Diffeomorphic X'.orientation) :
    KirbyDiagram.MoveEquivalent D D' := by
  have := h'.compactSpace
  have := h'.connectedSpace
  obtain ⟨f, N, hf, hN, hD⟩ := exists_reading_of_presents (h.of_oriented_diffeomorphic hd)
  obtain ⟨g, N₂, hg, hN₂, hD'⟩ := exists_reading_of_presents h'
  exact moveEquivalent_of_nodes (fun a b c => b.moveEquivalent a c) hf hN hg hN₂ hD hD'

end HandleCalculus

end
