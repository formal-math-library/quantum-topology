/-
The nodes of a closed four-manifold form one class under the moves.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Assemble
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Switch

/-!
# Nodes of a closed four-manifold

Every Morse function on a closed four-manifold has a node, and all nodes of all Morse functions
are joined by ambient moves, tube isotopies, reparametrisations, slides and births, in either
direction.  So whatever these moves keep depends on the manifold alone.

## Main results

* `HandleCalculus.Cerf.areNodesJoined`: any two nodes of any two Morse functions are joined;
* `HandleCalculus.Cerf.eqvGen_isMove_of_isNodeOf`: the same for given nodes.
-/

noncomputable section

open Canon
open scoped Manifold ContDiff

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {f g : M → ℝ} {N N' : Node M}

/-- **Cerf's theorem for nodes**: any node of a Morse function is joined by moves to any node of
any other. -/
theorem areNodesJoined (hf : IsMorseFunction (𝓡 4) f) (hg : IsMorseFunction (𝓡 4) g) :
    AreNodesJoined f g :=
  areNodesJoined_of_refl (fun _ h => Rechart.areNodesJoined_self h) (hasBirthMoves M) hf hg

/-- Any two nodes of Morse functions on a closed four-manifold are joined by moves. -/
theorem eqvGen_isMove_of_isNodeOf (hf : IsMorseFunction (𝓡 4) f) (hN : IsNodeOf f N)
    (hg : IsMorseFunction (𝓡 4) g) (hN' : IsNodeOf g N') : Relation.EqvGen Node.IsMove N N' :=
  areNodesJoined hf hg N N' hN hN'

end HandleCalculus.Cerf

end
