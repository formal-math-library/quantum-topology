/-
The nodes of one tame Morse function are joined.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Slide
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Stability
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.Segment

/-!
# Nodes of one function and of nearby members of a family

On a four-manifold with standard ends recharting reduces any two nodes of one tame Morse
function to those of ordered pairs of standard fields, which slides join.  With stability, the
nodes of nearby Morse members of a tame family are joined.

## Main results

* `HandleCalculus.Ends.IsMorse.areKeptJoined_self`, `areNodesJoined_self`: one function;
* `HandleCalculus.Ends.IsTameFamily.eventually_areNodesJoined`: nearby members.
-/

noncomputable section

open Set Filter Function Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] {E : Ends 4 M} {f : M → ℝ}

/-- Any two nodes of one tame Morse function are joined by moves which are no births. -/
theorem IsMorse.areKeptJoined_self (hf : E.IsMorse f) :
    AreChainJoined E.IsNodeOf Node.IsKeptMove f f :=
  Rechart.areKeptJoined_of_orderedPairs
    (fun _ _ _ _ _ _ _ _ _ H ht hXs hYs hN hN' hcut hcut' =>
      eqvGen_isKeptMove_of_orderedPair H ht hXs hYs hN hN' hcut hcut') hf

/-- **The nodes of one tame Morse function are joined.** -/
theorem IsMorse.areNodesJoined_self (hf : E.IsMorse f) : E.AreNodesJoined f f :=
  fun N N' hN hN' => eqvGen_isMove_of_isKeptMove (hf.areKeptJoined_self N N' hN hN')

/-- The nodes of nearby Morse members of a tame family are joined. -/
theorem IsTameFamily.eventually_areNodesJoined {F : ℝ → M → ℝ} (hF : E.IsTameFamily F) {t₀ : ℝ}
    (hf : E.IsMorse (F t₀)) : ∀ᶠ t in 𝓝 t₀, E.AreNodesJoined (F t₀) (F t) :=
  hF.eventually_areNodesJoined_of_refl hf fun _ hg => hg.areNodesJoined_self

end Ends

end HandleCalculus

end
