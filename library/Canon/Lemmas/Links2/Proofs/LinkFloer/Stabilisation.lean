/-
Numbered stabilisations at a point and the official stabilisations of diagrams of links.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Stabilisation
import Canon.Lemmas.Links2.Proofs.HeegaardStabilisation.AtPoint
import Canon.Lemmas.Links2.Proofs.LinkFloer.Moves

/-!
# Numbered stabilisations at a point

A numbered stabilisation of the proofs at a point is a connected sum with a torus there, by a map
that carries every numbered basepoint, of either family, to the one with the same number.  For
diagrams of links these are the official stabilisations at the point.

## Main result

* `Published2.Links.LinkFloerDiagram.isStabilisationAt_iff`: the stabilisations agree.
-/

open Set FloerAnalysis FloerAnalysis.Link Published2.LinkFloer

namespace Published2.Links.LinkFloerDiagram

variable {k : ℕ} {P Q : LinkPointed k} (hP : HasSecondFamily P) (hQ : HasSecondFamily Q)

/-- **Stabilisations at a point.** A numbered diagram of a link is a stabilisation of another one at
a given point in the sense of the proofs exactly when it is in the official sense. -/
theorem isStabilisationAt_iff {p : P.D.Surface} :
    P.IsStabilisationAt Q p ↔ (numbered P hP).IsStabilisationAt (numbered Q hQ) p := by
  have h : ∀ f : OpenPartialHomeomorph P.D.Surface Q.D.Surface,
      P.D.IsStabilisationMap Q.D p f ↔ (numbered P hP).toPointedDiagram.IsStabilisationMap
        (numbered Q hQ).toPointedDiagram p f := fun f => by
    unfold PointedDiagram.IsStabilisationMap
    rw [← P.range_w]
  refine exists_congr fun f => ?_
  rw [HeegaardStabilisation.isSumMap_iff, matchesBasepoints_iff hP hQ, ← h]
  refine ⟨fun ⟨hf, hp, hm⟩ => ⟨⟨hf, hp, ?_, hm.image_range_z⟩, hm⟩,
    fun ⟨⟨hf, hp, _⟩, hm⟩ => ⟨hf, hp, hm⟩⟩
  exact (range_comp f P.w).symm.trans (congrArg range (funext fun i => (hm i).1))

end Published2.Links.LinkFloerDiagram
