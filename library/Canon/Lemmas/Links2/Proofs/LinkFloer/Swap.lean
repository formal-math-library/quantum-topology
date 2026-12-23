/-
Exchanging the two families of a numbered diagram gives the dual diagram of the link.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.FamilyMoves
import Canon.Lemmas.Links2.Proofs.LinkFloer.Diagram
import Canon.Published2.LinkFloer.Dual

/-!
# The dual of a numbered diagram

The proofs exchange the two families of circles of a numbered diagram and keep its points and their
numbers.  For the diagram of a link this is the official dual.

## Main results

* `Published2.Links.LinkFloerDiagram.hasSecondFamily_swap_iff`: the exchanged diagram is the diagram
  of a link exactly when the given one is.
* `Published2.Links.LinkFloerDiagram.toLinkDiagram_swap`: then it is the dual of the given one.
-/

open FloerAnalysis.Link

namespace Published2.Links.LinkFloerDiagram

variable {k : ℕ}

/-- The further points of a numbered diagram are a second family of basepoints exactly when they are
one after the two families of circles are exchanged. -/
theorem hasSecondFamily_swap_iff {P : LinkPointed k} :
    HasSecondFamily P.swap ↔ HasSecondFamily P :=
  ⟨fun h => ⟨h.injective, h.upper, h.lower⟩, fun h => ⟨h.injective, h.upper, h.lower⟩⟩

/-- **The dual of a numbered diagram.**  When a numbered diagram is the diagram of a link, the
diagram that the proofs get by exchanging the two families of circles is its dual. -/
theorem toLinkDiagram_swap (P : LinkPointed k) (h : HasSecondFamily P) :
    toLinkDiagram P.swap (hasSecondFamily_swap_iff.2 h) = (toLinkDiagram P h).dual :=
  rfl

/-- The exchange keeps the numbers of the basepoints. -/
theorem numbering_swap (P : LinkPointed k) : numbering P.swap = numbering P :=
  rfl

/-- Conversely, the official dual with any numbering of its basepoints is the exchanged diagram of
the proofs. -/
theorem ofLinkDiagram_dual (D : Published2.LinkFloer.LinkDiagram) (σ : Fin k ≃ Fin D.k) :
    ofLinkDiagram D.dual σ = (ofLinkDiagram D σ).swap :=
  rfl

end Published2.Links.LinkFloerDiagram
