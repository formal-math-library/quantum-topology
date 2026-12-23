/-
Interchanging the circles of a doubly pointed diagram gives the dual diagram of the knot.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Dual
import Canon.Lemmas.Links2.Proofs.LinkFloer.DoublyPointed
import Canon.Published2.LinkFloer.Dual

/-!
# The dual of a doubly pointed diagram

The proofs interchange the two families of circles of a doubly pointed diagram and keep its two
points.  This is the official dual of a Heegaard diagram of a link.

## Main results

* `Published2.Links.DoublyPointedLink.hasSecondFamily_dual_iff`: the interchanged diagram is a
  diagram of a knot exactly when the given one is.
* `Published2.Links.DoublyPointedLink.linkDiagram_dual`: then it is the dual of the given one.
-/

open FloerAnalysis FloerAnalysis.Link
open Published2.Links.LinkFloerDiagram

namespace Published2.Links.DoublyPointedLink

/-- The further point of a doubly pointed diagram is a second family of basepoints exactly when it
is one after the two families of circles are interchanged. -/
theorem hasSecondFamily_dual_iff {P : DoublyPointed} :
    HasSecondFamily (ofDoublyPointed P.dual) ↔ HasSecondFamily (ofDoublyPointed P) :=
  ⟨fun h => ⟨h.injective, h.upper, h.lower⟩, fun h => ⟨h.injective, h.upper, h.lower⟩⟩

/-- **The dual of a doubly pointed diagram.**  When a doubly pointed diagram is a diagram of a knot,
the diagram that the proofs get by interchanging the two families of circles is its dual. -/
theorem linkDiagram_dual (P : DoublyPointed) (h : HasSecondFamily (ofDoublyPointed P)) :
    linkDiagram P.dual (hasSecondFamily_dual_iff.2 h) = (linkDiagram P h).dual :=
  rfl

/-- Whatever the further point is, the pointed diagram of the interchanged diagram is the dual of
the pointed diagram of the given one. -/
theorem dual_diagram (P : DoublyPointed) : P.dual.D = dualDiagram P.D :=
  rfl

end Published2.Links.DoublyPointedLink
