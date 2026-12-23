import Canon.Lemmas.SharedLemmasB.Proofs.PretzelKnot
import Canon.Published3.Diagram.MontesinosDiagram

/-!
# Montesinos diagrams in the two parts of the library

`Canon.montesinosDiagram` and `Published3.montesinosDiagram` draw the numerator closure of a row of
rational tangles, given by continued fractions, with codes of two kinds.  The two are the same
diagram up to a renumbering of the crossings and half-turns of their slots, for any continued
fractions and any number of them.

## Main result

* `Published3.Links.isIso_montesinosDiagram`.
-/

namespace Published3.Links

/-- **Montesinos diagrams.** The two diagrams of a row of continued fractions are isomorphic. -/
theorem isIso_montesinosDiagram (a : List (List ℤ)) :
    (Canon.montesinosDiagram a).IsIso (montesinosDiagram a).toUnoriented :=
  SharedLemmasB.PretzelKnots.isIso_closedRow a

end Published3.Links
