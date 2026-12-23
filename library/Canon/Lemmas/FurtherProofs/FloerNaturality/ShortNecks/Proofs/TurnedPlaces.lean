/-
Discs for triples of families of circles in another cyclic order.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MultiNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TurnedFaces

/-!
# Discs for triples in another order

A disc off the circles of a triple is one for the triple that begins with the second family.

## Main definitions

* `FurtherProofs.FloerNaturality.MultiPlace.turn`, `MultiPlace.unturn`: the disc for the triple
  in the other order.
-/

open HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The disc for the triple that begins with the second family. -/
def MultiPlace.turn {D : MultiDiagram 3} (N : MultiPlace D) : MultiPlace (turnedTriple D) :=
  ⟨N.coord, N.target, circleUnion_turnedTriple (D := D) ▸ N.disjoint⟩

/-- A disc for the triple that begins with the second family is one for the triple. -/
def MultiPlace.unturn {D : MultiDiagram 3} (N : MultiPlace (turnedTriple D)) : MultiPlace D :=
  ⟨N.coord, N.target, circleUnion_turnedTriple (D := D) ▸ N.disjoint⟩

end FurtherProofs.FloerNaturality

end
