/-
The free algebra of the chords that end on the last strand.
-/
import Canon.Lemmas.ChordDiagram.HorizontalCombed
import Canon.Lemmas.Links3.Proofs.Braid.MagnusExpansion
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Combed

/-!
# Chords that end on the last strand

`Canon.pushWord R n` maps the free algebra on `n` letters to the algebra of horizontal chord
diagrams on `n + 1` strands, a letter to the chord from that strand to the last one.  The official
`ChordDiagram.HorizontalAlgebra.strandFree` is defined for every strand, with the strands on its
left as letters.  The first is the second for the last strand.  The second does not change when a
straight strand is added on the right, so the case of the last strand determines it.

## Main results

* `Published3.Links.pushWord_eq_strandFree_last`: the maps agree for the last strand.
* `Published3.Links.addLast_strandFree`: the official map does not change when a straight last
  strand is added.
-/

open ChordDiagram

noncomputable section

namespace Published3.Links

variable (R : Type*) [CommRing R]

/-- The map of the proofs from the free algebra on `n` letters to the chord diagrams on `n + 1`
strands is the official map of the last strand. -/
theorem pushWord_eq_strandFree_last (n : ℕ) (x : FreeAlgebra R (Fin n)) :
    Canon.pushWord R n x =
      horizontalEquiv R (n + 1) (HorizontalAlgebra.strandFree R (Fin.last n) x) :=
  (horizontalEquiv_strandFree_last x).symm

/-- The official map of a strand that is not the last one is, after a straight last strand is
added, the official map of the same strand. -/
theorem addLast_strandFree {n : ℕ} (j : Fin n) (x : FreeAlgebra R (Fin j)) :
    Canon.addLast R n (horizontalEquiv R n (HorizontalAlgebra.strandFree R j x)) =
      horizontalEquiv R (n + 1) (HorizontalAlgebra.strandFree R j.castSucc x) := by
  rw [← HorizontalAlgebra.inclSucc_strandFree]
  exact (horizontalEquiv_inclSucc _).symm

end Published3.Links
