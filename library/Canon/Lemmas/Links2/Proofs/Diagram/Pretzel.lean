/-
Pretzel and Montesinos diagrams in the two parts of the library.
-/
import Canon.Diagram.Montesinos
import Canon.Lemmas.Diagram.TangleSumTwist
import Canon.Lemmas.Links2.Proofs.Diagram.TangleSum
import Canon.Other.Proofs.Knot.Families.Montesinos

/-!
# Pretzel diagrams

The proofs draw the pretzel link of a list of integers by the unoriented code
`Canon.pretzelDiagram`, the official diagram is `Diagram.pretzel`.  Both are closed rows of rational
tangles; the rows differ by the bracketing of the sum.

## Main results

* `isIso_closedRow_toUnoriented`: closed rows of rational tangles are the same diagrams in both
  parts of the library, for all lists of continued fractions.
* `isIso_pretzel_toUnoriented`: so are the pretzel diagrams, for all lists of integers.
-/

namespace Published2.Links.Pretzel

open Diagram

/-- A row of tangle diagrams may be summed from the left or from the right. -/
theorem foldl_tangleSum (S : TangleB.PD 2 2) (l : List (TangleB.PD 2 2)) :
    l.foldl tangleSum S = tangleSum S (l.foldr tangleSum zeroTangle) := by
  induction l generalizing S with
  | nil => exact (tangleSum_rightUnit S).symm
  | cons T l ih => rw [List.foldl_cons, ih, List.foldr_cons, tangleSum_assoc]

/-- A row of rational tangles, put on the right of a tangle diagram, is the same in the two
parts of the library. -/
theorem isIso_foldl_sum (l : List (List ℤ)) {S : TangleB.PD 2 2}
    {U : Canon.UnorientedVirtualTangleDiagram 4} (hU : U.IsIso S.toUnoriented) :
    ((l.map Canon.UnorientedVirtualTangleDiagram.rationalTangle).foldl
      Canon.UnorientedVirtualTangleDiagram.sum U).IsIso
        ((l.map rationalTangle).foldl tangleSum S).toUnoriented := by
  induction l generalizing S U with
  | nil => exact hU
  | cons a l ih => exact ih (TangleSum.isIso_sum_tangleSum hU (isIso_rationalTangle_toUnoriented a))

/-- **Closed rows of rational tangles agree**: read as an unoriented code, the official closed row
of a list of continued fractions is the diagram of the proofs with the same list. -/
theorem isIso_closedRow_toUnoriented (l : List (List ℤ)) :
    (closedRow l).toUnoriented.IsIso (Canon.montesinosDiagram l) := by
  have h := isIso_numeratorClosure_toUnoriented
    (isIso_foldl_sum l (isIso_rationalTangleAux_toUnoriented false []))
  rw [foldl_tangleSum, show rationalAux false [] = zeroTangle from rfl,
    tangleSum_zeroTangle_left] at h
  exact h.symm

/-- **The pretzel diagrams agree**: read as an unoriented code, the official pretzel diagram of a
list of integers is the pretzel diagram of the proofs with the same list. -/
theorem isIso_pretzel_toUnoriented (q : List ℤ) :
    (pretzel q).toUnoriented.IsIso (Canon.pretzelDiagram q) :=
  isIso_closedRow_toUnoriented _

end Published2.Links.Pretzel
