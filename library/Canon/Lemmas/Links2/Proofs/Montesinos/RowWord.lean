import Canon.Bridge.Proofs.KnotPolynomial.RationalTangle
import Canon.Lemmas.Links2.Proofs.Montesinos.TangleWord
import Canon.Published2.ConwayTangle.Row

/-!
# Bands of crossings and rows of tangle words

The proofs draw a horizontal band of crossings, and several tangles in a row, as words of slices:
`Canon.UnorientedWord.bandWord` and `Canon.UnorientedWord.rowWord`.  Officially a band of `n`
crossings is the rational tangle of the continued fraction `[n]`, and tangle diagrams are placed in
a row by `Published2.ConwayTangle.row`.

## Main results

* `Published2.Links.TangleWord.drawsTangle_bandWord_iff`: the word of a band draws the official
  rational tangle of an integer.
* `Published2.Links.TangleWord.drawsTangle_rowWord_iff`: the word of a row draws the official row.
-/

open Canon Canon.UnorientedWord UnorientedVirtualTangleDiagram

namespace Published2.Links.TangleWord

open Diagram

/-- The word without crossings draws the official tangle `0`. -/
theorem drawsTangle_zeroTangle : DrawsTangle Diagram.zeroTangle.toUnoriented (platOf []) :=
  (drawsTangle_iff_isIso drawsTangle_zero).2 (isIso_rationalTangleAux_toUnoriented false [])

/-- A crossing on the right of a word is an official horizontal twist. -/
theorem drawsTangle_hTwist {T : TangleB.PD 2 2} {A : List UnorientedSlice}
    (h : DrawsTangle T.toUnoriented A) (pos : Bool) :
    DrawsTangle (hTwist pos T).toUnoriented (addWord A (platOf [(1, !pos)])) := by
  refine (drawsTangle_iff_isIso (h.addWord (drawsTangle_singleCrossing pos))).2 ?_
  simpa only [renumberEnds_equiv_refl] using isIso_sum_singleCrossing_hTwist T pos

/-- **Bands of crossings are integral tangles**: for every integer `n` the word of a band of `n`
crossings draws the official rational tangle of the continued fraction `[n]`, and no other code up
to isomorphism. -/
theorem drawsTangle_bandWord_iff {U : TangleB.PD 2 2} (n : ℤ) :
    DrawsTangle U.toUnoriented (bandWord n) ↔
      (Diagram.rationalTangle [n]).toUnoriented.IsIso U.toUnoriented := by
  refine drawsTangle_iff_isIso ?_
  change DrawsTangle ((hTwist (decide (0 < n)))^[n.natAbs] Diagram.zeroTangle).toUnoriented
    ((fun A => addWord A (platOf [(1, decide (n < 0))]))^[n.natAbs] (platOf []))
  rcases eq_or_ne n 0 with rfl | hn
  · exact drawsTangle_zeroTangle
  rw [show decide (n < 0) = !decide (0 < n) by
    rw [← decide_not]
    exact decide_eq_decide.2 (by omega)]
  generalize n.natAbs = k
  induction k with
  | zero => exact drawsTangle_zeroTangle
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact drawsTangle_hTwist ih _

/-- **Rows of tangle words are rows of tangles**: when words draw the codes of official tangle
diagrams, their row draws the code of the official row, and no other code up to isomorphism. -/
theorem drawsTangle_rowWord_iff {U : TangleB.PD 2 2} {T : List (TangleB.PD 2 2)}
    {A : List (List UnorientedSlice)}
    (h : List.Forall₂ (fun T A => DrawsTangle T.toUnoriented A) T A) :
    DrawsTangle U.toUnoriented (rowWord A) ↔
      (ConwayTangle.row T).toUnoriented.IsIso U.toUnoriented := by
  refine drawsTangle_iff_isIso ?_
  induction h with
  | nil => exact drawsTangle_zeroTangle
  | cons hT _ ih => exact (drawsTangle_addWord_iff hT ih).2 (isIso_refl _)

end Published2.Links.TangleWord
