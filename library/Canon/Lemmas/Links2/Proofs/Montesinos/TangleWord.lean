import Canon.Lemmas.Links2.Proofs.Diagram.TangleSum
import Canon.Lemmas.Links2.Proofs.Montesinos.OpenWordCode
import Canon.Published2.ConwayTangle.QuarterTurn

/-!
# Sums and quarter turns of tangle words

The proofs draw Conway's sum of two tangles, and a tangle turned by 90 degrees, as words of slices:
`Canon.UnorientedWord.addWord` and `Canon.UnorientedWord.turnWord`. The official operations are
`Diagram.tangleSum` and `Published2.ConwayTangle.quarterTurn`, on codes of tangle diagrams. Every
word from no ends to four ends draws such a code (`exists_drawsTangle`), and the operations agree on
the codes.

## Main results

* `Published2.Links.TangleWord.drawsTangle_addWord_iff`: the sum of two words draws the official
  sum.
* `Published2.Links.TangleWord.drawsTangle_turnWord_iff`: the turned word draws the official quarter
  turn.
-/

open Canon Canon.UnorientedWord UnorientedVirtualTangleDiagram

namespace Published2.Links.TangleWord

open Diagram TangleB.PD

/-- The corner of the square that follows a corner counterclockwise. -/
def nextCorner : Equiv.Perm (Fin 2 ⊕ Fin 2) where
  toFun := Sum.elim ![endSE, endNE] ![endSW, endNW]
  invFun := Sum.elim ![endNW, endSW] ![endNE, endSE]
  left_inv := by decide
  right_inv := by decide

/-- The official quarter turn moves the ends of the code of a diagram on by one place. -/
theorem toUnoriented_quarterTurn (T : TangleB.PD 2 2) :
    (ConwayTangle.quarterTurn T).toUnoriented = T.toUnoriented.quarterTurn := by
  let D := ConwayTangle.quarterTurn T
  let f : Equiv.Perm T.Dart := Equiv.sumCongr (Equiv.refl _) nextCorner
  have hf : ∀ y, D.placeMap (Equiv.sumCongr (Equiv.refl _) (Equiv.addRight 1) y) =
      f (T.placeMap y) := by
    rintro (y | i)
    · rfl
    · exact congrArg Sum.inr ((by decide : ∀ i : Fin 4,
        (boundaryEquiv 2 2).symm (i + 1) = nextCorner ((boundaryEquiv 2 2).symm i)) i)
  have h : D.toUnoriented.edge = T.toUnoriented.quarterTurn.edge := by
    refine Equiv.ext fun x => D.placeMap.injective ((D.placeMap_edge_toUnoriented x).trans
      (Eq.trans ?_ ((congrArg f (T.placeMap_edge_toUnoriented _).symm).trans (hf _).symm)))
    exact congrArg f (congrArg T.edge ((Equiv.symm_apply_eq f).2
      ((congrArg D.placeMap (Equiv.apply_symm_apply _ _).symm).trans (hf _))))
  show mk _ _ _ _ _ = mk _ _ _ _ _
  congr 1

variable {S T U : TangleB.PD 2 2} {A B : List UnorientedSlice}

/-- **Sums of tangle words are sums of tangles**: when two words draw the codes of two official
tangle diagrams, the sum of the words draws the codes that are isomorphic to that of the official
sum, and no others. -/
theorem drawsTangle_addWord_iff (hA : DrawsTangle S.toUnoriented A)
    (hB : DrawsTangle T.toUnoriented B) : DrawsTangle U.toUnoriented (addWord A B) ↔
      (tangleSum S T).toUnoriented.IsIso U.toUnoriented :=
  drawsTangle_iff_isIso ((drawsTangle_iff_isIso (hA.addWord hB)).2
    (TangleSum.isIso_sum_tangleSum (isIso_refl _) (isIso_refl _)))

/-- **Turned tangle words are turned tangles**: when a word draws the code of an official tangle
diagram, the turned word draws the codes that are isomorphic to that of its official quarter turn,
and no others. -/
theorem drawsTangle_turnWord_iff (hA : DrawsTangle S.toUnoriented A) :
    DrawsTangle U.toUnoriented (turnWord A) ↔
      (ConwayTangle.quarterTurn S).toUnoriented.IsIso U.toUnoriented := by
  rw [toUnoriented_quarterTurn]
  exact drawsTangle_iff_isIso hA.turnWord

end Published2.Links.TangleWord
