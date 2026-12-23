import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Diagram.TuraevGenus.Bracket
import Canon.Other.Proofs.KnotPolynomial.KauffmanBracket

/-!
# The Kauffman bracket with value one on a circle

The proofs sum over the sets of crossings with the `B`-smoothing, in
`Canon.UnorientedDiagram.reducedKauffmanBracket`; officially the sum runs over the states, in
`LinkPoly.unitCircleBracket`. The two brackets agree for every planar code, the empty one included.

## Main result

* `Published2.Links.Diagram.unitCircleBracket_ofUnoriented`: the brackets are equal.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD

/-- A state is determined by the set of crossings that it smooths in the second way. -/
def stateEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := trueSet
  invFun B c := decide (c ∈ B)
  left_inv s := funext fun c => by simp [trueSet]
  right_inv B := trueSet_decide_mem B

/-- The crossings smoothed in the first way, less those smoothed in the second way. -/
theorem card_false_sub_card_true {n : ℕ} (s : Fin n → Bool) :
    ((Finset.univ.filter fun c => s c = false).card : ℤ) -
      ((Finset.univ.filter fun c => s c = true).card : ℤ) = n - 2 * (trueSet s).card := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun c => s c = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at this
  rw [trueSet]
  omega

/-- For every planar code the bracket of the proofs that is one on a circle is the official one. -/
theorem unitCircleBracket_ofUnoriented {D : Canon.UnorientedDiagram} (h : D.IsPlanar) :
    LinkPoly.unitCircleBracket (ofUnoriented D h) = D.reducedKauffmanBracket :=
  Fintype.sum_equiv (stateEquiv D.numCrossings) _ _ fun s =>
    congrArg₂ (fun (k : ℤ) (m : ℕ) => LaurentPolynomial.T k * Canon.circleValue ^ (m - 1))
      (card_false_sub_card_true s) (numCircles_ofUnoriented D h s)

end Published2.Links.Diagram
