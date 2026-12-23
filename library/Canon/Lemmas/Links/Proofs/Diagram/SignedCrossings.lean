import Canon.Lemmas.Khovanov.WeightedCodeCube
import Canon.Lemmas.Reidemeister.GaussOfPDPlanar
import Canon.Published.LinkDiagram.SignedCrossings

/-!
# The numbers of positive and of negative crossings

A planar signed Gauss code is the code of an oriented link diagram, and every oriented link diagram
has one.  The numbers of positive and of negative crossings of a weighted code,
`Reidemeister.WeightedCode.posCount` and `Reidemeister.WeightedCode.negCount`, do not depend on its
weights.  They are the numbers `Published.LinkDiagram.numPositive` and
`Published.LinkDiagram.numNegative` of the diagram.

## Main results

* `Published.Links.SignedCrossings.posCount_eq`, `Published.Links.SignedCrossings.negCount_eq`: the
  numbers of a weighted code are those of its diagram.
* `Published.Links.SignedCrossings.posCount_codeOf`,
  `Published.Links.SignedCrossings.negCount_codeOf`: the numbers of an oriented diagram are those of
  its code, with any weights.
-/

namespace Published.Links.SignedCrossings

open Reidemeister LinkDiagram

/-- The number `Reidemeister.WeightedCode.posCount` of positive crossings of a weighted code is the
number `Published.LinkDiagram.numPositive` of positive crossings of its oriented diagram. -/
theorem posCount_eq (W : WeightedCode ℤ) :
    W.posCount = numPositive W.code.toPD W.code.orientation := by
  refine congrArg (fun s : Finset (Fin W.n) => (s.card : ℤ)) (Finset.filter_congr fun c _ => ?_)
  rw [W.code.sign_orientation]
  cases W.code.sgn c <;> decide

/-- The number `Reidemeister.WeightedCode.negCount` of negative crossings of a weighted code is the
number `Published.LinkDiagram.numNegative` of negative crossings of its oriented diagram. -/
theorem negCount_eq (W : WeightedCode ℤ) :
    W.negCount = numNegative W.code.toPD W.code.orientation := by
  refine congrArg (fun s : Finset (Fin W.n) => (s.card : ℤ)) (Finset.filter_congr fun c _ => ?_)
  rw [W.code.sign_orientation]
  cases W.code.sgn c <;> decide

variable (P : Diagram.PD) (o : P.Orientation)

/-- The weighted code of an oriented diagram with given weights on its arcs and on its components
without crossings. -/
def codeOf (ω : P.Crossing × Bool → ℤ) (L : Multiset ℤ) (hL : L.card = P.loops) :
    WeightedCode ℤ where
  n := P.numCrossings
  code := gaussOfPD P o
  planar := planar_gaussOfPD P o
  weight := ω
  loopWeight := L
  card_loopWeight := hL

variable (ω : P.Crossing × Bool → ℤ) (L : Multiset ℤ) (hL : L.card = P.loops)

/-- The number `Published.LinkDiagram.numPositive` of positive crossings of an oriented diagram is
the number `Reidemeister.WeightedCode.posCount` of its code with any weights. -/
theorem posCount_codeOf : (codeOf P o ω L hL).posCount = numPositive P o := by
  have key (c : P.Crossing) : P.sign o c = 1 ↔ (gaussOfPD P o).sgn c = true := by
    rw [Diagram.PD.sign, ← gaussOfPD_sgn]
    cases (gaussOfPD P o).sgn c <;> simp
  simp only [numPositive, key]
  rfl

/-- The number `Published.LinkDiagram.numNegative` of negative crossings of an oriented diagram is
the number `Reidemeister.WeightedCode.negCount` of its code with any weights. -/
theorem negCount_codeOf : (codeOf P o ω L hL).negCount = numNegative P o := by
  have key (c : P.Crossing) : P.sign o c = -1 ↔ (gaussOfPD P o).sgn c = false := by
    rw [Diagram.PD.sign, ← gaussOfPD_sgn]
    cases (gaussOfPD P o).sgn c <;> simp
  simp only [numNegative, key]
  rfl

end Published.Links.SignedCrossings
