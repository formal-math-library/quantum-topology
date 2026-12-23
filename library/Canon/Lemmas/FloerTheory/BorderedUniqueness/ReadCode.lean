/-
Nice diagrams with the codes read off them, and the left pieces of these codes.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.CodeQuotient
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Loops
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle
import Canon.Lemmas.BorderedFloer.Gluing.NiceBordered
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Basic

/-!
# Read codes and their left pieces

The uniqueness of the type D structure compares nice diagrams of the torus circle through the
codes read off them.  A left piece of a code is a nice admissible diagram of the reversed circle
that reads the capped mirrored code; its chosen generators are the unit ones.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsReadCode`: a nice diagram reads a code of loops.
* `FloerTheory.BorderedUniqueness.HasNiceStructure`: the structure of a nice diagram.
* `FloerTheory.BorderedUniqueness.IsBaseStep`: a stabilisation after shrinking the chart.
* `FloerTheory.BorderedUniqueness.IsLeftPiece`: the left piece of a code.
-/

open scoped Real
open Set HeegaardFloer BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
  BorderedFloer.LoopExchange
  FloerTheory.DiagonalPiece FloerTheory.BorderedUniqueness.Mirror
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The diagram `H` is nice, `γ` are its loops and the code, one of loops with small faces, is
read off its closed surface. -/
structure IsReadCode (H : AnalyticBorderedDiagram torusCircle) (γ : Fin 2 → Circle → H.Surface)
    {m : ℕ} (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (low : Fin m → Fin H.alphaCount ⊕ Fin 2) (up : Fin m → Fin (H.alphaCount + 1))
    (P : Finset (Fin m × ZMod 4)) : Prop where
  /-- The loops are the closed arcs with their directions. -/
  loops : IsLoopPair H γ
  /-- The code is read off the surface. -/
  code : IsBorderedCode univ H.alpha (upperCircles H) γ p₀ edge low up P
  /-- Its faces are small. -/
  smallFaces : HasSmallFaces p₀ edge P
  /-- It is one of loops. -/
  loopCode : IsLoopCode p₀ edge low P
  /-- The β-arcs stay on their circles. -/
  up_edge : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1
  /-- The diagram is nice. -/
  nice : IsNiceBordered H

/-- The nice diagram `H` reads a code whose structure is homotopy equivalent to `N`. -/
def HasNiceStructure {G : Type*} [Fintype G] [DecidableEq G]
    (H : AnalyticBorderedDiagram torusCircle) (N : TypeD G) : Prop :=
  ∃ (γ : Fin 2 → Circle → H.Surface) (m : ℕ) (p₀ : Fin m)
    (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (low : Fin m → Fin H.alphaCount ⊕ Fin 2)
    (up : Fin m → Fin (H.alphaCount + 1)) (P : Finset (Fin m × ZMod 4))
    (X : TypeD (BorderedGenerators p₀ low up)), IsReadCode H γ p₀ edge low up P ∧
      (∀ x, X.idem x = generatorIdem low x.1) ∧ X.δ = typeDMatrix p₀ edge low up P ∧
      N.IsHomotopyEquivalent X

/-- A stabilisation in the region of the basepoint, once the chart at the puncture is shrunk. -/
def IsBaseStep (A B : AnalyticBorderedDiagram torusCircle) : Prop :=
  ∃ (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1), Nonempty (BaseStabilisation (shrinkTo A hs) B)

variable {m g : ℕ} {p₀ : Fin m} {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)}

/-- The left piece of a code of the structure `N`: the capped mirrored code is read off it with
the arcs in reversed order and the chart of the extra point turned by an eighth of a turn, and
`eL` picks the points of the unit generators. -/
structure IsLeftPiece (L : AnalyticBorderedDiagram torusCircle.reverse)
    (N : TypeD (BorderedGenerators p₀ low up)) (hi : ∀ x, N.idem x = generatorIdem low x.1)
    (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P : Finset (Fin m × ZMod 4))
    (eL : BorderedGenerators p₀ low up → L.Generator) : Prop where
  /-- It is nice. -/
  nice : IsNiceBordered L
  /-- It is admissible. -/
  admissible : L.IsAdmissible
  /-- The code is read off it. -/
  read : ∃ (α : Fin (g + 1) ≃ Fin L.alphaCount) (β : Fin (g + 1 + 1) ≃ Fin (1 + L.alphaCount))
    (pt : Fin (m + 8) → L.Surface)
    (c : Fin (m + 8) → OpenPartialHomeomorph (univ : Set L.Surface) ℂ) (w : L.Surface),
    IsBorderedCodeAt univ (fun i => L.alpha (α i)) (fun j => L.beta (β j))
      (fun s : Fin 2 => L.arc s.rev) (oldPoint p₀)
      (DiagonalPiece.edge p₀ (exchangeEdge p₀ edge)) (DiagonalPiece.low up)
      (DiagonalPiece.up (exchangeLow low)) (marked p₀ (P.image (exchangeCorner p₀))) pt c w ∧
    L.baseRay ⊆ region univ (L.alphaSet ∪ L.betaSet) w ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, (((c (oldPoint p₀)).symm z : (univ : Set L.Surface)) :
      L.Surface) = L.endChart.symm (Complex.exp ((-(π / 4) : ℝ) * Complex.I) * z)) ∧
    ∀ x, (eL x).1 = pt '' (unitCapped hi x).1

end FloerTheory.BorderedUniqueness

end
