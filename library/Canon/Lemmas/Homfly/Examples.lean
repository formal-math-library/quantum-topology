/-
Oriented link diagrams for the tests of the HOMFLY-PT polynomial.
-/
import Canon.Diagram.Basic
import Canon.Lemmas.Diagram.ExampleCodes
import Canon.Lemmas.Diagram.ExamplePlanar

/-!
# Oriented diagrams for the tests of the HOMFLY-PT polynomial

Codes of a few standard diagrams together with an orientation, built on the arc tables of
`Canon/Lemmas/Diagram/ExampleCodes.lean`: crossingless circles, the diagrams of the unknot with one
crossing, the Hopf link with both linkings, two circles of which one lies on top of the other, an
unknot with two crossings, the two trefoils, the figure-eight knot and the knot `8_19`.
-/

namespace LinkPoly

namespace HomflyExample

open Diagram

/-- `k` circles without crossings. -/
def loops (k : ℕ) : PD :=
  ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd fun c => c.elim0, PD.overOfOdd_rot _, k⟩

/-- An orientation of `k` circles without crossings. -/
def loopsO (k : ℕ) : (loops k).Orientation :=
  ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩

/-- The diagram of the unknot with one positive crossing. -/
def kinkPos : PD :=
  ⟨1, Example.kinkEdge, Example.kinkEdge_edge, Example.kinkEdge_ne,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The orientation of the positive kink that arrives at its crossing first on the over strand. -/
def kinkPosO : kinkPos.Orientation :=
  ⟨fun d => decide (d.2 = 0 ∨ d.2 = 3), by decide, by decide, fun i => i.elim0⟩

/-- The reverse orientation of the positive kink. -/
def kinkPosRevO : kinkPos.Orientation :=
  ⟨fun d => decide (d.2 = 1 ∨ d.2 = 2), by decide, by decide, fun i => i.elim0⟩

/-- The diagram of the unknot with one negative crossing. -/
def kinkNeg : PD :=
  ⟨1, Example.kinkEdge, Example.kinkEdge_edge, Example.kinkEdge_ne,
    PD.overOfOdd fun _ => false, PD.overOfOdd_rot _, 0⟩

/-- The orientation of the negative kink that arrives at its crossing first on the under
strand. -/
def kinkNegO : kinkNeg.Orientation :=
  ⟨fun d => decide (d.2 = 0 ∨ d.2 = 3), by decide, by decide, fun i => i.elim0⟩

/-- The standard diagram of the Hopf link, with two crossings. -/
def hopf : PD :=
  ⟨2, Example.hopfEdge, Example.hopfEdge_edge, Example.hopfEdge_ne,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The orientation of the Hopf diagram with two negative crossings. -/
def hopfNegO : hopf.Orientation :=
  ⟨fun d => decide (d.2 = 0 ∨ d.2 = 1), by decide, by decide, fun i => i.elim0⟩

/-- The orientation of the Hopf diagram with two positive crossings: one of the two components of
`hopfNegO` is reversed. -/
def hopfPosO : hopf.Orientation :=
  ⟨fun d : Fin 2 × ZMod 4 => decide (d ∈ [(0, 0), (1, 1), (1, 2), (0, 3)]), by decide,
    by decide, fun i => i.elim0⟩

/-- Two circles crossing twice, one of them on top of the other at both crossings: a diagram of
the unlink with two components on the arcs of the Hopf diagram. -/
def stacked : PD :=
  ⟨2, Example.hopfEdge, Example.hopfEdge_edge, Example.hopfEdge_ne,
    PD.overOfOdd fun c => decide (c = 0), PD.overOfOdd_rot _, 0⟩

/-- An orientation of the two stacked circles. -/
def stackedO : stacked.Orientation :=
  ⟨fun d => decide (d.2 = 0 ∨ d.2 = 1), by decide, by decide, fun i => i.elim0⟩

/-- A diagram of the unknot with two crossings, one strand passing over the other at both. -/
def twoCrossingUnknot : PD :=
  ⟨2, Example.twoCrossingUnknotEdge, Example.twoCrossingUnknotEdge_edge,
    Example.twoCrossingUnknotEdge_ne, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- An orientation of the unknot diagram with two crossings. -/
def twoCrossingUnknotO : twoCrossingUnknot.Orientation :=
  ⟨fun d : Fin 2 × ZMod 4 => decide (d ∈ [(0, 0), (0, 3), (1, 0), (1, 1)]), by decide,
    by decide, fun i => i.elim0⟩

/-- The standard diagram of the left-handed trefoil: three crossings, all negative. -/
def trefoilLeft : PD :=
  ⟨3, Example.trefoilEdge, Example.trefoilEdge_edge, Example.trefoilEdge_ne,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The orientation of the left-handed trefoil in which the strands arrive at every crossing at
the darts `0` and `1` and leave it at the darts `2` and `3`. -/
def trefoilLeftO : trefoilLeft.Orientation :=
  ⟨fun d => decide (d.2 = 2 ∨ d.2 = 3), by decide, by decide, fun i => i.elim0⟩

/-- The standard diagram of the right-handed trefoil: three crossings, all positive. -/
def trefoilRight : PD :=
  ⟨3, Example.trefoilEdge, Example.trefoilEdge_edge, Example.trefoilEdge_ne,
    PD.overOfOdd fun _ => false, PD.overOfOdd_rot _, 0⟩

/-- The orientation of the right-handed trefoil in which the strands arrive at every crossing at
the darts `0` and `1` and leave it at the darts `2` and `3`. -/
def trefoilRightO : trefoilRight.Orientation :=
  ⟨fun d => decide (d.2 = 2 ∨ d.2 = 3), by decide, by decide, fun i => i.elim0⟩

/-- The orientation of the right-handed trefoil with its first crossing changed that has the same
outgoing darts as `trefoilRightO`. -/
def trefoilRightChangedO : (trefoilRight.crossingChange (0 : Fin 3)).Orientation :=
  ⟨fun d => decide (d.2 = 2 ∨ d.2 = 3), by decide, by decide, fun i => i.elim0⟩

/-- The standard diagram of the figure-eight knot, with four crossings. -/
def figureEight : PD :=
  ⟨4, Example.figureEightEdge, Example.figureEightEdge_edge, Example.figureEightEdge_ne,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- An orientation of the figure-eight diagram. -/
def figureEightO : figureEight.Orientation :=
  ⟨fun d : Fin 4 × ZMod 4 => decide (d ∈ [(0, 0), (0, 3), (1, 0), (1, 3), (2, 0), (2, 1),
    (3, 0), (3, 1)]), by decide, by decide, fun i => i.elim0⟩

/-- The standard diagram of the knot `8_19`, with eight crossings, all positive. -/
def knot819 : PD :=
  ⟨8, Example.knot819Edge, Example.knot819Edge_edge, Example.knot819Edge_ne,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- An orientation of the diagram of the knot `8_19`. -/
def knot819O : knot819.Orientation :=
  ⟨fun d => decide (d.2 = 0 ∨ d.2 = 3), by decide, by decide, fun i => i.elim0⟩

end HomflyExample

end LinkPoly
