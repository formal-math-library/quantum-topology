/-
The frame of the antiparallel second move.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiCycle
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepPigments

/-!
# An antiparallel bigon pulled straight

Where both crossings of an antiparallel bigon have their thick edges, the web less twice the cycle
round the bigon consists of the two strands running past each other along pieces of the two
ladders.  A diagram drawn with these strands in place of the bigon has this web as its resolution
at every choice at the other crossings, and the same squares there.  So its resolutions and those
of the diagram with the bigon differ by a step round the bigon, and no change of coordinates
comes in.

* `GlFoam.DrawnDiagram.bigonLoop`: the points round the bigon.
* `GlFoam.DrawnDiagram.BigonStraightening`: such a diagram.
* `GlFoam.DrawnDiagram.BigonStraightening.Agrees`: corresponding choices.
-/

namespace GlFoam

namespace DrawnDiagram

/-- The points round an antiparallel bigon, its crossings smoothed if `thick` is false and thick
edges if it is true. -/
noncomputable def bigonLoop (D : DrawnDiagram) (l thick : Bool) (A B : Fin D.numCrossings) :
    Fin (D.bigonPieces l thick A B).length → ℝ × ℝ :=
  fun j => D.pieceTail ((D.bigonPieces l thick A B).get j)

/-- `E` is `D'` with the two strands of the bigon at `A` and `B` drawn past each other along the
pieces of the ladders. -/
structure BigonStraightening (E D' : DrawnDiagram) (A B : Fin D'.numCrossings) (l : Bool) where
  /-- The crossings bound an antiparallel bigon. -/
  bigon : D'.IsAntiBigon A B l
  /-- The corresponding crossing. -/
  crossing : Fin E.numCrossings ≃ {d // d ∉ ({c | c = A ∨ c = B} : Set (Fin D'.numCrossings))}
  /-- Corresponding crossings have the same sign. -/
  positive_iff : ∀ d, D'.IsPositive (crossing d).1 ↔ E.IsPositive d
  /-- Corresponding crossings have the same ladder. -/
  node_eq : ∀ d k, D'.node (crossing d).1 k = E.node d k
  /-- Colours one stay. -/
  colour_eq : (∀ e, D'.colour e = 1) → ∀ e, E.colour e = 1
  /-- A resolution of `E` has the flows of the one of `D'` with thick edges at the bigon, less
  twice the cycle round it. -/
  netFlow_eq : (∀ e, D'.colour e = 1) → ∀ (r : E.State) (R : D'.State),
    (∀ d, (R (crossing d).1 : ℕ) = r d) → (R A : ℕ) = 1 → (R B : ℕ) = 1 → ∀ p q,
      (E.resolution r).netFlow p q = (D'.resolution R).netFlow p q -
        2 * polygonTurns (D'.bigonLoop l true A B) p q

namespace BigonStraightening

variable {E D' : DrawnDiagram} {A B : Fin D'.numCrossings} {l : Bool}

/-- The choice `R` is `r` at the other crossings, `a` at the negative and `b` at the positive
crossing of the bigon. -/
def Agrees (S : BigonStraightening E D' A B l) (r : E.State) (R : D'.State) (a b : ℕ) : Prop :=
  (∀ d, (R (S.crossing d).1 : ℕ) = r d) ∧ (R A : ℕ) = a ∧ (R B : ℕ) = b

end BigonStraightening

end DrawnDiagram

end GlFoam
