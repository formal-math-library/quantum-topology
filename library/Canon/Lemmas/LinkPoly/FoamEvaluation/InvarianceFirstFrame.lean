/-
A curl pulled straight in a drawing.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiCycle

/-!
# A curl pulled straight

Where the crossing of a curl is smoothed, the loop is a circle and the strand goes on along three
pieces of the ladder.  A diagram drawn with these three pieces in place of the curl has, at every
choice at the other crossings, the segments of the smoothed resolution that are not on the
circle, and the same squares at the other crossings.  So its resolutions and those of the diagram
with the curl differ by a step round the circle, and no change of coordinates comes in.

* `GlFoam.DrawnDiagram.CurlStraightening`: such a diagram.
* `GlFoam.DrawnDiagram.CurlStraightening.Agrees`: corresponding choices.
* `GlFoam.DrawnDiagram.loopCycle`: the circle.
* `GlFoam.dotPower`: dots on a membrane of thickness one.
-/

namespace GlFoam

/-- The decoration of a membrane of thickness one by `j` dots. -/
noncomputable def dotPower (j : ℕ) : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ :=
  ⟨MvPolynomial.X 0 ^ j, fun e => by rw [map_pow, MvPolynomial.rename_X, Subsingleton.elim (e 0) 0]⟩

/-- At a colouring the dots give a power of the variable of the pigment. -/
theorem rename_dotPower {N : ℕ} (f : Fin 1 → Fin N) (j : ℕ) :
    MvPolynomial.rename f (dotPower j).1 = MvPolynomial.X (f 0) ^ j := by
  simp [dotPower]

namespace DrawnDiagram

/-- The points round the loop at the crossing `c`, the crossing being smoothed. -/
noncomputable def loopCycle (D : DrawnDiagram) (c : Fin D.numCrossings) (l : Bool) :
    Fin (D.bigonSide l false c c).length → ℝ × ℝ :=
  fun j => D.pieceTail ((D.bigonSide l false c c).get j)

instance (D : DrawnDiagram) (c : Fin D.numCrossings) (l : Bool) :
    NeZero (D.bigonSide l false c c).length :=
  ⟨by simp [bigonSide]⟩

/-- `E` is `D'` with the loop at the crossing `c`, on the side `l`, left out and the strand drawn
along the pieces of the smoothed crossing. -/
structure CurlStraightening (E D' : DrawnDiagram) (c : Fin D'.numCrossings) (l : Bool) where
  /-- The corresponding crossing. -/
  crossing : Fin E.numCrossings ≃ {d // d ∉ ({c} : Set (Fin D'.numCrossings))}
  /-- Corresponding crossings have the same sign. -/
  positive_iff : ∀ d, D'.IsPositive (crossing d).1 ↔ E.IsPositive d
  /-- Corresponding crossings have the same ladder. -/
  node_eq : ∀ d k, D'.node (crossing d).1 k = E.node d k
  /-- Colours one stay. -/
  colour_eq : (∀ e, D'.colour e = 1) → ∀ e, E.colour e = 1
  /-- The piece of `D'` that a piece is. -/
  piece : E.Piece → D'.Piece
  /-- Different pieces are different. -/
  piece_injective : Function.Injective piece
  /-- The pieces at a crossing stay. -/
  piece_inr : ∀ d i, piece (.inr (d, i)) = .inr ((crossing d).1, i)
  /-- A piece starts where it did. -/
  tail_piece : ∀ x, D'.pieceTail (piece x) = E.pieceTail x
  /-- A piece ends where it did. -/
  head_piece : ∀ x, D'.pieceHead (piece x) = E.pieceHead x
  /-- With the curl smoothed a piece has the thickness that it has in `E`. -/
  thickness_piece : (∀ e, D'.colour e = 1) → ∀ (r : E.State) (R : D'.State),
    (∀ d, (R (crossing d).1 : ℕ) = r d) → (R c : ℕ) = 0 →
      ∀ x, D'.pieceThickness R (piece x) = E.pieceThickness r x
  /-- No piece is on the circle. -/
  piece_notMem : ∀ x, piece x ∉ D'.bigonSide l false c c
  /-- With the curl smoothed the other pieces present are all there. -/
  exists_piece : ∀ R : D'.State, (R c : ℕ) = 0 → ∀ y, D'.pieceThickness R y ≠ 0 →
    y ∉ D'.bigonSide l false c c → ∃ x, piece x = y

namespace CurlStraightening

variable {E D' : DrawnDiagram} {c : Fin D'.numCrossings} {l : Bool}

/-- The choice `R` is `r` at the other crossings and `v` at the curl. -/
def Agrees (S : CurlStraightening E D' c l) (r : E.State) (R : D'.State) (v : ℕ) : Prop :=
  (∀ d, (R (S.crossing d).1 : ℕ) = r d) ∧ (R c : ℕ) = v

end CurlStraightening

end DrawnDiagram

end GlFoam
