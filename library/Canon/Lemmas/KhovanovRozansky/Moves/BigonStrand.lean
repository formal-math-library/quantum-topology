/-
The mirror image of move II for antiparallel strands.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.CrossingSwap
import Canon.Lemmas.KhovanovRozansky.Moves.StrandForm

/-!
# The mirror image of move II for antiparallel strands

Move II for two strands with opposite directions, `KhovanovRozansky.WiringBigonAntiparallel`, is
stated for the left strand running upwards.  Its mirror image, with the left strand running
downwards, is not obtained from it by renaming the variables: in the first the two crossings
share their variables on the left, in the second those on the right.  It follows from the
symmetry of the complex of a crossing under turning the picture over,
`KhovanovRozansky.piece_crossing_swap`
(`KhovanovRozansky.WiringBigonAntiparallel.mirror`).
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {n : ℕ}

/-- The potential of two strands, written out. -/
theorem strandPotential_two (n : ℕ) : strandPotential n 2 =
    MvPolynomial.X 2 ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1)
      + (MvPolynomial.X 3 ^ (n + 1) - MvPolynomial.X 1 ^ (n + 1)) := by
  unfold strandPotential
  rw [Fin.sum_univ_two]
  rfl

/-- Move II for antiparallel strands in its mirror image: the left strand runs downwards and the
right strand upwards. -/
theorem WiringBigonAntiparallel.mirror (h : WiringBigonAntiparallel n) (s : Bool) :
    ComplexEquiv
      (wiringComplex n [PieceCode.crossing s (3 : Fin 6) 4 5 0, .crossing (!s) 2 5 4 1]
        (Fin.castLE (by norm_num) : Fin (2 + 2) → Fin 6) (strandPotential n 2))
      (wiringComplex n [PieceCode.arc (0 : Fin (2 + 2)) 2, .arc 1 3] id (strandPotential n 2)) :=
  (complexEquiv_wiringComplex_of_equiv
    (show (wiringPiece n [PieceCode.crossing s (3 : Fin 6) 4 5 0, .crossing (!s) 2 5 4 1]).Equiv
        (wiringPiece n [PieceCode.crossing s (4 : Fin 6) 3 0 5, .crossing (!s) 5 2 1 4]) from
      complex.Piece.Equiv.tensor (piece_crossing_swap n s 3 4 5 0)
        (piece_crossing_swap n (!s) 2 5 4 1)) _ _).trans (h s)

end KhovanovRozansky
