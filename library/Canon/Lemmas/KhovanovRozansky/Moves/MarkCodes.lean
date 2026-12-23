/-
The wiring of a marked oriented tangle diagram on its marks.
-/
import Canon.Lemmas.KhovanovRozansky.Wiring
import Canon.Lemmas.KhovanovRozansky.Marking

/-!
# The wiring of a marked tangle diagram

The complex of a marked oriented tangle diagram is the complex of a wiring whose variables are
the marks: every crossing at the four marks next to it, an arc between consecutive marks, and a
circle for every closed component without crossings and without marks.

* `KhovanovRozansky.markCodes D o m`: the codes of these factors.
* `KhovanovRozansky.strict_eq_wiringComplex`: the complex of the diagram is the complex of this
  wiring.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

open complex

variable {a b : ℕ} (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)

/-- The code of the crossing `c` of a marked oriented diagram at the four marks next to it. -/
def markCrossingCode (c : D.Crossing) : PieceCode (m.Mark o) :=
  .crossing (isPositive D o c) (crossingMarks D o m c).1 (crossingMarks D o m c).2.1
    (crossingMarks D o m c).2.2.1 (crossingMarks D o m c).2.2.2

/-- The wiring of a marked oriented diagram on its marks: the code of every crossing at the four
marks next to it, an arc for every arc between consecutive marks, and a circle for every closed
component without crossings and without marks. -/
def markCodes : List (PieceCode (m.Mark o)) :=
  List.ofFn (markCrossingCode D o m) ++ (m.arcs o).map (fun p => PieceCode.arc p.1 p.2) ++
    m.marklessLoops.map fun _ => PieceCode.circle

/-- The tensor factors of the complex of a marked oriented diagram are the factors named by the
wiring on its marks. -/
theorem pieces_eq_map_markCodes (n : ℕ) :
    pieces n D o m = (markCodes D o m).map (PieceCode.piece n) := by
  unfold pieces markCodes
  rw [List.map_append, List.map_append, List.map_ofFn, List.map_map, List.map_map]
  rfl

/-- The potentials of the wiring of a marked oriented diagram add up to the potential of the end
points. -/
theorem wiringPiece_markCodes_fst (n : ℕ) (ε : Fin a ⊕ Fin b → Bool)
    (hε : ∀ p, o.out (Sum.inr p) = ε p) :
    (wiringPiece n (markCodes D o m)).1 =
      MvPolynomial.rename (m.boundaryMark o) (boundaryPotential n ε) := by
  rw [wiringPiece, ← pieces_eq_map_markCodes]
  exact tensorList_pieces_fst n D o m ε hε

/-- The complex of a marked oriented diagram, before the passage to homotopy classes of maps, is
the complex of the wiring on its marks. -/
theorem strict_eq_wiringComplex (n : ℕ) (ε : Fin a ⊕ Fin b → Bool)
    (hε : ∀ p, o.out (Sum.inr p) = ε p) :
    complex.strict n D o m ε hε =
      wiringComplex n (markCodes D o m) (m.boundaryMark o) (boundaryPotential n ε) := by
  have key : ∀ (L L' : List (Piece (m.Mark o) n)) (hL : L = L')
      (h : (Piece.tensorList L).1 = MvPolynomial.rename (m.boundaryMark o) (boundaryPotential n ε))
      (h' : (Piece.tensorList L').1 =
        MvPolynomial.rename (m.boundaryMark o) (boundaryPotential n ε)),
      ((ofEqFunctor h ⋙ restrictFunctor (m.boundaryMark o) (m.boundaryMark_injective o) n
        (boundaryPotential n ε)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (Piece.tensorList L).2 =
      ((ofEqFunctor h' ⋙ restrictFunctor (m.boundaryMark o) (m.boundaryMark_injective o) n
        (boundaryPotential n ε)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (Piece.tensorList L').2 := by
    intro L L' hL h h'
    subst hL
    rfl
  rw [wiringComplex_of _ _ _ (m.boundaryMark_injective o) (wiringPiece_markCodes_fst D o m n ε hε)]
  exact key _ _ (pieces_eq_map_markCodes D o m n) _ _

end KhovanovRozansky
