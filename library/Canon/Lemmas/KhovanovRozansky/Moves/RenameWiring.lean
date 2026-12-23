import Canon.Lemmas.KhovanovRozansky.Moves.RenameEquiv
import Canon.Lemmas.KhovanovRozansky.Moves.RenamePiece
import Canon.Lemmas.MatrixFactorization.RestrictComp

/-!
# Renaming the variables of a wiring

Renaming the variables of complexes of graded factorizations along a map `f : ι → κ`, injective
or not, commutes, up to equivalence, with the tensor product of a list of complexes.  Since the
complex of a crossing, an arc or a circle at the variables `f i` is the renamed complex of the
same piece at the variables `i`, the tensor product of a list of codes at renamed variables is
the renamed tensor product of the list.  In particular the complex of a wiring over its boundary
does not change, up to equivalence, when all variables are renamed by a bijection.

## Main results

* `KhovanovRozansky.complex.Piece.Equiv.tensorList`: tensor products of two lists of complexes
  that are equivalent factor by factor.
* `KhovanovRozansky.equiv_wiringPiece_map`: the tensor product of a list of codes at renamed
  variables.
* `KhovanovRozansky.complexEquiv_wiringComplex_map_equiv`: renaming the variables of a wiring by
  a bijection.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {ι ι' κ : Type} {n : ℕ}

namespace complex.Piece

/-- The tensor products of two lists of complexes that are equivalent factor by factor are
equivalent. -/
theorem Equiv.tensorList {l l' : List (Piece ι n)} (h : List.Forall₂ Equiv l l') :
    (tensorList l).Equiv (tensorList l') := by
  induction h with
  | nil => exact Equiv.refl _
  | cons hP hl ih =>
    cases hl with
    | nil => exact hP
    | cons hQ hl' => exact hP.tensor ih

end complex.Piece

/-- The tensor product of a list of codes at renamed variables is the renamed tensor product. -/
theorem equiv_wiringPiece_map (f : ι → κ) (l : List (PieceCode ι)) :
    (wiringPiece n (l.map (PieceCode.map f))).Equiv ((wiringPiece n l).rename f) := by
  refine (complex.Piece.Equiv.tensorList ?_).trans
    (complex.Piece.baseChange_tensorList _ _ (l.map (PieceCode.piece n))).symm
  rw [List.map_map, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  exact fun p _ => PieceCode.equiv_piece_map f p

/-- Renaming the variables of a wiring by a bijection does not change its complex over the
boundary, up to equivalence. -/
theorem complexEquiv_wiringComplex_map_equiv (e : ι ≃ ι') (l : List (PieceCode ι)) (f : κ → ι)
    (w : MvPolynomial κ ℚ) :
    ComplexEquiv (wiringComplex n l f w) (wiringComplex n (l.map (PieceCode.map e)) (e ∘ f) w) :=
  complexEquiv_wiringComplex_map_equiv_of e l f w (equiv_wiringPiece_map e l)
    fun hf => nonempty_iso_renameFunctor_restrictFunctor_equiv e f hf w

end KhovanovRozansky
