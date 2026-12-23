/-
Words of nonorientable closed surfaces: products of squares, and commutators with a Klein bottle.
-/
import Canon.Lemmas.Links2.Proofs.SurfaceWord.Commutators
import Canon.Lemmas.Port.Combinatorics.SurfaceWord.Standard
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Standard
import Canon.Published2.SurfaceSymbol.NormalForm

/-!
# Products of squares and the symbols of nonorientable surfaces

The proofs use products of squares of arbitrary letters, and the standard relators of nonorientable
surfaces in free groups.  The official symbols of these surfaces are lists of signed letters, and
`FreeGroup.mk` turns them into relators.  Each of the notions stands twice in the proofs.

## Main statements

* `Published2.Links.SurfaceWord.squareWord_eq_map_crosscapWord`: products of squares, as words.
* `Published2.Links.SurfaceWord.squaresWord_eq_mk`: products of squares in free groups.
* `Published2.Links.SurfaceWord.nonorientableWord_eq_mk`: products of commutators with the relator
  of a Klein bottle.
-/

open Published2.SurfaceSymbol (crosscapWord kleinWord)

namespace Published2.Links.SurfaceWord

variable {α : Type*}

/-- The symbol of the sum of `n` projective planes is the product of the squares of its letters. -/
theorem crosscapWord_eq_squareWord (n : ℕ) :
    crosscapWord n = Canon.SurfaceWord.squareWord (List.finRange n) :=
  rfl

/-- The product of the squares of the letters in a list is the symbol of a sum of projective planes,
one for each entry of the list, with the entries in the place of its letters. -/
theorem squareWord_eq_map_crosscapWord (S : List α) :
    Canon.SurfaceWord.squareWord S =
      (crosscapWord S.length).map (Prod.map (fun i => S[i]) id) := by
  have h : S = (List.finRange S.length).map fun i => S[i] := by
    simp [← List.ofFn_eq_map]
  rw [crosscapWord, List.map_flatMap, Canon.SurfaceWord.squareWord]
  conv_lhs => rw [h, List.flatMap_map]
  rfl

/-- The same for the other copy `Port.SurfaceWord.squareWord` of the product of squares. -/
theorem portSquareWord_eq_map_crosscapWord (S : List α) :
    Port.SurfaceWord.squareWord S =
      (crosscapWord S.length).map (Prod.map (fun i => S[i]) id) :=
  squareWord_eq_map_crosscapWord S

/-- The product of the squares of `k` generators of a free group is the relator given by the symbol
of the sum of `k` projective planes. -/
theorem squaresWord_eq_mk (k : ℕ) :
    Canon.SurfaceWord.squaresWord k = FreeGroup.mk (crosscapWord k) := by
  rw [crosscapWord_eq_squareWord, Canon.SurfaceWord.mk_squareWord, Canon.SurfaceWord.squaresWord,
    List.ofFn_eq_map]

/-- The same for the other copy `Port.SurfaceWord.squaresWord`. -/
theorem portSquaresWord_eq_mk (k : ℕ) :
    Port.SurfaceWord.squaresWord k = FreeGroup.mk (crosscapWord k) :=
  squaresWord_eq_mk k

/-- The product of the commutators of `g` pairs of generators of a free group is the relator given
by the official surface word. -/
theorem orientableWord_eq_mk (g : ℕ) :
    Canon.SurfaceWord.orientableWord g = FreeGroup.mk (FlatConnection.surfaceWord g) := by
  rw [surfaceWord_eq_commutatorWord, Canon.SurfaceWord.mk_commutatorWord,
    Canon.SurfaceWord.orientableWord, List.ofFn_eq_map, List.map_map]
  rfl

/-- The product of `m` commutators and the relator of a Klein bottle is the relator given by the
symbol of the sum of `m` tori and a Klein bottle. -/
theorem nonorientableWord_eq_mk (m : ℕ) :
    Canon.SurfaceWord.nonorientableWord m = FreeGroup.mk (kleinWord m) := by
  rw [kleinWord, ← FreeGroup.mul_mk, Canon.SurfaceWord.nonorientableWord, orientableWord_eq_mk,
    FreeGroup.map.mk]
  rfl

/-- The same for the other copy `Port.SurfaceWord.nonorientableWord`. -/
theorem portNonorientableWord_eq_mk (m : ℕ) :
    Port.SurfaceWord.nonorientableWord m = FreeGroup.mk (kleinWord m) :=
  nonorientableWord_eq_mk m

end Published2.Links.SurfaceWord
