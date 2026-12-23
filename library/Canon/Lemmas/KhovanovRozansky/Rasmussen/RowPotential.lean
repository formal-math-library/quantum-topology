/-
The potential of the normal form of the level wiring of a closed braid is zero.
-/
import Canon.Lemmas.KhovanovRozansky.Rasmussen.CubeHomology
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Differentials
import Canon.Lemmas.KhovanovRozansky.Moves.CrossingSwap

/-!
# The potential of the normal form of the level wiring

The normal form `rowPieces n w` of the level wiring of the closed braid of `w` has one tensor
factor for every mark: the complex of two Koszul factorizations of rank one of a letter stands at
the second mark of the letter, and the other marks carry their Koszul factorizations of rank one.
The potential of the factor at a mark is the product of the two entries of the Koszul pair at
that mark, and these products add up to zero over all marks.  So the tensor product is a complex
of factorizations of the zero potential, and `rowComplex n w` is its restriction to the
polynomial ring without variables.

* `KhovanovRozansky.Rasmussen.tensorList_rowPieces_fst`: the potential is zero.
* `KhovanovRozansky.Rasmussen.rowComplex_eq`: the complex `rowComplex n w` is the restriction
  of the tensor product.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

namespace Rasmussen

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The potential of the complex of two Koszul factorizations of rank one of the `j`-th letter
is the product of the two entries of the second Koszul pair of its crossing, in either
resolution. -/
theorem rowPiece_fst (ε : Fin w.length → Bool) (j : Fin w.length) :
    (rowPiece n w j).1 =
      (rowPair n w MvPolynomial.X ε (secondMark w j)).1 *
        (rowPair n w MvPolynomial.X ε (secondMark w j)).2 := by
  rw [rowPair_secondMark]
  show wideEdgeU₂ n _ _ _ _ * (_ * _) = _
  rw [wideEdgeU₂_swap]
  cases ε j
  · simp only [secondRow, Bool.false_eq_true, if_false]
    ring
  · simp only [secondRow, if_true]
    ring

/-- The potential of the normal form of the level wiring is zero: it is the sum over all marks
of the products of the two entries of the Koszul pairs, and the polynomial ring of a closed
wiring has no boundary variable. -/
theorem tensorList_rowPieces_fst :
    (complex.Piece.tensorList (rowPieces n w)).1 =
      MvPolynomial.rename (noBoundary (Mark w)) (boundaryPotential n fun _ => false) := by
  classical
  have h0 : MvPolynomial.rename (noBoundary (Mark w)) (boundaryPotential n fun _ => false) = 0 := by
    simp [boundaryPotential]
  rw [h0, complex.Piece.tensorList_fst, rowPieces, List.map_append, List.sum_append, List.map_ofFn,
    List.sum_ofFn, List.map_map]
  set g : Mark w → MvPolynomial (Mark w) ℚ := fun r =>
    (rowPair n w MvPolynomial.X (fun _ => false) r).1 *
      (rowPair n w MvPolynomial.X (fun _ => false) r).2 with hg
  have h1 : ∑ j : Fin w.length, (Sigma.fst ∘ rowPiece n w) j =
      ∑ r ∈ Finset.univ.filter (fun r : Mark w => ¬ ∀ j, r ≠ secondMark w j), g r := by
    have himg : Finset.univ.filter (fun r : Mark w => ¬ ∀ j, r ≠ secondMark w j) =
        Finset.univ.image (secondMark w) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, not_forall,
        not_not]
      exact ⟨fun ⟨j, hj⟩ => ⟨j, hj.symm⟩, fun ⟨j, hj⟩ => ⟨j, hj.symm⟩⟩
    rw [himg, Finset.sum_image fun j _ j' _ h => secondMark_injective w h]
    exact Finset.sum_congr rfl fun j _ => rowPiece_fst n w (fun _ => false) j
  have h2 : ((plainMarks w).map (Sigma.fst ∘ fun r =>
      complex.Piece.ofFactorization (rowFactor n w (fun _ => false) r).2)).sum =
      ∑ r ∈ Finset.univ.filter (fun r : Mark w => ∀ j, r ≠ secondMark w j), g r := by
    rw [plainMarks, ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    rfl
  rw [h1, h2, add_comm, Finset.sum_filter_add_sum_filter_not]
  exact sum_rowPair n w MvPolynomial.X fun _ => false

/-- The complex of the normal form of the level wiring is the tensor product of `rowPieces n w`,
with its potential rewritten as the potential of a closed wiring and its terms regarded over
the polynomial ring without variables. -/
theorem rowComplex_eq :
    rowComplex n w =
      ((ofEqFunctor (tensorList_rowPieces_fst n w) ⋙
          restrictFunctor (noBoundary (Mark w)) (noBoundary_injective (Mark w)) n
            (boundaryPotential n fun _ => false)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (complex.Piece.tensorList (rowPieces n w)).2 :=
  dif_pos (tensorList_rowPieces_fst n w)

end Rasmussen

end KhovanovRozansky
