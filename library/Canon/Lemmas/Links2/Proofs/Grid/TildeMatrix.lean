/-
The matrix of the tilde grid complex in the proofs and the official differential.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.TopSlice
import Canon.Published2.GridTilde

/-!
# The matrix of the tilde grid complex

The proofs work with the matrix `FloerLinks.GrigsbyNi.tildeMatrix` of a weighted count of the
empty rectangles on a grid, where the squares with a marking have weight zero and the others weight
one.  It is the transpose of the matrix of the official differential of the tilde complex, which
counts the empty rectangles without markings.

## Main results

* `Published2.Links.GridTildeMatrix.tildeMatrix_apply`: the entries are the coefficients of the
  official differential.
* `Published2.Links.GridTildeMatrix.transpose_tildeMatrix`: the equality of matrices.
-/

open FloerLinks.GrigsbyNi

namespace Published2.Links.GridTildeMatrix

variable {n : ℕ} {k : Type*} [Field k]

/-- With weight zero on the squares of `Q` and weight one on the others the weight of a rectangle is
one if it avoids `Q` and zero otherwise. -/
theorem cellWeight_forbidWeight_one (Q : Set (Fin n × Fin n)) (r : Grid.EmptyRectB n)
    [Decidable (r.rect.Avoids Q)] :
    Grid.cellWeight (FloerLinks.Detection.forbidWeight Q (1 : Fin n × Fin n → k)) r.rect.chain =
      if r.rect.Avoids Q then 1 else 0 := by
  split_ifs with h
  · refine Finset.prod_eq_one fun p _ => ?_
    by_cases hp : p ∈ Q
    · rw [h p hp, Int.toNat_zero, pow_zero]
    · rw [FloerLinks.Detection.forbidWeight, Set.indicator_of_mem (Set.mem_compl hp),
        Pi.one_apply, one_pow]
  · exact by_contra fun h' => h (FloerLinks.Detection.avoids_of_cellWeight_ne_zero h')

/-- The entry of the matrix of the proofs in the row `x` and the column `y` is the coefficient of
the grid state `y` in the official differential of the grid state `x`, for every grid diagram, field
and sign assignment. -/
theorem tildeMatrix_apply (S : Grid.SignAssignment n) (G : Grid.Diagram n) (x y : Grid.State n) :
    tildeMatrix S G k x y = GridTilde.differential k G S (Finsupp.single x 1) y := by
  classical
  rw [tildeMatrix, Grid.weightedMatrix, Grid.rectMatrix_apply, GridTilde.differential,
    Finsupp.linearCombination_single, one_smul, Finsupp.finsetSum_apply, Finset.sum_filter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h : r.rect.Avoids G.markCells ↔
      (∀ i, r.rect.chain (i, G.X i) = 0) ∧ ∀ i, r.rect.chain (i, G.O i) = 0 := by
    refine ⟨fun h => ⟨fun i => h _ (Or.inl rfl), fun i => h _ (Or.inr rfl)⟩, ?_⟩
    rintro ⟨hX, hO⟩ ⟨i, j⟩ (e | e)
    exacts [(show G.X i = j from e) ▸ hX i, (show G.O i = j from e) ▸ hO i]
  simp only [cellWeight_forbidWeight_one, Finsupp.single_apply, ite_and (r.src = x), ← h]
  split_ifs <;> simp

/-- The matrix of the proofs is the transpose of the matrix of the official differential in the
basis of the grid states. -/
theorem transpose_tildeMatrix (S : Grid.SignAssignment n) (G : Grid.Diagram n) :
    (tildeMatrix S G k).transpose =
      LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
        (GridTilde.differential k G S) := by
  ext y x
  rw [Matrix.transpose_apply, tildeMatrix_apply, LinearMap.toMatrix_apply,
    Finsupp.coe_basisSingleOne, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply]

end Published2.Links.GridTildeMatrix
