/-
The folded homology of transposed counts.
-/
import Canon.Lemmas.HeegaardFloer.FoldedInfinity
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The folded complex of a mirror diagram

The folded differential of transposed counts has the transposed matrix, so its image and its
kernel have the dimensions of those of the given counts: the folded homology of a mirror diagram
has as many dimensions as that of the diagram.

## Main results

* `FloerTheory.InfinityMirror.finrank_folded_transpose`
-/

open Module HeegaardFloer FloerAnalysis FloerAnalysis.GradedTower

noncomputable section

namespace FloerTheory.InfinityMirror

variable {K : Type*} [Field K] {G G' : Type*} [Fintype G] [Fintype G'] [DecidableEq G]
  [DecidableEq G']

/-- The matrix of the folded differential. -/
theorem toMatrix_foldedDifferential (c : G → G → ℤ → K) :
    LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne (foldedDifferential c) =
      Matrix.of fun y x => ∑ᶠ n, c x y n := by
  ext y x
  simp [LinearMap.toMatrix_apply, foldedDifferential_single_apply]

/-- The dimension of the image is the rank of the matrix. -/
theorem finrank_range_foldedDifferential (c : G → G → ℤ → K) :
    finrank K (LinearMap.range (foldedDifferential c)) =
      (Matrix.of fun y x => ∑ᶠ n, c x y n).rank := by
  rw [Matrix.rank_eq_finrank_range_toLin _ Finsupp.basisSingleOne Finsupp.basisSingleOne,
    ← toMatrix_foldedDifferential, Matrix.toLin_toMatrix]

omit [DecidableEq G] [DecidableEq G'] in
/-- **Transposed counts have folded homology of the same dimension.** -/
theorem finrank_folded_transpose {c : G → G → ℤ → K} {c' : G' → G' → ℤ → K} (E : G' ≃ G)
    (h : ∀ x y, ∑ᶠ n, c' x y n = ∑ᶠ n, c (E y) (E x) n) :
    finrank K (LinearMap.range (foldedDifferential c')) =
        finrank K (LinearMap.range (foldedDifferential c)) ∧
      finrank K (LinearMap.ker (foldedDifferential c')) =
        finrank K (LinearMap.ker (foldedDifferential c)) := by
  classical
  have hr : finrank K (LinearMap.range (foldedDifferential c')) =
      finrank K (LinearMap.range (foldedDifferential c)) := by
    rw [finrank_range_foldedDifferential, finrank_range_foldedDifferential,
      ← Matrix.rank_transpose, ← Matrix.rank_submatrix (Matrix.of fun y x => ∑ᶠ n, c x y n) E E]
    congr 1
    ext x y
    simp [h x y]
  refine ⟨hr, ?_⟩
  have h1 := (foldedDifferential c').finrank_range_add_finrank_ker
  have h2 := (foldedDifferential c).finrank_range_add_finrank_ker
  rw [finrank_finsupp_self, Fintype.card_congr E] at h1
  rw [finrank_finsupp_self] at h2
  omega

end FloerTheory.InfinityMirror

end
