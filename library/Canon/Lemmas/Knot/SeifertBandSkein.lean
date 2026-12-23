/-
A skein triple with bordered Seifert matrices over a link with at least two components.
-/
import Canon.Lemmas.Knot.BandPositionExistence
import Canon.Lemmas.Knot.BandBordered

/-!
# A skein triple with bordered Seifert matrices

Let `S` be a Seifert matrix of a link `L` with at least two components.  The Seifert surface can
be moved into band position for two different components
(`Knot.IsSeifertState.exists_isBandPosition`), and a half-twisted band glued to a surface in
band position gives the Seifert surfaces of the two other links of a skein triple
(`Knot.IsBandPosition.exists_isSkeinTriple_bordered`).  Hence `L` is isotopic to the third link
of a skein triple `(L₊, L₋, L₀)` whose first two links have Seifert matrices that are `S`
bordered by the same row and the same column, with corner entries `c` and `c + 1`.

## Main results

* `Knot.IsSeifertMatrix.exists_isSkeinTriple_bordered`: the skein triple and the two bordered
  Seifert matrices.
-/

open scoped Manifold

namespace Knot

variable {n : ℕ}

/-- A link `L` with at least two components and a Seifert matrix `S` is isotopic to the third
link of a skein triple `(L₊, L₋, L₀)` such that `L₊` and `L₋` have Seifert matrices that are
`Qᵀ S Q`, for a unimodular `Q`, bordered by the same row and the same column, with corner
entries `c` and `c + 1`. -/
theorem IsSeifertMatrix.exists_isSkeinTriple_bordered
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) :
    ∃ (L0 : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2))
      (Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1))
      (Q : Matrix (Fin r) (Fin r) ℤ) (u v : Fin r → ℤ) (c : ℤ),
      L.IsotopicB L0 ∧ IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp Lm L0 ∧
      IsUnit Q.det ∧
      IsSeifertMatrix Lp (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (Q.transpose * S * Q) (Matrix.of fun i (_ : Fin 1) => u i)
          (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => c))) ∧
      IsSeifertMatrix Lm (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (Q.transpose * S * Q) (Matrix.of fun i (_ : Fin 1) => u i)
          (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => c + 1))) := by
  obtain ⟨x, F, -, -, -, st, -⟩ := hS.exists_isSeifertState
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
  obtain ⟨L0, F0, st0, hpos⟩ := st.exists_isBandPosition h01
  obtain ⟨Lp, Lm, u, v, c, hT, hp, hm, -⟩ := hpos.exists_isSkeinTriple_bordered h01 st0
  have hiso := st0.1
  refine ⟨L0, Lp, Lm, 1, u, v, c, hiso, hT, ?_, ?_, ?_⟩
  · rw [Matrix.det_one]
    exact isUnit_one
  · rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact hp
  · rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact hm

end Knot
