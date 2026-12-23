import Canon.Cluster.ExchangeMatrix
import Canon.Lemmas.Cluster.MutationFinite.Extension.Leaf
import Canon.Lemmas.Cluster.MutationFinite.Rows
import Canon.Other.Proofs.QuantumGroup.Cluster.QuantumSeed
import Canon.RingTheory.ClusterAlgebra.Basic

/-!
# The mutations of exchange matrices agree

The library has two official mutations of exchange matrices: `Cluster.matrixMutation`, for integer
matrices whose columns name some of the rows, and `Matrix.mutate`, for matrices over an ordered ring
whose rows are split into exchangeable and frozen ones. Proofs use three more versions, for the
exchange matrices of quantum seeds, for functions of two natural numbers and for lists of rows. All
five are the same operation.

## Main results

* `Published2.Links.ExchangeMatrix.matrixMutation_inl`: the two official mutations agree.
* `Published2.Links.ExchangeMatrix.mutateExchangeMatrix_eq`: the mutation of quantum seeds.
* `Published2.Links.ExchangeMatrix.mutate_mutateEntries`: the mutation of functions of two numbers.
* `Published2.Links.ExchangeMatrix.mutate_mutateRows`: the mutation of lists of rows.
-/

namespace Published2.Links.ExchangeMatrix

/-- The change of an entry in the exchange rule, written with absolute values and with positive
parts. -/
theorem half_abs_eq (a b : ℤ) :
    (|a| * b + a * |b|) / 2 = max a 0 * max b 0 - max (-a) 0 * max (-b) 0 := by
  have h : |a| * b + a * |b| = 2 * (max a 0 * max b 0 - max (-a) 0 * max (-b) 0) := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp [abs_of_nonneg, abs_of_nonpos, ha, hb] <;> ring
  rw [h, Int.mul_ediv_cancel_left _ two_ne_zero]

variable {I I' : Type*} [DecidableEq I] [DecidableEq I']

/-- The two official mutations of exchange matrices agree: for an integer matrix whose rows are
split into the exchangeable ones, which also name the columns, and the frozen ones,
`Cluster.matrixMutation` is `Matrix.mutate`. -/
theorem matrixMutation_inl (B : Matrix (I ⊕ I') I ℤ) (k : I) :
    Cluster.matrixMutation Sum.inl B k = Matrix.mutate B k := by
  ext i j
  simp only [Cluster.matrixMutation, Matrix.mutate, Matrix.of_apply, half_abs_eq, add_sub_assoc]

/-- `Canon.mutateExchangeMatrix`, the mutation of the exchange matrix of a quantum seed, is the
official `Cluster.matrixMutation` for the inclusion of the exchangeable indices in all indices. -/
theorem mutateExchangeMatrix_eq {ι : Type*} [DecidableEq ι] {ex : Finset ι} (B : Matrix ι ex ℤ)
    (i : ex) : Canon.mutateExchangeMatrix B i = Cluster.matrixMutation Subtype.val B i :=
  rfl

/-- `Cluster.Quiv.mutateEntries`, the mutation of a function of two natural numbers, is the
official `Cluster.matrixMutation` of the infinite square matrix with these entries. -/
theorem mutateEntries_eq (M : ℕ → ℕ → ℤ) (k : ℕ) :
    Matrix.of (Cluster.Quiv.mutateEntries M k) = Cluster.matrixMutation id (Matrix.of M) k := by
  ext i j
  simp [Cluster.Quiv.mutateEntries, Cluster.matrixMutation, Cluster.Quiv.absInt]

/-- `Cluster.Quiv.mutateEntries` agrees with the official `Matrix.mutate`: number the exchangeable
and the frozen indices by distinct natural numbers; then the entries of the mutated exchange matrix
are those of the mutated function. -/
theorem mutate_mutateEntries {g : I ⊕ I' → ℕ} (hg : Function.Injective g) (M : ℕ → ℕ → ℤ) (k : I) :
    Matrix.mutate (Matrix.of fun i j => M (g i) (g (.inl j))) k =
      Matrix.of fun i j => Cluster.Quiv.mutateEntries M (g (.inl k)) (g i) (g (.inl j)) := by
  ext i j
  simp only [← matrixMutation_inl, Cluster.matrixMutation, Matrix.of_apply,
    Cluster.Quiv.mutateEntries, Cluster.Quiv.absInt, Int.natCast_natAbs, hg.eq_iff,
    Sum.inl.injEq]

/-- `Cluster.Quiv.mutateRows`, the mutation of a square matrix given by the list of its rows, is
the official `Cluster.matrixMutation` of that matrix. -/
theorem mutateRows_eq (n : ℕ) (M : List (List ℤ)) (k : Fin n) :
    Cluster.Quiv.ofRows n (Cluster.Quiv.mutateRows n M k) =
      Cluster.matrixMutation id (Cluster.Quiv.ofRows n M) k :=
  Cluster.Quiv.ofRows_mutateRows n M k

/-- `Cluster.Quiv.mutateRows` agrees with the official `Matrix.mutate`: number the exchangeable and
the frozen indices by distinct rows of the square matrix; then the mutated exchange matrix is the
corresponding part of the matrix with the mutated rows. -/
theorem mutate_mutateRows {n : ℕ} {g : I ⊕ I' → Fin n} (hg : Function.Injective g)
    (M : List (List ℤ)) (k : I) :
    Matrix.mutate ((Cluster.Quiv.ofRows n M).submatrix g (g ∘ Sum.inl)) k =
      (Cluster.Quiv.ofRows n (Cluster.Quiv.mutateRows n M (g (.inl k)))).submatrix g
        (g ∘ Sum.inl) := by
  rw [mutateRows_eq]
  ext i j
  simp only [← matrixMutation_inl, Cluster.matrixMutation, Matrix.of_apply, Matrix.submatrix_apply,
    Function.comp_apply, id, hg.eq_iff, Sum.inl.injEq]

end Published2.Links.ExchangeMatrix
