import Canon.Published.RootSystem.EulerForm
import Canon.Lemmas.RootSystem.SmallRank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The Euler conditions in coordinates

Decidable forms of the parts of the Euler conditions on c-vectors: the values of the Euler form, the
linear independence of the columns of a square matrix, and the absence of cycles. A Cartan datum of
rank four serves as an example of indefinite type.
-/

namespace Published.Cluster

open QuantumGroup CartanDatum RootSystem

/-- The Euler form in coordinates. -/
theorem eulerForm_apply {n : ℕ} (A : CartanDatum (Fin n)) (x y : Fin n → ℤ) :
    eulerForm A x y = ∑ i, ∑ j, x i * eulerMatrix A i j * y j :=
  Matrix.toBilin'_apply _ _ _

/-- The columns of a square integer matrix are linearly independent when its determinant is not
zero. -/
theorem linearIndependent_col_iff {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) :
    LinearIndependent ℤ C.col ↔ C.det ≠ 0 := by
  refine ⟨fun h h0 => ?_, Matrix.linearIndependent_cols_of_det_ne_zero⟩
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hv (Matrix.mulVec_injective_iff.2 h (hv0.trans (Matrix.mulVec_zero C).symm))

/-- A relation on two points without loops has a cycle only if it relates them both ways. -/
theorem not_transGen_two {r : Fin 2 → Fin 2 → Prop} (h : ∀ i, ¬ r i i) (h' : ¬ (r 0 1 ∧ r 1 0))
    (i : Fin 2) : ¬ Relation.TransGen r i i := by
  intro hi
  rcases not_and_or.1 h' with h' | h'
  · refine lt_irrefl i (Relation.transGen_minimal (r' := (· > ·)) (fun j l hjl => ?_) i i hi)
    fin_cases j <;> fin_cases l
    exacts [absurd hjl (h 0), absurd hjl h', by decide, absurd hjl (h 1)]
  · refine lt_irrefl i (Relation.transGen_minimal (r' := (· < ·)) (fun j l hjl => ?_) i i hi)
    fin_cases j <;> fin_cases l
    exacts [absurd hjl (h 0), by decide, absurd hjl h', absurd hjl (h 1)]

/-- The symmetric Cartan datum of a star with three arms, one of them a double edge. Its type is
indefinite. -/
def star : CartanDatum (Fin 4) :=
  ofSymm !![2, -1, -1, -2; -1, 2, 0, 0; -1, 0, 2, 0; -2, 0, 0, 2] (by decide)
    (fun i j h => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide)
    (by decide)

end Published.Cluster
