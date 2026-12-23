import Canon.Lemmas.Quantum.Register.Standard
import Canon.Quantum.Circuit
import Canon.Quantum.Pauli

/-!
# The matrix `diag(1, -1)` on a qubit and the official Pauli operator `σᶻ`

The official Pauli operator `Quantum.pauliZ e` acts on a register whose basis states are the bit
strings with values in `ZMod 2`. The proofs use the matrix `Quantum.Register.zMat` on the bit
strings of one qubit with values in `Bool`, and place it on a qubit of a register. With `false` read
as `0` and `true` as `1`, the two operators agree on every qubit of every register.

## Main results

* `Published2.Links.PauliZ.toEuclideanCLM_zMat`: a register of one qubit.
* `Published2.Links.PauliZ.toEuclideanCLM_placeGate_zMat`: the qubit `p` of `n` qubits.
-/

open Quantum Quantum.Register

namespace Published2.Links.PauliZ

/-- The bit strings with values in `Bool` and those with values in `ZMod 2`: `false` is `0` and
`true` is `1`. -/
def bits (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm

/-- The sign of a bit, read in `ZMod 2`. -/
theorem sgn_bits_symm {n : ℕ} (x : Fin n → ZMod 2) (e : Fin n) :
    sgn ((bits n).symm x e) = if x e = 0 then 1 else -1 := by
  change sgn (finTwoEquiv (x e)) = _
  generalize x e = b
  fin_cases b
  · exact (if_pos rfl).symm
  · exact (if_neg one_ne_zero).symm

/-- **The matrix `diag(1, -1)` placed on the qubit `p` of `n` qubits is the official operator `σᶻ`
of that qubit**, for all `n` and `p < n`. -/
theorem toEuclideanCLM_placeGate_zMat (n p : ℕ) (h : p + 1 ≤ n) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) ((placeGate zMat n p h).reindex (bits n) (bits n)) =
      pauliZ (⟨p, h⟩ : Fin n) := by
  refine congrArg _ (Matrix.ext fun x y => ?_)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, placeGate, Matrix.of_apply, zMat,
    Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos fun _ _ => rfl, if_pos rfl, if_pos rfl]
    exact sgn_bits_symm x _
  · rw [if_neg hxy]
    split_ifs with h1 h2
    · refine absurd ((bits n).symm.injective (funext fun i => ?_)) hxy
      by_cases hi : (i : ℕ) = p
      · exact (congrArg _ (Fin.ext hi)).trans ((congrFun h2 0).trans (congrArg _ (Fin.ext hi.symm)))
      · exact h1 i (by omega)
    · rfl
    · rfl

/-- **The matrix `diag(1, -1)` on one qubit is the official operator `σᶻ`** of a register of one
qubit. -/
theorem toEuclideanCLM_zMat :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (zMat.reindex (bits 1) (bits 1)) = pauliZ (0 : Fin 1) := by
  refine congrArg _ (Matrix.ext fun x y => ?_)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, zMat, Matrix.diagonal_apply,
    (bits 1).symm.injective.eq_iff, sgn_bits_symm]

end Published2.Links.PauliZ
