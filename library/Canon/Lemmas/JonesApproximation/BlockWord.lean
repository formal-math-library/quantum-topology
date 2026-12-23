import Canon.Lemmas.JonesApproximation.BaseWords
import Canon.Lemmas.JonesApproximation.EncodedWord
import Canon.Lemmas.JonesApproximation.InputGates
import Canon.Lemmas.JonesApproximation.Margin
import Canon.Lemmas.UnitaryApprox.ApproxBridge
import Canon.Lemmas.UnitaryApprox.ApproxComputable
import Canon.Lemmas.UnitaryApprox.Compile

/-!
# Block words of gates computed in polynomial time

For `k ≥ 5`, `k ≠ 6`, the matrices of the braid generators on the `4 (j + 2)` strands of a block
of `j + 2` qubits, in the path model at the `4 k`-th root of unity, generate a dense subgroup of
the special unitary group (`JonesApproximation.mem_closure_range_wordMatrix_singleton`), their
determinants are roots of unity and their entries are algebraic numbers. So the machine of
`UnitaryApprox.exists_polyTime_word` finds, in time polynomial in `m`, a braid word whose matrix
is within `1 / m` of the special unitary matrix `Uhat g` that acts by a gate `g` on the encoded
qubits (`JonesApproximation.exists_polyTime_blockWord`), when the entries of `g` are
approximated in polynomial time.

The file gives this for a family of gates (`JonesApproximation.exists_polyTime_blockWords`), for
a family with efficiently computable entries extended by the gate that exchanges the two basis
states of a qubit (`JonesApproximation.isApproxComputable_snoc_notGate`), and for the phase gate
of the margin (`JonesApproximation.isApproxComputable_marginPhase`,
`JonesApproximation.exists_polyTime_blockWord_phaseGate`).
-/

namespace JonesApproximation

open JonesRep Matrix UnitaryApprox Complexity

/-- The matrix of the inverse letter is the conjugate transpose of the matrix of the letter. -/
theorem wordMatrix_singleton_not {r n ℓ : ℕ} (a : Fin (n - 1) × Bool) :
    wordMatrix r n ℓ [(a.1, !a.2)] = star (wordMatrix r n ℓ [a]) := by
  obtain ⟨i, b⟩ := a
  cases b
  · rw [Bool.not_false, wordMatrix_singleton_true, wordMatrix_singleton_false, star_star]
  · rw [Bool.not_true, wordMatrix_singleton_true, wordMatrix_singleton_false]

/-- The entries of the matrix of a letter of a braid word in the path model are approximated in
polynomial time. -/
theorem isApproxComputable_wordMatrix_singleton {r n ℓ : ℕ} (a : Fin (n - 1) × Bool)
    (P P' : Path r n ℓ) : IsApproxComputable (wordMatrix r n ℓ [a] P P') := by
  obtain ⟨i, b⟩ := a
  cases b
  · rw [wordMatrix_singleton_false]
    exact isApproxComputable_star_braidMatrix i P P'
  · rw [wordMatrix_singleton_true]
    exact isApproxComputable_braidMatrix i P P'

/-- **Block words in polynomial time.** Let `k ≥ 5`, `k ≠ 6`, and let `g` be a unitary matrix on
`j` qubits whose entries are approximated in polynomial time. Then some function computed in
time polynomial in `m`, given in unary, sends `m ≥ 1` to a braid word on the `4 (j + 2)` strands
of a block of `j + 2` qubits whose matrix in the path model is within `1 / m` of the special
unitary matrix `Uhat g`, in the Frobenius distance. -/
theorem exists_polyTime_blockWord {k : ℕ} (h5 : 5 ≤ k) (h6 : k ≠ 6) {j : ℕ}
    (g : Matrix (Fin j → Bool) (Fin j → Bool) ℂ) (hg : g ∈ Matrix.unitaryGroup (Fin j → Bool) ℂ)
    (hgc : ∀ a b, IsApproxComputable (g a b)) :
    ∃ comp : ℕ → List (Fin (4 * (j + 2) - 1) × Bool),
      PolyTime (fun l : List Unit => comp l.length) ∧
        ∀ m : ℕ, 1 ≤ m → ∑ P, ∑ P', Complex.normSq
          ((wordMatrix k (4 * (j + 2)) 1 (comp m) - Uhat (r := k) (by omega) g) P P') ≤
            1 / (m : ℝ) ^ 2 := by
  have hk4 : 4 ≤ k := by omega
  have := nontrivial_path_block hk4 j
  obtain ⟨comp, hcomp, hclose⟩ := exists_polyTime_word
    (fun a : Fin (4 * (j + 2) - 1) × Bool => wordMatrix k (4 * (j + 2)) 1 [a])
    (fun a => wordMatrix_mem_unitaryGroup [a]) (fun a => (a.1, !a.2))
    (fun a => wordMatrix_singleton_not a) (N := 4 * k) (by omega) det_wordMatrix_singleton_pow
    (fun U hU => mem_closure_range_wordMatrix_singleton h5 h6 (fun _ => by omega) 1 hU)
    (fun a P P' => isApproxComputable_wordMatrix_singleton a P P')
    (Uhat_mem_specialUnitaryGroup hk4 hg)
    (fun P P' => Uhat_apply_induction hk4 g isApproxComputable_zero isApproxComputable_one hgc
      (fun x y => (hgc x y).star) P P')
  refine ⟨comp, hcomp, fun m hm => ?_⟩
  rw [wordMatrix_eq_prod]
  exact hclose m hm

/-- The entries of the matrix that exchanges the two basis states of a qubit are approximated in
polynomial time. -/
theorem isApproxComputable_notMatrix (a b : Fin 1 → Bool) :
    IsApproxComputable (notMatrix a b) := by
  rw [notMatrix_apply]
  split_ifs
  · exact isApproxComputable_one
  · exact isApproxComputable_zero

/-- The entries of the gates of a family with efficiently computable entries, extended by the
gate that exchanges the two basis states of a qubit, are approximated in polynomial time. -/
theorem isApproxComputable_snoc_notGate {K : ℕ} (G : Fin K → Quantum.Gate)
    (hE : ∀ i a b, Complexity.IsEfficientlyComputable ((G i).2.1 a b)) (i : Fin (K + 1))
    (a b : Fin (Fin.snoc (α := fun _ => Quantum.Gate) G notGate i).1 → Bool) :
    IsApproxComputable ((Fin.snoc (α := fun _ => Quantum.Gate) G notGate i).2.1 a b) := by
  revert a b
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact isApproxComputable_notMatrix
  | cast i =>
    rw [Fin.snoc_castSucc]
    exact fun a b => IsApproxComputable.of_isEfficientlyComputable (hE i a b)

/-- **Block words of a family of gates in polynomial time.** Let `k ≥ 5`, `k ≠ 6`, and let `G`
be a family of gates whose entries are approximated in polynomial time. Then for every gate of
the family some function computed in time polynomial in `m`, given in unary, sends `m ≥ 1` to a
braid word on the strands of a block whose matrix in the path model is within `1 / m` of the
matrix `Uhat` of the gate, in the Frobenius distance. -/
theorem exists_polyTime_blockWords {k : ℕ} (h5 : 5 ≤ k) (h6 : k ≠ 6) {ι : Type}
    (G : ι → Quantum.Gate) (hG : ∀ i a b, IsApproxComputable ((G i).2.1 a b)) :
    ∃ comp : ∀ i, ℕ → List (Fin (4 * ((G i).1 + 2) - 1) × Bool),
      (∀ i, PolyTime fun l : List Unit => comp i l.length) ∧
        ∀ i (m : ℕ), 1 ≤ m → ∑ P, ∑ P', Complex.normSq
          ((wordMatrix k (4 * ((G i).1 + 2)) 1 (comp i m) -
            Uhat (r := k) (by omega) (G i).2.1) P P') ≤ 1 / (m : ℝ) ^ 2 := by
  choose comp hcomp hclose using fun i =>
    exists_polyTime_blockWord h5 h6 (G i).2.1 (G i).2.2 (hG i)
  exact ⟨comp, hcomp, hclose⟩

/-- The phase `marginPhase k` is approximated in polynomial time: its real and imaginary parts
are rational. -/
theorem isApproxComputable_marginPhase (k : ℕ) : IsApproxComputable (marginPhase k) := by
  rw [marginPhase_eq_ratCast]
  exact (isApproxComputable_ratCast _).add (isApproxComputable_ratCast _).mul_I

/-- Block words in polynomial time for the gate `diag(1, z)`, for a number `z` of absolute value
one that is approximated in polynomial time. -/
theorem exists_polyTime_blockWord_phaseGate {k : ℕ} (h5 : 5 ≤ k) (h6 : k ≠ 6) {z : ℂ}
    (hz : ‖z‖ = 1) (hzc : IsApproxComputable z) :
    ∃ comp : ℕ → List (Fin (4 * (1 + 2) - 1) × Bool),
      PolyTime (fun l : List Unit => comp l.length) ∧
        ∀ m : ℕ, 1 ≤ m → ∑ P, ∑ P', Complex.normSq
          ((wordMatrix k (4 * (1 + 2)) 1 (comp m) - Uhat (r := k) (by omega) (phaseGate z)) P P') ≤
            1 / (m : ℝ) ^ 2 := by
  refine exists_polyTime_blockWord h5 h6 (phaseGate z) (phaseGate_mem_unitaryGroup hz)
    fun a b => ?_
  unfold phaseGate
  rw [Matrix.diagonal_apply]
  split_ifs
  · exact hzc
  · exact isApproxComputable_one
  · exact isApproxComputable_zero

end JonesApproximation
