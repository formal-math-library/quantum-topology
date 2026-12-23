import Canon.Lemmas.JonesApproximation.EncodedWord
import Canon.Lemmas.JonesApproximation.PlatFormula.StateSum

/-!
# The plat matrix element of an encoded circuit

The zigzag walk `1, 2, 1, 2, …, 1` of `4 Q` steps, at which the plat formula evaluates the
matrix of a braid word, is the code walk of the basis state `|0 … 0⟩` of `Q` qubits.  Hence, for
a word `W` on `2 (2 Q)` strands whose letters are those of the query word `P⁻¹ L P` of an
encoded computation, the diagonal entry of the matrix of `W` at the zigzag walk is within
`(2 T + 1) ε` of `(1 - p) + z p`, where `p` is the probability that the circuit, applied to
`|0 … 0⟩`, gives `1` on the first qubit; its conjugate, the number that enters the plat formula,
is within the same distance of `(1 - p) + z̄ p`.

* `JonesApproximation.vertex_zigzag_eq_vertex_codeWalk`: the two walks have the same vertices.
* `JonesApproximation.norm_wordMatrix_zigzag_sub_le`: the estimate for the matrix of the word.
* `JonesApproximation.norm_star_wordMatrix_zigzag_sub_le`: the estimate for the conjugate.
-/

namespace JonesApproximation

open Matrix JonesRep

/-- The zigzag walk of `2 (2 Q)` steps has the vertices of the code walk of the bit string of
`Q` zeros. -/
theorem vertex_zigzag_eq_vertex_codeWalk {r : ℕ} (hr : 4 ≤ r) (Q j : ℕ) :
    (zigzag r (2 * Q) (by omega)).vertex j =
      (codeWalk hr (fun _ : Fin Q => false)).vertex j := by
  by_cases hj : j ≤ 4 * Q
  · rw [zigzag_vertex _ _ _ (by omega), vertex_codeWalk hr _ hj]
    unfold zigzagVertex codeVertex
    split_ifs <;> first | rfl | omega | simp_all
  · unfold Path.vertex
    rw [dif_neg (by omega), dif_neg (by omega)]

section Zigzag

variable {r Q : ℕ} (hr : 4 ≤ r) {ι : Type*} (G : ι → Quantum.Gate)

/-- The amplitude of an encoded computation at the zigzag walk.  On `Q ≥ 3` qubits, let the
block words `bw i` of the gates and the block word `lw` of the gate `diag(1, z)` be at Frobenius
distance at most `ε` from the matrices `Uhat`, and let `c` be a circuit all of whose blocks fit.
Let `W` be a word on `2 (2 Q)` strands whose letters, written as numbers, are those of
`queryWordNat`.  Then the diagonal entry of the matrix of `W` at the zigzag walk differs from
`(1 - p) + z p` by at most `(2 T + 1) ε`, where `T` is the number of steps and `p` the
probability that a measurement of the circuit applied to the basis state of `Q` zeros finds the
first qubit in the state `1`. -/
theorem norm_wordMatrix_zigzag_sub_le (hQ : 0 + (1 + 2) ≤ Q) (c : List (ι × ℕ))
    (hfit : ∀ s ∈ c, s.2 + ((G s.1).1 + 2) ≤ Q)
    (bw : ∀ i, List (Fin (4 * ((G i).1 + 2) - 1) × Bool))
    (lw : List (Fin (4 * (1 + 2) - 1) × Bool)) (z : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hbw : ∀ i, ∑ a, ∑ b, Complex.normSq
      ((wordMatrix r (4 * ((G i).1 + 2)) 1 (bw i) - Uhat hr (G i).2.1) a b) ≤ ε ^ 2)
    (hlw : ∑ a, ∑ b, Complex.normSq
      ((wordMatrix r (4 * (1 + 2)) 1 lw - Uhat hr (phaseGate z)) a b) ≤ ε ^ 2)
    (W : List (Fin (2 * (2 * Q) - 1) × Bool))
    (hW : natWord W = queryWordNat (fun i => natWord (bw i)) (natWord lw) c) :
    ‖wordMatrix r (2 * (2 * Q)) 1 W (zigzag r (2 * Q) (by omega))
          (zigzag r (2 * Q) (by omega)) -
        ((1 - (Quantum.measureProb (Quantum.circuitMatrix G Q c) (fun _ => false)
            {y | y ⟨0, by omega⟩ = true} : ℂ)) +
          z * (Quantum.measureProb (Quantum.circuitMatrix G Q c) (fun _ => false)
            {y | y ⟨0, by omega⟩ = true} : ℂ))‖ ≤
      (2 * c.length + 1) * ε :=
  norm_wordMatrix_queryWordNat_sub_le_of_vertex hr G hQ c hfit bw lw z hε hbw hlw
    (N := 2 * (2 * Q)) (by omega) W hW (fun _ => false) (zigzag r (2 * Q) (by omega))
    (vertex_zigzag_eq_vertex_codeWalk hr Q)

/-- The conjugate amplitude of an encoded computation at the zigzag walk, the number in the
plat formula.  Under the hypotheses of `norm_wordMatrix_zigzag_sub_le`, the conjugate of the
diagonal entry of the matrix of `W` at the zigzag walk differs from `(1 - p) + z̄ p` by at most
`(2 T + 1) ε`. -/
theorem norm_star_wordMatrix_zigzag_sub_le (hQ : 0 + (1 + 2) ≤ Q) (c : List (ι × ℕ))
    (hfit : ∀ s ∈ c, s.2 + ((G s.1).1 + 2) ≤ Q)
    (bw : ∀ i, List (Fin (4 * ((G i).1 + 2) - 1) × Bool))
    (lw : List (Fin (4 * (1 + 2) - 1) × Bool)) (z : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hbw : ∀ i, ∑ a, ∑ b, Complex.normSq
      ((wordMatrix r (4 * ((G i).1 + 2)) 1 (bw i) - Uhat hr (G i).2.1) a b) ≤ ε ^ 2)
    (hlw : ∑ a, ∑ b, Complex.normSq
      ((wordMatrix r (4 * (1 + 2)) 1 lw - Uhat hr (phaseGate z)) a b) ≤ ε ^ 2)
    (W : List (Fin (2 * (2 * Q) - 1) × Bool))
    (hW : natWord W = queryWordNat (fun i => natWord (bw i)) (natWord lw) c) :
    ‖star (wordMatrix r (2 * (2 * Q)) 1 W (zigzag r (2 * Q) (by omega))
          (zigzag r (2 * Q) (by omega))) -
        ((1 - (Quantum.measureProb (Quantum.circuitMatrix G Q c) (fun _ => false)
            {y | y ⟨0, by omega⟩ = true} : ℂ)) +
          (starRingEnd ℂ) z * (Quantum.measureProb (Quantum.circuitMatrix G Q c)
            (fun _ => false) {y | y ⟨0, by omega⟩ = true} : ℂ))‖ ≤
      (2 * c.length + 1) * ε := by
  have h := norm_wordMatrix_zigzag_sub_le hr G hQ c hfit bw lw z hε hbw hlw W hW
  rw [← norm_star] at h
  refine le_of_eq_of_le (congrArg norm ?_) h
  rw [star_sub, star_add, star_sub, star_mul', star_one]
  simp only [Complex.star_def, Complex.conj_ofReal]

end Zigzag

end JonesApproximation
