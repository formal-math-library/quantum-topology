import Canon.Lemmas.JonesApproximation.EncodedCircuit
import Canon.Lemmas.JonesApproximation.QubitCode
import Canon.Lemmas.JonesApproximation.QueryWord

/-!
# The braid word of an encoded circuit

A circuit on `Q` qubits is encoded in the path model on `4 Q` strands: the qubits are the code
walks of `Canon.Lemmas.JonesApproximation.QubitCode`, and a gate on `k` qubits at the position
`p` is replaced by a block word on the `4 (k + 2)` strands from `4 p` on, whose matrix is close
to the special unitary matrix `Uhat` of the gate.

* `JonesApproximation.circuitWord`: the braid word `P` of a circuit, from block words of its
  gates.
* `JonesApproximation.codeClose_circuitWord`: the matrix of `P` encodes the circuit up to the
  number of steps times the error of the block words.
* `JonesApproximation.natWord_circuitWord`: the letters of `P`, written as numbers, are those of
  `JonesApproximation.stepsWordNat`.
* `JonesApproximation.norm_wordMatrix_queryWordNat_sub_le_of_vertex`: for a word whose letters
  are those of `JonesApproximation.queryWordNat`, the word `P⁻¹ L P` with `L` a block word for
  the gate `diag(1, z)` on the first qubit, the diagonal entry of its matrix at a walk with the
  vertices of the code walk of a basis state `x` is within `(2 T + 1) ε` of `(1 - p) + z p`, with
  `T` the number of steps and `p` the probability that the circuit, applied to `x`, gives `1` on
  the first qubit.
-/

namespace JonesApproximation

open Matrix JonesRep

/-- The gate `diag(1, z)` is unitary when `z` has absolute value one. -/
theorem phaseGate_mem_unitaryGroup {z : ℂ} (hz : ‖z‖ = 1) :
    phaseGate z ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, phaseGate, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext a
  by_cases h : a 0 = true
  · simp [h, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  · simp [h]

/-! ### The encoded word with typed letters -/

/-- The braid word of one step `(i, p)` of a circuit on `Q` qubits, encoded on `4 Q` strands:
the block word of the gate `G i`, on `4 (k + 2)` strands for a gate on `k` qubits, moved to the
strands from `4 p` on; the empty word if the block does not fit. -/
def stepWord {ι : Type*} (G : ι → Quantum.Gate) (Q : ℕ)
    (bw : ∀ i, List (Fin (4 * ((G i).1 + 2) - 1) × Bool)) (s : ι × ℕ) :
    List (Fin (4 * Q - 1) × Bool) :=
  if h : s.2 + ((G s.1).1 + 2) ≤ Q then
    shiftWord (s := 4 * s.2) (m := 4 * ((G s.1).1 + 2)) (N := 4 * Q) (by omega) (bw s.1)
  else []

/-- The braid word of a circuit on `Q` qubits, encoded on `4 Q` strands: the words of its steps,
the word of the last step first, so that the matrix of the word is the product of the matrices
of the steps in the order of `Quantum.circuitMatrix`. -/
def circuitWord {ι : Type*} (G : ι → Quantum.Gate) (Q : ℕ)
    (bw : ∀ i, List (Fin (4 * ((G i).1 + 2) - 1) × Bool)) :
    List (ι × ℕ) → List (Fin (4 * Q - 1) × Bool)
  | [] => []
  | s :: c => circuitWord G Q bw c ++ stepWord G Q bw s

/-- The letters of the encoded word of a circuit all of whose blocks fit, written as numbers,
are those of `stepsWordNat`. -/
theorem natWord_circuitWord {ι : Type*} (G : ι → Quantum.Gate) (Q : ℕ)
    (bw : ∀ i, List (Fin (4 * ((G i).1 + 2) - 1) × Bool)) (c : List (ι × ℕ))
    (hfit : ∀ s ∈ c, s.2 + ((G s.1).1 + 2) ≤ Q) :
    natWord (circuitWord G Q bw c) = stepsWordNat (fun i => natWord (bw i)) c := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    rw [circuitWord, stepsWordNat_cons, natWord_append,
      ih fun t ht => hfit t (List.mem_cons_of_mem _ ht), stepWord,
      dif_pos (hfit s List.mem_cons_self), natWord_shiftWord]

/-! ### Encoded circuits on code walks -/

section Code

variable {r Q : ℕ} (hr : 4 ≤ r)

/-- The extension by zero of a vector along the code walks is its code vector. -/
theorem codeMatrix_codeWalk_mulVec (v : (Fin Q → Bool) → ℂ) :
    codeMatrix (codeWalk hr) *ᵥ v = codeVec hr v := by
  funext P
  rw [codeVec_eq_sum, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [codeMatrix_apply]
  by_cases h : P = codeWalk hr b
  · rw [if_pos h, if_pos h.symm, one_mul]
  · rw [if_neg h, if_neg (Ne.symm h), zero_mul]

/-- One encoded gate: if the matrix of a block word `w` on the `4 (j + 2)` strands of a block of
`j + 2` qubits is at Frobenius distance at most `ε` from `Uhat hr g`, then the matrix of `w`
moved to the strands of the qubits `p, …, p + j + 1` encodes the gate `g` placed on the qubits
`p, …, p + j - 1` up to `ε`, along the code walks. -/
theorem codeClose_shiftWord_placeGate {j p : ℕ} (hp : p + (j + 2) ≤ Q)
    (hsm : 4 * p + 4 * (j + 2) ≤ 4 * Q) (g : Matrix (Fin j → Bool) (Fin j → Bool) ℂ)
    (w : List (Fin (4 * (j + 2) - 1) × Bool)) {ε : ℝ} (hε : 0 ≤ ε)
    (hw : ∑ a, ∑ b, Complex.normSq ((wordMatrix r (4 * (j + 2)) 1 w - Uhat hr g) a b) ≤ ε ^ 2) :
    CodeClose (codeWalk hr) ε (wordMatrix r (4 * Q) 1 (shiftWord hsm w))
      (Quantum.placeGate g Q p (by omega)) := by
  refine codeClose_of_sum_normSq_le hε fun c => ?_
  rw [codeMatrix_codeWalk_mulVec, codeMatrix_codeWalk_mulVec]
  exact (sum_normSq_wordMatrix_shiftWord_mulVec_codeVec_sub_le hr hp hsm g w c).trans
    (mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))

variable {ι : Type*} (G : ι → Quantum.Gate)

/-- Each step of a circuit is a unitary matrix. -/
theorem stepMatrix_mem_unitaryGroup (n : ℕ) (s : ι × ℕ) :
    Quantum.stepMatrix G n s ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  unfold Quantum.stepMatrix
  split_ifs with h
  · exact placeGate_mem_unitaryGroup (G s.1).2.2 h
  · exact one_mem _

/-- Every circuit is a unitary matrix. -/
theorem circuitMatrix_mem_unitaryGroup (n : ℕ) (c : List (ι × ℕ)) :
    Quantum.circuitMatrix G n c ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  induction c with
  | nil => exact one_mem _
  | cons s c ih => exact mul_mem ih (stepMatrix_mem_unitaryGroup G n s)

/-- One encoded step: the matrix of the word of a step whose block fits encodes the matrix of
the step up to `ε`, when the block words of the gates are at Frobenius distance at most `ε` from
the matrices `Uhat`. -/
theorem codeClose_stepWord (bw : ∀ i, List (Fin (4 * ((G i).1 + 2) - 1) × Bool)) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hbw : ∀ i, ∑ a, ∑ b, Complex.normSq
      ((wordMatrix r (4 * ((G i).1 + 2)) 1 (bw i) - Uhat hr (G i).2.1) a b) ≤ ε ^ 2)
    (s : ι × ℕ) (hs : s.2 + ((G s.1).1 + 2) ≤ Q) :
    CodeClose (codeWalk hr) ε (wordMatrix r (4 * Q) 1 (stepWord G Q bw s))
      (Quantum.stepMatrix G Q s) := by
  rw [stepWord, dif_pos hs, Quantum.stepMatrix, dif_pos (by omega)]
  exact codeClose_shiftWord_placeGate hr hs _ (G s.1).2.1 (bw s.1) hε (hbw s.1)

/-- The encoded circuit: the matrix of the word of a circuit all of whose blocks fit encodes the
matrix of the circuit up to the number of steps times `ε`, when the block words of the gates are
at Frobenius distance at most `ε` from the matrices `Uhat`. -/
theorem codeClose_circuitWord (bw : ∀ i, List (Fin (4 * ((G i).1 + 2) - 1) × Bool)) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hbw : ∀ i, ∑ a, ∑ b, Complex.normSq
      ((wordMatrix r (4 * ((G i).1 + 2)) 1 (bw i) - Uhat hr (G i).2.1) a b) ≤ ε ^ 2)
    (c : List (ι × ℕ)) (hfit : ∀ s ∈ c, s.2 + ((G s.1).1 + 2) ≤ Q) :
    CodeClose (codeWalk hr) (c.length * ε) (wordMatrix r (4 * Q) 1 (circuitWord G Q bw c))
      (Quantum.circuitMatrix G Q c) := by
  induction c with
  | nil =>
    rw [circuitWord, wordMatrix_nil, Quantum.circuitMatrix, List.length_nil, Nat.cast_zero,
      zero_mul]
    exact codeClose_one _
  | cons s c ih =>
    rw [circuitWord, wordMatrix_append, Quantum.circuitMatrix]
    have h1 := CodeClose.mul (wordMatrix_mem_unitaryGroup _) (stepMatrix_mem_unitaryGroup G Q s)
      (ih fun t ht => hfit t (List.mem_cons_of_mem _ ht))
      (codeClose_stepWord hr G bw hε hbw s (hfit s List.mem_cons_self))
    have h2 : ((s :: c).length : ℝ) * ε = (c.length : ℝ) * ε + ε := by
      rw [List.length_cons]
      push_cast
      ring
    rw [h2]
    exact h1

/-- The amplitude of an encoded computation, for typed words.  On `Q ≥ 3` qubits, let the block
words `bw i` of the gates and the block word `lw` of the gate `diag(1, z)` be at Frobenius
distance at most `ε` from the matrices `Uhat`, and let `P` be the word of a circuit `c` all of
whose blocks fit.  Then the diagonal entry of the matrix of the word `P⁻¹ L P`, with `L` the
word `lw` on the first strands, at the code walk of a bit string `x` differs from
`(1 - p) + z p` by at most `(2 T + 1) ε`, where `T` is the number of steps and `p` the
probability that a measurement of the circuit applied to `x` finds the first qubit in the state
`1`. -/
theorem norm_wordMatrix_circuitWord_sub_le (hQ : 0 + (1 + 2) ≤ Q) (c : List (ι × ℕ))
    (hfit : ∀ s ∈ c, s.2 + ((G s.1).1 + 2) ≤ Q)
    (bw : ∀ i, List (Fin (4 * ((G i).1 + 2) - 1) × Bool))
    (lw : List (Fin (4 * (1 + 2) - 1) × Bool)) (z : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hbw : ∀ i, ∑ a, ∑ b, Complex.normSq
      ((wordMatrix r (4 * ((G i).1 + 2)) 1 (bw i) - Uhat hr (G i).2.1) a b) ≤ ε ^ 2)
    (hlw : ∑ a, ∑ b, Complex.normSq
      ((wordMatrix r (4 * (1 + 2)) 1 lw - Uhat hr (phaseGate z)) a b) ≤ ε ^ 2)
    (x : Fin Q → Bool) :
    ‖wordMatrix r (4 * Q) 1
          (FreeGroup.invRev (circuitWord G Q bw c) ++
            (shiftWord (s := 0) (m := 4 * (1 + 2)) (N := 4 * Q) (by omega) lw ++
              circuitWord G Q bw c)) (codeWalk hr x) (codeWalk hr x) -
        ((1 - (Quantum.measureProb (Quantum.circuitMatrix G Q c) x
            {y | y ⟨0, by omega⟩ = true} : ℂ)) +
          z * (Quantum.measureProb (Quantum.circuitMatrix G Q c) x
            {y | y ⟨0, by omega⟩ = true} : ℂ))‖ ≤
      (2 * c.length + 1) * ε := by
  have hU := circuitMatrix_mem_unitaryGroup G Q c
  rw [wordMatrix_append, wordMatrix_append, wordMatrix_invRev, star_eq_conjTranspose,
    ← Matrix.mul_assoc, ← conjTranspose_mul_phase_mul_apply_self (by omega : 0 + 1 ≤ Q) hU z x]
  have h1 := codeClose_circuitWord hr G bw hε hbw c hfit
  have h2 : CodeClose (codeWalk hr) ε
      (wordMatrix r (4 * Q) 1
        (shiftWord (s := 4 * 0) (m := 4 * (1 + 2)) (N := 4 * Q) (by omega) lw))
      (Quantum.placeGate (phaseGate z) Q 0 (by omega)) :=
    codeClose_shiftWord_placeGate hr hQ _ (phaseGate z) lw hε hlw
  have h3 := CodeClose.norm_amplitude_sub_le (codeWalk_injective hr)
    (wordMatrix_mem_unitaryGroup _) (wordMatrix_mem_unitaryGroup _) hU h1 h2 x
  have h4 : 2 * ((c.length : ℝ) * ε) + ε = (2 * c.length + 1) * ε := by ring
  rw [← h4]
  exact h3

/-- The amplitude of an encoded computation, for a word given by its letters written as numbers,
on any number `N = 4 Q` of strands and at a walk given by its vertices.  On `Q ≥ 3` qubits, let
the block words `bw i` of the gates and the block word `lw` of the gate `diag(1, z)` be at
Frobenius distance at most `ε` from the matrices `Uhat`, and let `c` be a circuit all of whose
blocks fit.  Let `W` be a word on `N` strands whose letters are those of `queryWordNat`, and
`P` a walk with the vertices of the code walk of a bit string `x`.  Then the diagonal entry of
the matrix of `W` at `P` differs from `(1 - p) + z p` by at most `(2 T + 1) ε`, where `T` is the
number of steps and `p` the probability that a measurement of the circuit applied to `x` finds
the first qubit in the state `1`. -/
theorem norm_wordMatrix_queryWordNat_sub_le_of_vertex (hQ : 0 + (1 + 2) ≤ Q) (c : List (ι × ℕ))
    (hfit : ∀ s ∈ c, s.2 + ((G s.1).1 + 2) ≤ Q)
    (bw : ∀ i, List (Fin (4 * ((G i).1 + 2) - 1) × Bool))
    (lw : List (Fin (4 * (1 + 2) - 1) × Bool)) (z : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hbw : ∀ i, ∑ a, ∑ b, Complex.normSq
      ((wordMatrix r (4 * ((G i).1 + 2)) 1 (bw i) - Uhat hr (G i).2.1) a b) ≤ ε ^ 2)
    (hlw : ∑ a, ∑ b, Complex.normSq
      ((wordMatrix r (4 * (1 + 2)) 1 lw - Uhat hr (phaseGate z)) a b) ≤ ε ^ 2)
    {N : ℕ} (hN : N = 4 * Q) (W : List (Fin (N - 1) × Bool))
    (hW : natWord W = queryWordNat (fun i => natWord (bw i)) (natWord lw) c)
    (x : Fin Q → Bool) (P : Path r N 1) (hP : ∀ j, P.vertex j = (codeWalk hr x).vertex j) :
    ‖wordMatrix r N 1 W P P -
        ((1 - (Quantum.measureProb (Quantum.circuitMatrix G Q c) x
            {y | y ⟨0, by omega⟩ = true} : ℂ)) +
          z * (Quantum.measureProb (Quantum.circuitMatrix G Q c) x
            {y | y ⟨0, by omega⟩ = true} : ℂ))‖ ≤
      (2 * c.length + 1) * ε := by
  subst hN
  have hPx : P = codeWalk hr x := by
    apply Subtype.ext
    funext j
    apply Fin.ext
    have hj := hP j
    rwa [P.vertex_eq j.2, (codeWalk hr x).vertex_eq j.2] at hj
  have hw : W = FreeGroup.invRev (circuitWord G Q bw c) ++
      (shiftWord (s := 0) (m := 4 * (1 + 2)) (N := 4 * Q) (by omega) lw ++
        circuitWord G Q bw c) := by
    refine natWord_injective (hW.trans ?_)
    rw [natWord_append, natWord_append, natWord_invRev, natWord_circuitWord G Q bw c hfit,
      natWord_shiftWord, queryWordNat]
    congr 2
    unfold shiftNat
    symm
    refine (List.map_congr_left fun a _ => ?_).trans (List.map_id _)
    rw [zero_add]
    rfl
  rw [hPx, hw]
  exact norm_wordMatrix_circuitWord_sub_le hr G hQ c hfit bw lw z hε hbw hlw x

end Code

end JonesApproximation
