import Canon.Lemmas.JonesApproximation.Circuit.Instr
import Canon.Lemmas.Quantum.Wire.Classical
import Canon.Lemmas.Quantum.Wire.Control
import Canon.Lemmas.Quantum.Wire.Route
import Canon.Lemmas.UnitaryApprox.ApproxBridge
import Canon.Lemmas.UnitaryApprox.ApproxComputable

/-!
# The gates of the circuit that evaluates the Jones polynomial of a plat closure

The circuit is written over eight gates of determinant one whose entries are algebraic numbers.
They are built in two layers on the gates `JonesApproximation.innerGate r` that the Hadamard
tests control.

* `JonesApproximation.coreGate r`: the negation, the controlled negation, the Toffoli gate, the
  exchange of two qubits, the Hadamard gate, and the phase `e^{πi/(2r)}` and the two gates of a
  crossing of the path model, each controlled by two qubits.
* `JonesApproximation.algGate r`: the gates of the circuit. Each gate of `coreGate r` except
  the exchange gets one more qubit, the first, which is idle: the gate acts as written when the
  idle qubit holds `0` and by the complex conjugate matrix when it holds `1`, so that its
  determinant is `1`. The exchange gets a third qubit that it does not touch.

## Main statements

* `JonesApproximation.algGate_mem_specialUnitaryGroup`: the gates have determinant `1`.
* `JonesApproximation.isApproxComputable_algGate`: their entries are approximated in polynomial
  time.
* `JonesApproximation.stepMatrix_algGate_three`: a step of the gate `3` at the qubit `p`
  exchanges the wires `p` and `p + 1`.
-/

namespace JonesApproximation

open Quantum Quantum.Wire Complexity.CircuitAcceptance JonesRep UnitaryApprox Matrix

/-- The gates of the circuit before the idle qubit is added: the negation, the controlled
negation, the Toffoli gate, the exchange of two qubits, the Hadamard gate, and the inner gates
`5`, `6`, `7` controlled by two qubits. -/
noncomputable def coreGate (r : ℕ) : Fin 8 → Gate :=
  ![mcxGate 0, mcxGate 1, mcxGate 2, swapGate, hadamardGate, ctrlGate (ctrlGate (innerGate r 5)),
    ctrlGate (ctrlGate (innerGate r 6)), ctrlGate (ctrlGate (innerGate r 7))]

/-- The gate `4` is the Hadamard gate. -/
@[simp] theorem coreGate_four (r : ℕ) : coreGate r 4 = hadamardGate := rfl

/-- The gates `5`, `6`, `7` are the inner gates controlled by two qubits. -/
theorem coreGate_of_le (r : ℕ) {i : Fin 8} (hi : 5 ≤ i) :
    coreGate r i = ctrlGate (ctrlGate (innerGate r i)) := by
  fin_cases i <;> first | rfl | exact absurd hi (by decide)

/-- The exchange of the first two of three qubits; the third qubit is not touched. -/
noncomputable def swapSpareGate : Gate :=
  ⟨3, placeGate (permMatrix swapPerm) 3 0 (by norm_num), by
    rw [Register.placeGate_eq_place, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Register.place_conjTranspose, ← Register.place_mul, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.1 (permMatrix_mem_unitaryGroup swapPerm), Register.place_one]⟩

/-- The eight gates of the circuit: the gates of `coreGate r` with an idle first qubit, except
the gate `3`, which is the exchange of the first two of three qubits. -/
noncomputable def algGate (r : ℕ) : Fin 8 → Gate :=
  ![idleGate (coreGate r 0), idleGate (coreGate r 1), idleGate (coreGate r 2), swapSpareGate,
    idleGate (coreGate r 4), idleGate (coreGate r 5), idleGate (coreGate r 6),
    idleGate (coreGate r 7)]

/-- Every gate of the circuit except the exchange is a gate of `coreGate r` with an idle first
qubit. -/
theorem algGate_of_ne (r : ℕ) {i : Fin 8} (hi : i ≠ 3) : algGate r i = idleGate (coreGate r i) := by
  fin_cases i <;> first | rfl | exact absurd rfl hi

/-! ### The exchange gate -/

/-- The exchange of two qubits, done twice, is the identity. -/
theorem permMatrix_swapPerm_mul_self : permMatrix swapPerm * permMatrix swapPerm = 1 := by
  have h : permMatrix swapPerm = moveMatrix (adjSwap 2 0) := by
    rw [← placeGate_swap 0 (le_refl 2), Register.placeGate_eq_place, Register.place_full]
  rw [h, ← moveMatrix_mul, adjSwap_mul_self, moveMatrix_one]

/-- The exchange of the last two of three qubits reads its first qubit and exchanges the
others in both cases. -/
theorem placeGate_swapPerm_three_one :
    placeGate (permMatrix swapPerm) 3 1 (le_refl 3) =
      fork (permMatrix swapPerm) (permMatrix swapPerm) := by
  ext x y
  rw [fork_apply]
  have hcond : (∀ i : Fin 3, (i : ℕ) < 1 ∨ 1 + 2 ≤ (i : ℕ) → x i = y i) ↔ x 0 = y 0 := by
    constructor
    · intro h
      exact h 0 (Or.inl Nat.zero_lt_one)
    · intro h i hi
      have hi0 : i = 0 := Fin.ext (by have := i.isLt; omega)
      rw [hi0]
      exact h
  have htail : ∀ z : Fin 3 → Bool, (fun j : Fin 2 => z ⟨1 + j, by omega⟩) = Fin.tail z := by
    intro z
    funext j
    unfold Fin.tail
    congr 1
    exact Fin.ext (by simp [Nat.add_comm])
  simp only [placeGate, Matrix.of_apply, hcond, htail, ite_self]

/-- The exchange of the first two of three qubits has determinant `1`. -/
theorem det_placeGate_swapPerm_three_zero (h : 0 + 2 ≤ 3) :
    (placeGate (permMatrix swapPerm) 3 0 h).det = 1 := by
  have h0 : placeGate (permMatrix swapPerm) 3 0 h = moveMatrix (adjSwap 3 0) :=
    placeGate_swap 0 h
  have h1 : moveMatrix (adjSwap 3 1) = fork (permMatrix swapPerm) (permMatrix swapPerm) := by
    rw [← placeGate_swap 1 (le_refl 3), placeGate_swapPerm_three_one]
  have hc : adjSwap 3 0 = (finRotate 3)⁻¹ * adjSwap 3 1 * ((finRotate 3)⁻¹)⁻¹ := by decide
  rw [h0, hc, moveMatrix_mul, moveMatrix_mul, Matrix.det_mul, Matrix.det_mul, h1, det_fork,
    ← Matrix.det_mul (permMatrix swapPerm), permMatrix_swapPerm_mul_self, Matrix.det_one, mul_one,
    ← Matrix.det_mul, moveMatrix_mul_inv, Matrix.det_one]

/-- A step of the exchange gate at the qubit `p` of a register with a qubit `p + 2` moves the
wires by the exchange of `p` and `p + 1`. -/
theorem stepMatrix_algGate_three (r : ℕ) {n p : ℕ} (h : p + 3 ≤ n) :
    stepMatrix (algGate r) n (3, p) = moveMatrix (adjSwap n p) := by
  have key : stepMatrix (algGate r) n (3, p) =
      placeGate (placeGate (permMatrix swapPerm) 3 0 (by norm_num)) n p h := by
    unfold stepMatrix
    exact dif_pos h
  rw [key, Register.placeGate_eq_place, Register.placeGate_eq_place, Register.place_place,
    ← Register.placeGate_eq_place]
  exact placeGate_swap (p + 0) (by omega)

/-! ### Determinant one -/

/-- The eight gates are special unitary matrices. -/
theorem algGate_mem_specialUnitaryGroup (r : ℕ) (i : Fin 8) :
    (algGate r i).2.1 ∈ Matrix.specialUnitaryGroup (Fin (algGate r i).1 → Bool) ℂ := by
  have hidle : ∀ g : Gate,
      (idleGate g).2.1 ∈ Matrix.specialUnitaryGroup (Fin (idleGate g).1 → Bool) ℂ :=
    fun g => idle_mem_specialUnitaryGroup g.2.2
  fin_cases i
  · exact hidle _
  · exact hidle _
  · exact hidle _
  · exact Matrix.mem_specialUnitaryGroup_iff.2
      ⟨swapSpareGate.2.2, det_placeGate_swapPerm_three_zero (by norm_num)⟩
  · exact hidle _
  · exact hidle _
  · exact hidle _
  · exact hidle _

/-! ### Entries approximated in polynomial time -/

/-- The entries of a matrix that reads its first qubit are approximated in polynomial time as
soon as those of its two cases are. -/
theorem isApproxComputable_fork {k : ℕ} {g₀ g₁ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (h₀ : ∀ a b, IsApproxComputable (g₀ a b)) (h₁ : ∀ a b, IsApproxComputable (g₁ a b))
    (x y : Fin (k + 1) → Bool) : IsApproxComputable (fork g₀ g₁ x y) := by
  rw [fork_apply]
  split_ifs
  · exact h₁ _ _
  · exact h₀ _ _
  · exact isApproxComputable_zero

/-- The entries of a controlled gate are approximated in polynomial time as soon as those of
the gate are. -/
theorem isApproxComputable_ctrlGate {g : Gate} (hg : ∀ a b, IsApproxComputable (g.2.1 a b))
    (x y : Fin (ctrlGate g).1 → Bool) : IsApproxComputable ((ctrlGate g).2.1 x y) :=
  isApproxComputable_fork (fun a b => by
    rw [Matrix.one_apply]
    split_ifs
    · exact isApproxComputable_one
    · exact isApproxComputable_zero) hg x y

/-- The entries of a gate with an idle first qubit are approximated in polynomial time as soon
as those of the gate are. -/
theorem isApproxComputable_idleGate {g : Gate} (hg : ∀ a b, IsApproxComputable (g.2.1 a b))
    (x y : Fin (idleGate g).1 → Bool) : IsApproxComputable ((idleGate g).2.1 x y) :=
  isApproxComputable_fork hg (fun a b => (hg a b).star) x y

/-- The entries of the matrix of a permutation of the bit strings are `0` and `1`. -/
theorem isApproxComputable_permMatrix {k : ℕ} (e : Equiv.Perm (Fin k → Bool))
    (x y : Fin k → Bool) : IsApproxComputable (permMatrix e x y) := by
  unfold permMatrix
  rw [Matrix.of_apply]
  split_ifs
  · exact isApproxComputable_one
  · exact isApproxComputable_zero

/-- The entries `±1/√2` of the Hadamard matrix are approximated in polynomial time. -/
theorem isApproxComputable_hadamard (x y : Fin 1 → Bool) :
    IsApproxComputable (Register.hadamard x y) := by
  have h2 : IsAlgebraic ℤ (((Real.sqrt 2 : ℝ) : ℂ)) :=
    (isAlgebraic_algebraMap_iff (A := ℂ) RCLike.ofReal_injective).mpr
      (Real.isAlgebraic_sqrt (isAlgebraic_natCast 2))
  have h : IsAlgebraic ℤ (Register.hadamard x y) := by
    unfold Register.hadamard
    rw [Matrix.of_apply]
    refine IsAlgebraic.mul ?_ h2.inv
    split_ifs
    · exact isAlgebraic_one.neg
    · exact isAlgebraic_one
  exact IsApproxComputable.of_isAlgebraic (Complex.isAlgebraic_re_of_isAlgebraic h)
    (Complex.isAlgebraic_im_of_isAlgebraic h)

/-- The entries of a multiple of the identity by a number approximated in polynomial time. -/
theorem isApproxComputable_smul_one {n : ℕ} {z : ℂ} (h : IsApproxComputable z)
    (x y : Fin n → Bool) :
    IsApproxComputable ((z • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) x y) := by
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs
  · exact h
  · exact isApproxComputable_zero

/-- The entries of a placed matrix are approximated in polynomial time as soon as those of the
matrix are. -/
theorem isApproxComputable_placeGate {k n p : ℕ} {g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hg : ∀ a b, IsApproxComputable (g a b)) (h : p + k ≤ n) (x y : Fin n → Bool) :
    IsApproxComputable (placeGate g n p h x y) := by
  unfold placeGate
  rw [Matrix.of_apply]
  split_ifs
  · exact hg _ _
  · exact isApproxComputable_zero

/-- The phase `e^{πi/(2r)}` is approximated in polynomial time: it is `i A⁻¹` for the number
`A` of the path model, an algebraic number. -/
theorem isApproxComputable_exp_pi_div (r : ℕ) :
    IsApproxComputable (Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I)) := by
  have h : Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) = Complex.I * (kauffmanA r)⁻¹ := by
    unfold kauffmanA
    rw [mul_inv, ← Complex.exp_neg, ← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero, one_mul]
    congr 1
    ring
  have ha : IsAlgebraic ℤ (Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I)) := by
    rw [h]
    exact Complex.isIntegral_int_I.isAlgebraic.mul (isAlgebraic_kauffmanA r).inv
  exact IsApproxComputable.of_isAlgebraic (Complex.isAlgebraic_re_of_isAlgebraic ha)
    (Complex.isAlgebraic_im_of_isAlgebraic ha)

/-- The entries of the gates of the crossings are approximated in polynomial time. -/
theorem isApproxComputable_pathGate (r : ℕ) (b : Bool) (x y : Fin (3 * r) → Bool) :
    IsApproxComputable (pathGate r b x y) :=
  IsApproxComputable.of_isAlgebraic (isAlgebraic_pathGate_re r b x y)
    (isAlgebraic_pathGate_im r b x y)

/-- The entries of the gates that the Hadamard tests control are approximated in polynomial
time. -/
theorem isApproxComputable_innerGate (r : ℕ) (i : Fin 8) (x y : Fin (innerGate r i).1 → Bool) :
    IsApproxComputable ((innerGate r i).2.1 x y) := by
  revert x y
  have h5 : ∀ x y : Fin (phaseScalarGate r).1 → Bool,
      IsApproxComputable ((phaseScalarGate r).2.1 x y) :=
    isApproxComputable_smul_one (isApproxComputable_exp_pi_div r)
  fin_cases i
  · exact h5
  · exact h5
  · exact h5
  · exact h5
  · exact h5
  · exact h5
  · exact isApproxComputable_pathGate r true
  · exact isApproxComputable_pathGate r false

/-- The entries of the eight gates are approximated in polynomial time. -/
theorem isApproxComputable_algGate (r : ℕ) (i : Fin 8) (x y : Fin (algGate r i).1 → Bool) :
    IsApproxComputable ((algGate r i).2.1 x y) := by
  revert x y
  fin_cases i
  · exact isApproxComputable_idleGate (isApproxComputable_permMatrix (mcxPerm 0))
  · exact isApproxComputable_idleGate (isApproxComputable_permMatrix (mcxPerm 1))
  · exact isApproxComputable_idleGate (isApproxComputable_permMatrix (mcxPerm 2))
  · exact isApproxComputable_placeGate (n := 3) (p := 0)
      (isApproxComputable_permMatrix swapPerm) (by norm_num)
  · exact isApproxComputable_idleGate (g := hadamardGate) isApproxComputable_hadamard
  · exact isApproxComputable_idleGate (isApproxComputable_ctrlGate (isApproxComputable_ctrlGate
      (isApproxComputable_innerGate r 5)))
  · exact isApproxComputable_idleGate (isApproxComputable_ctrlGate (isApproxComputable_ctrlGate
      (isApproxComputable_innerGate r 6)))
  · exact isApproxComputable_idleGate (isApproxComputable_ctrlGate (isApproxComputable_ctrlGate
      (isApproxComputable_innerGate r 7)))

end JonesApproximation
