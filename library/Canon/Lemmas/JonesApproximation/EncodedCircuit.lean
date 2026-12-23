import Canon.Lemmas.Complexity.CircuitAcceptance.Circuit
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Encoded circuits: errors of encoded gates add up

A register of qubits is encoded in a larger space by a code map `J : Y → X` between the index
sets of two bases (bit strings to walks of the path model).  An operator `A` on the larger space
encodes an operator `B` of the register up to `ε` when `A J - J B` has operator norm at most `ε`,
where `J` also stands for the matrix of the extension by zero.

* `JonesApproximation.CodeClose J ε A B`: this relation.
* `JonesApproximation.codeClose_of_sum_normSq_le`: a criterion on vectors.
* `JonesApproximation.CodeClose.mul`: the errors of a composite add up.
* `JonesApproximation.CodeClose.norm_amplitude_sub_le`: the diagonal amplitude of
  `P⁻¹ L P` at a code word differs from that of `U⁻¹ Λ U` by at most `2 δ + ε`.
* `JonesApproximation.conjTranspose_mul_phase_mul_apply_self`: for the gate `diag(1, z)` on the
  first qubit the latter amplitude is `(1 - p) + z p`, with `p` the probability of measuring `1`
  on the first qubit.
-/

namespace JonesApproximation

open Matrix

open scoped Matrix.Norms.L2Operator

variable {X Y : Type*}

/-- The matrix of the extension by zero along a code map `J : Y → X`: its entry at `(x, y)` is
`1` if `x = J y` and `0` otherwise, so that it sends the basis vector of `y` to that of `J y`. -/
def codeMatrix [DecidableEq X] (J : Y → X) : Matrix X Y ℂ :=
  Matrix.of fun x y => if x = J y then 1 else 0

/-- The entries of the code matrix. -/
theorem codeMatrix_apply [DecidableEq X] (J : Y → X) (x : X) (y : Y) :
    codeMatrix J x y = if x = J y then 1 else 0 :=
  rfl

/-- The code matrix of an injective code map is an isometry. -/
theorem conjTranspose_codeMatrix_mul_self [Fintype X] [DecidableEq X] [DecidableEq Y] {J : Y → X}
    (hJ : Function.Injective J) : (codeMatrix J)ᴴ * codeMatrix J = 1 := by
  ext y y'
  simp only [mul_apply, conjTranspose_apply, codeMatrix_apply, one_apply]
  rw [Finset.sum_eq_single (J y)]
  · by_cases h : y = y'
    · simp [h]
    · have : J y ≠ J y' := fun h' => h (hJ h')
      simp [h, this]
  · intro x _ hx
    simp [hx]
  · simp

/-- Multiplication by the code matrix on the right picks the columns at the code words. -/
theorem mul_codeMatrix_apply [Fintype X] [DecidableEq X] (J : Y → X) (A : Matrix X X ℂ) (x : X)
    (y : Y) :
    (A * codeMatrix J) x y = A x (J y) := by
  simp [mul_apply, codeMatrix_apply]

/-- Multiplication by the adjoint of the code matrix on the left picks the rows at the code
words. -/
theorem conjTranspose_codeMatrix_mul_apply [Fintype X] [DecidableEq X] (J : Y → X)
    (A : Matrix X Y ℂ) (y y' : Y) :
    ((codeMatrix J)ᴴ * A) y y' = A (J y) y' := by
  simp [mul_apply, conjTranspose_apply, codeMatrix_apply]

/-- The identity matrix has operator norm at most one. -/
theorem l2_opNorm_one_le [Fintype Y] [DecidableEq Y] : ‖(1 : Matrix Y Y ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp

/-- A matrix `A` with `Aᴴ A = 1` has operator norm at most one. -/
theorem l2_opNorm_le_one_of_conjTranspose_mul_self [Fintype X] [Fintype Y] [DecidableEq Y]
    {A : Matrix X Y ℂ} (hA : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self A
  rw [hA] at h
  have h1 : ‖A‖ * ‖A‖ ≤ 1 := h ▸ l2_opNorm_one_le
  nlinarith [norm_nonneg A]

/-- A unitary matrix has operator norm at most one. -/
theorem l2_opNorm_le_one_of_mem_unitaryGroup [Fintype X] [DecidableEq X] {A : Matrix X X ℂ}
    (hA : A ∈ unitaryGroup X ℂ) : ‖A‖ ≤ 1 :=
  l2_opNorm_le_one_of_conjTranspose_mul_self (mem_unitaryGroup_iff'.mp hA)

/-- The code matrix of an injective code map has operator norm at most one. -/
theorem l2_opNorm_codeMatrix_le [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {J : Y → X} (hJ : Function.Injective J) : ‖codeMatrix J‖ ≤ 1 :=
  l2_opNorm_le_one_of_conjTranspose_mul_self (conjTranspose_codeMatrix_mul_self hJ)

/-- Every entry of a matrix is bounded by its operator norm. -/
theorem norm_apply_le_l2_opNorm [Fintype X] [Fintype Y] [DecidableEq Y] (A : Matrix X Y ℂ)
    (x : X) (y : Y) : ‖A x y‖ ≤ ‖A‖ := by
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 (Pi.single y 1))
  have h1 : ‖(WithLp.toLp 2 (Pi.single y (1 : ℂ)) : EuclideanSpace ℂ Y)‖ = 1 := by simp
  rw [h1, mul_one] at h
  refine le_trans ?_ h
  have h2 := PiLp.norm_apply_le ((EuclideanSpace.equiv X ℂ).symm
    (A *ᵥ (WithLp.toLp 2 (Pi.single y (1 : ℂ)) : EuclideanSpace ℂ Y).ofLp)) x
  simpa using h2

/-- A matrix that increases the squared length of every vector at most by the factor `ε ^ 2`
has operator norm at most `ε`. -/
theorem l2_opNorm_le_of_sum_normSq_mulVec_le [Fintype X] [Fintype Y] [DecidableEq Y]
    {D : Matrix X Y ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ c : Y → ℂ, ∑ x, Complex.normSq ((D *ᵥ c) x) ≤ ε ^ 2 * ∑ y, Complex.normSq (c y)) :
    ‖D‖ ≤ ε := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun v => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have h1 := h v.ofLp
  simp only [Complex.normSq_eq_norm_sq] at h1
  calc Real.sqrt (∑ x, ‖(D *ᵥ v.ofLp) x‖ ^ 2)
      ≤ Real.sqrt (ε ^ 2 * ∑ y, ‖v.ofLp y‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = ε * Real.sqrt (∑ y, ‖v.ofLp y‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε]

/-- The operator `A` on the larger space encodes the operator `B` of the register up to `ε`,
along the code map `J`: the matrix `A J - J B` has operator norm at most `ε`, where `J` stands
for the matrix of the extension by zero. -/
def CodeClose [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (J : Y → X) (ε : ℝ)
    (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) : Prop :=
  ‖A * codeMatrix J - codeMatrix J * B‖ ≤ ε

/-- An operator encodes another up to `ε` as soon as, on every vector `c` of the register, the
image of the encoded vector differs from the encoded image by a vector of squared length at most
`ε ^ 2` times that of `c`. -/
theorem codeClose_of_sum_normSq_le [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {J : Y → X} {ε : ℝ} (hε : 0 ≤ ε) {A : Matrix X X ℂ} {B : Matrix Y Y ℂ}
    (h : ∀ c : Y → ℂ,
      ∑ x, Complex.normSq ((A *ᵥ (codeMatrix J *ᵥ c) - codeMatrix J *ᵥ (B *ᵥ c)) x) ≤
        ε ^ 2 * ∑ y, Complex.normSq (c y)) :
    CodeClose J ε A B := by
  refine l2_opNorm_le_of_sum_normSq_mulVec_le hε fun c => ?_
  have h1 := h c
  rwa [mulVec_mulVec, mulVec_mulVec, ← sub_mulVec] at h1

/-- The identity encodes the identity without error. -/
theorem codeClose_one [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (J : Y → X) :
    CodeClose J 0 (1 : Matrix X X ℂ) (1 : Matrix Y Y ℂ) := by
  simp [CodeClose]

/-- The errors of a composite add up: if `A` encodes `B` up to `ε` and `P` encodes `U` up to
`δ`, with `A` and `U` unitary, then `A P` encodes `B U` up to `ε + δ`. -/
theorem CodeClose.mul [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {J : Y → X}
    {ε δ : ℝ} {A P : Matrix X X ℂ} {B U : Matrix Y Y ℂ}
    (hA : A ∈ unitaryGroup X ℂ) (hU : U ∈ unitaryGroup Y ℂ)
    (h : CodeClose J ε A B) (h' : CodeClose J δ P U) : CodeClose J (ε + δ) (A * P) (B * U) := by
  have key : A * P * codeMatrix J - codeMatrix J * (B * U) =
      A * (P * codeMatrix J - codeMatrix J * U) + (A * codeMatrix J - codeMatrix J * B) * U := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  unfold CodeClose at h h' ⊢
  rw [key]
  have h1 : ‖A * (P * codeMatrix J - codeMatrix J * U)‖ ≤ δ :=
    calc ‖A * (P * codeMatrix J - codeMatrix J * U)‖
        ≤ ‖A‖ * ‖P * codeMatrix J - codeMatrix J * U‖ := l2_opNorm_mul _ _
      _ ≤ 1 * δ := mul_le_mul (l2_opNorm_le_one_of_mem_unitaryGroup hA) h' (norm_nonneg _)
          zero_le_one
      _ = δ := one_mul δ
  have h2 : ‖(A * codeMatrix J - codeMatrix J * B) * U‖ ≤ ε :=
    calc ‖(A * codeMatrix J - codeMatrix J * B) * U‖
        ≤ ‖A * codeMatrix J - codeMatrix J * B‖ * ‖U‖ := l2_opNorm_mul _ _
      _ ≤ ε * 1 := mul_le_mul h (l2_opNorm_le_one_of_mem_unitaryGroup hU) (norm_nonneg _)
          (le_trans (norm_nonneg _) h)
      _ = ε := mul_one ε
  calc ‖A * (P * codeMatrix J - codeMatrix J * U) + (A * codeMatrix J - codeMatrix J * B) * U‖
      ≤ ‖A * (P * codeMatrix J - codeMatrix J * U)‖ +
        ‖(A * codeMatrix J - codeMatrix J * B) * U‖ := norm_add_le _ _
    _ ≤ δ + ε := add_le_add h1 h2
    _ = ε + δ := add_comm δ ε

/-- The difference of the two amplitudes as the entry of a matrix: with `a = P J`, `b = J U` and
`c = L J - J Λ`, the diagonal entry of `Pᴴ L P` at the code word `J y` minus that of `Uᴴ Λ U` at
`y` is the diagonal entry at `y` of `(a - b)ᴴ L a + bᴴ (L (a - b) + c U)`. -/
theorem amplitude_sub_eq [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {J : Y → X}
    (hJ : Function.Injective J) {P L : Matrix X X ℂ} {U Λ : Matrix Y Y ℂ} {a b c : Matrix X Y ℂ}
    (ha : a = P * codeMatrix J) (hb : b = codeMatrix J * U)
    (hc : c = L * codeMatrix J - codeMatrix J * Λ) (y : Y) :
    (Pᴴ * L * P) (J y) (J y) - (Uᴴ * Λ * U) y y =
      ((a - b)ᴴ * (L * a) + bᴴ * (L * (a - b) + c * U)) y y := by
  have hJJ := conjTranspose_codeMatrix_mul_self hJ
  have hcU : c * U = L * b - codeMatrix J * Λ * U := by
    rw [hc, hb, Matrix.sub_mul, Matrix.mul_assoc L]
  have hmat : (a - b)ᴴ * (L * a) + bᴴ * (L * (a - b) + c * U) =
      aᴴ * (L * a) - bᴴ * (codeMatrix J * Λ * U) := by
    rw [hcU, conjTranspose_sub]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add]
    abel
  have e1 : (Pᴴ * L * P) (J y) (J y) = (aᴴ * (L * a)) y y := by
    have : aᴴ * (L * a) = (codeMatrix J)ᴴ * ((Pᴴ * L * P) * codeMatrix J) := by
      simp only [ha, conjTranspose_mul, Matrix.mul_assoc]
    rw [this, conjTranspose_codeMatrix_mul_apply, mul_codeMatrix_apply]
  have e2 : (Uᴴ * Λ * U) y y = (bᴴ * (codeMatrix J * Λ * U)) y y := by
    have : bᴴ * (codeMatrix J * Λ * U) = Uᴴ * ((codeMatrix J)ᴴ * codeMatrix J) * Λ * U := by
      simp only [hb, conjTranspose_mul, Matrix.mul_assoc]
    rw [this, hJJ, Matrix.mul_one]
  rw [e1, e2, ← Matrix.sub_apply, hmat]

/-- The norm of the matrix that carries the difference of the two amplitudes: with `a = P J`,
`b = J U`, where `P`, `L`, `U` are unitary and `J` is injective, if `a - b` has norm at most `δ`
and `c` has norm at most `ε` then `(a - b)ᴴ L a + bᴴ (L (a - b) + c U)` has norm at most
`2 δ + ε`. -/
theorem l2_opNorm_amplitude_defect_le [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {J : Y → X} (hJ : Function.Injective J) {ε δ : ℝ} {P L : Matrix X X ℂ} {U : Matrix Y Y ℂ}
    (hP : P ∈ unitaryGroup X ℂ) (hL : L ∈ unitaryGroup X ℂ) (hU : U ∈ unitaryGroup Y ℂ)
    {a b c : Matrix X Y ℂ} (ha : a = P * codeMatrix J) (hb : b = codeMatrix J * U)
    (h : ‖a - b‖ ≤ δ) (h' : ‖c‖ ≤ ε) :
    ‖(a - b)ᴴ * (L * a) + bᴴ * (L * (a - b) + c * U)‖ ≤ 2 * δ + ε := by
  have hJ1 := l2_opNorm_codeMatrix_le hJ
  have hP1 := l2_opNorm_le_one_of_mem_unitaryGroup hP
  have hL1 := l2_opNorm_le_one_of_mem_unitaryGroup hL
  have hU1 := l2_opNorm_le_one_of_mem_unitaryGroup hU
  have hδ : 0 ≤ δ := le_trans (norm_nonneg _) h
  have ha1 : ‖a‖ ≤ 1 := by
    rw [ha]
    calc ‖P * codeMatrix J‖ ≤ ‖P‖ * ‖codeMatrix J‖ := l2_opNorm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hP1 hJ1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hb1 : ‖b‖ ≤ 1 := by
    rw [hb]
    calc ‖codeMatrix J * U‖ ≤ ‖codeMatrix J‖ * ‖U‖ := l2_opNorm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hJ1 hU1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hLa : ‖L * a‖ ≤ 1 :=
    calc ‖L * a‖ ≤ ‖L‖ * ‖a‖ := l2_opNorm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hL1 ha1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have t1 : ‖(a - b)ᴴ * (L * a)‖ ≤ δ :=
    calc ‖(a - b)ᴴ * (L * a)‖ ≤ ‖(a - b)ᴴ‖ * ‖L * a‖ := l2_opNorm_mul _ _
      _ = ‖a - b‖ * ‖L * a‖ := by rw [l2_opNorm_conjTranspose]
      _ ≤ δ * 1 := mul_le_mul h hLa (norm_nonneg _) hδ
      _ = δ := mul_one δ
  have t2 : ‖L * (a - b)‖ ≤ δ :=
    calc ‖L * (a - b)‖ ≤ ‖L‖ * ‖a - b‖ := l2_opNorm_mul _ _
      _ ≤ 1 * δ := mul_le_mul hL1 h (norm_nonneg _) zero_le_one
      _ = δ := one_mul δ
  have t3 : ‖c * U‖ ≤ ε :=
    calc ‖c * U‖ ≤ ‖c‖ * ‖U‖ := l2_opNorm_mul _ _
      _ ≤ ε * 1 := mul_le_mul h' hU1 (norm_nonneg _) (le_trans (norm_nonneg _) h')
      _ = ε := mul_one ε
  have t4 : ‖bᴴ * (L * (a - b) + c * U)‖ ≤ δ + ε :=
    calc ‖bᴴ * (L * (a - b) + c * U)‖ ≤ ‖bᴴ‖ * ‖L * (a - b) + c * U‖ := l2_opNorm_mul _ _
      _ = ‖b‖ * ‖L * (a - b) + c * U‖ := by rw [l2_opNorm_conjTranspose]
      _ ≤ 1 * (δ + ε) := mul_le_mul hb1 (le_trans (norm_add_le _ _) (add_le_add t2 t3))
          (norm_nonneg _) zero_le_one
      _ = δ + ε := one_mul _
  calc ‖(a - b)ᴴ * (L * a) + bᴴ * (L * (a - b) + c * U)‖
      ≤ ‖(a - b)ᴴ * (L * a)‖ + ‖bᴴ * (L * (a - b) + c * U)‖ := norm_add_le _ _
    _ ≤ δ + (δ + ε) := add_le_add t1 t4
    _ = 2 * δ + ε := by ring

/-- The amplitude of an encoded computation: let `P` encode `U` up to `δ` and `L` encode `Λ` up
to `ε`, along an injective code map `J`, with `P`, `L` and `U` unitary.  Then the diagonal entry
of `Pᴴ L P` at the code word `J y` differs from the diagonal entry of `Uᴴ Λ U` at `y` by at most
`2 δ + ε`. -/
theorem CodeClose.norm_amplitude_sub_le [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {J : Y → X} (hJ : Function.Injective J) {ε δ : ℝ}
    {P L : Matrix X X ℂ} {U Λ : Matrix Y Y ℂ} (hP : P ∈ unitaryGroup X ℂ)
    (hL : L ∈ unitaryGroup X ℂ) (hU : U ∈ unitaryGroup Y ℂ)
    (h : CodeClose J δ P U) (h' : CodeClose J ε L Λ) (y : Y) :
    ‖(Pᴴ * L * P) (J y) (J y) - (Uᴴ * Λ * U) y y‖ ≤ 2 * δ + ε := by
  rw [amplitude_sub_eq hJ rfl rfl rfl y]
  exact le_trans (norm_apply_le_l2_opNorm _ y y)
    (l2_opNorm_amplitude_defect_le hJ hP hL hU rfl rfl h h')

/-- The gate `diag(1, z)` on one qubit: it multiplies the basis state `|1⟩` by `z` and fixes
`|0⟩`. -/
def phaseGate (z : ℂ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.diagonal fun a => if a 0 then z else 1

/-- The gate `diag(1, z)` placed on the first of `n` qubits is the diagonal matrix whose entry
at a bit string is `z` if its first bit is `1` and `1` otherwise. -/
theorem placeGate_phaseGate (z : ℂ) (n : ℕ) (h : 0 + 1 ≤ n) :
    Quantum.placeGate (phaseGate z) n 0 h =
      Matrix.diagonal fun y : Fin n → Bool => if y ⟨0, h⟩ then z else 1 := by
  ext x y
  simp only [Quantum.placeGate, phaseGate, of_apply, diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    by_cases h1 : ∀ i : Fin n, (i : ℕ) < 0 ∨ 0 + 1 ≤ (i : ℕ) → x i = y i
    · rw [if_pos h1, if_neg]
      intro h2
      apply hxy
      funext i
      by_cases hi : (i : ℕ) = 0
      · have h3 := congrFun h2 0
        have hi' : i = ⟨0 + ((0 : Fin 1) : ℕ), by omega⟩ := Fin.ext (by simpa using hi)
        rw [hi']
        exact h3
      · exact h1 i (Or.inr (by omega))
    · rw [if_neg h1]

/-- The amplitude read by the phase gate: for a unitary `U` on `n ≥ 1` qubits and a basis state
`x`, the diagonal entry at `x` of `Uᴴ Λ U`, where `Λ` is the gate `diag(1, z)` on the first
qubit, is `(1 - p) + z p`, where `p` is the probability that a measurement of `U |x⟩` finds the
first qubit in the state `1`. -/
theorem conjTranspose_mul_phase_mul_apply_self {n : ℕ} (h : 0 + 1 ≤ n)
    {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hU : U ∈ unitaryGroup (Fin n → Bool) ℂ)
    (z : ℂ) (x : Fin n → Bool) :
    (Uᴴ * Quantum.placeGate (phaseGate z) n 0 h * U) x x =
      (1 - (Quantum.measureProb U x {y | y ⟨0, h⟩ = true} : ℂ)) +
        z * (Quantum.measureProb U x {y | y ⟨0, h⟩ = true} : ℂ) := by
  rw [placeGate_phaseGate, mul_apply]
  simp only [mul_diagonal, conjTranspose_apply, Complex.star_def]
  have hterm : ∀ y : Fin n → Bool,
      (starRingEnd ℂ) (U y x) * (if y ⟨0, h⟩ then z else 1) * U y x =
        (if y ⟨0, h⟩ then z else 1) * ((Complex.normSq (U y x) : ℝ) : ℂ) := fun y => by
    rw [Complex.normSq_eq_conj_mul_self]
    ring
  simp only [hterm]
  have hp : (Quantum.measureProb U x {y | y ⟨0, h⟩ = true} : ℂ) =
      ∑ y : Fin n → Bool, if y ⟨0, h⟩ then ((Complex.normSq (U y x) : ℝ) : ℂ) else 0 := by
    unfold Quantum.measureProb
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ⟨0, h⟩ = true
    · simp [Set.indicator, hy]
    · simp [Set.indicator, hy]
  have hone : (1 : ℂ) = ∑ y : Fin n → Bool, ((Complex.normSq (U y x) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum, Complexity.CircuitAcceptance.sum_normSq_col hU x,
      Complex.ofReal_one]
  rw [hp]
  nth_rewrite 2 [hone]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ⟨0, h⟩ = true
  · simp [hy]
  · simp [hy]

end JonesApproximation
