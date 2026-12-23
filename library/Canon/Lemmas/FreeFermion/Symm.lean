import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Symmetry data by generators and signs

Working model of the symmetries of free-fermion systems: finitely or infinitely many unitary or
antiunitary generators which square to signs and commute up to signs, each of which commutes or
anticommutes with the Hamiltonian. This file has the representations of such data on `ℂ^n` and
the pointwise lemmas on moving Hamiltonians along intertwining isometries.
-/

namespace FreeFermion

open Matrix

variable {n m p : Type*}

/-- A sign as a complex number. -/
abbrev sgn (s : ℤˣ) : ℂ := ((s : ℤ) : ℂ)

/-- Signs multiply as complex numbers. -/
lemma sgn_mul (s t : ℤˣ) : sgn (s * t) = sgn s * sgn t := by simp [sgn]

/-- The trivial sign. -/
@[simp] lemma sgn_one : sgn 1 = 1 := by simp [sgn]

/-- The nontrivial sign. -/
@[simp] lemma sgn_neg_one : sgn (-1) = -1 := by simp [sgn]

/-- A sign squares to one. -/
@[simp] lemma sgn_mul_self (s : ℤˣ) : sgn s * sgn s = 1 := by
  rw [← sgn_mul, Int.units_mul_self, sgn_one]

/-- Signs are real. -/
@[simp] lemma conj_sgn (s : ℤˣ) : (starRingEnd ℂ) (sgn s) = sgn s := by simp [sgn]

/-- Entrywise complex conjugation if `b`, the identity otherwise. -/
noncomputable def cj (b : Bool) (A : Matrix n m ℂ) : Matrix n m ℂ :=
  bif b then A.map (starRingEnd ℂ) else A

/-- No conjugation. -/
@[simp] lemma cj_false (A : Matrix n m ℂ) : cj false A = A := rfl

/-- Conjugation. -/
lemma cj_true (A : Matrix n m ℂ) : cj true A = A.map (starRingEnd ℂ) := rfl

/-- Conjugation respects sums. -/
lemma cj_add (b : Bool) (A B : Matrix n m ℂ) : cj b (A + B) = cj b A + cj b B := by
  cases b <;> simp [cj, Matrix.map_add]

/-- Conjugation respects differences. -/
lemma cj_sub (b : Bool) (A B : Matrix n m ℂ) : cj b (A - B) = cj b A - cj b B := by
  cases b <;> simp [cj, Matrix.map_sub]

/-- Conjugation respects negation. -/
lemma cj_neg (b : Bool) (A : Matrix n m ℂ) : cj b (-A) = -cj b A := by
  cases b
  · rfl
  · ext; simp [cj]

/-- Conjugation of the zero matrix. -/
@[simp] lemma cj_zero (b : Bool) : cj b (0 : Matrix n m ℂ) = 0 := by
  cases b <;> simp [cj]

/-- Conjugation respects products. -/
lemma cj_mul [Fintype m] (b : Bool) (A : Matrix n m ℂ) (B : Matrix m p ℂ) :
    cj b (A * B) = cj b A * cj b B := by
  cases b <;> simp [cj, Matrix.map_mul]

/-- Conjugation of the identity matrix. -/
@[simp] lemma cj_one [DecidableEq n] (b : Bool) : cj b (1 : Matrix n n ℂ) = 1 := by
  cases b <;> simp [cj]

/-- Conjugation is semilinear. -/
lemma cj_smul (b : Bool) (r : ℂ) (A : Matrix n m ℂ) :
    cj b (r • A) = (bif b then (starRingEnd ℂ) r else r) • cj b A := by
  cases b
  · simp
  · ext i j; simp [cj]

/-- Signs pass through conjugation. -/
@[simp] lemma cj_sgn_smul (b : Bool) (s : ℤˣ) (A : Matrix n m ℂ) :
    cj b (sgn s • A) = sgn s • cj b A := by
  rw [cj_smul]; cases b <;> simp

/-- Real scalars pass through conjugation. -/
@[simp] lemma cj_real_smul (b : Bool) (r : ℝ) (A : Matrix n m ℂ) :
    cj b ((r : ℂ) • A) = (r : ℂ) • cj b A := by
  rw [cj_smul]; cases b <;> simp

/-- Two conjugations commute. -/
lemma cj_comm (a b : Bool) (A : Matrix n m ℂ) : cj a (cj b A) = cj b (cj a A) := by
  cases a <;> cases b <;> rfl

/-- Conjugating twice does nothing. -/
@[simp] lemma cj_cj (b : Bool) (A : Matrix n m ℂ) : cj b (cj b A) = A := by
  cases b
  · rfl
  · ext i j; simp [cj]

/-- Conjugation commutes with the conjugate transpose. -/
lemma cj_conjTranspose (b : Bool) (A : Matrix n m ℂ) : cj b Aᴴ = (cj b A)ᴴ := by
  cases b
  · rfl
  · ext i j; simp [cj]

/-- Conjugation commutes with restriction of indices. -/
lemma cj_submatrix {n' m' : Type*} (b : Bool) (A : Matrix n m ℂ) (f : n' → n) (g : m' → m) :
    cj b (A.submatrix f g) = (cj b A).submatrix f g := by
  cases b <;> rfl

/-- Conjugation of a block matrix. -/
lemma cj_fromBlocks {n' m' : Type*} (b : Bool) (A : Matrix n m ℂ) (B : Matrix n m' ℂ)
    (C : Matrix n' m ℂ) (D : Matrix n' m' ℂ) :
    cj b (fromBlocks A B C D) = fromBlocks (cj b A) (cj b B) (cj b C) (cj b D) := by
  cases b <;> simp [cj, fromBlocks_map]

/-- Conjugation is continuous. -/
lemma continuous_cj (b : Bool) : Continuous (cj b : Matrix n m ℂ → Matrix n m ℂ) := by
  cases b
  · exact continuous_id
  · exact continuous_id.matrix_map Complex.continuous_conj

/-- Symmetry data: generators, each unitary or antiunitary (`anti`), commuting or anticommuting
with the Hamiltonian (`c`), with a square `sq` and a sign `rel` for each exchange of two of
them. -/
structure Symm where
  /-- The generators. -/
  ι : Type
  /-- Whether a generator is antiunitary. -/
  anti : ι → Bool
  /-- The sign by which a generator commutes with the Hamiltonian. -/
  c : ι → ℤˣ
  /-- The square of a generator. -/
  sq : ι → ℤˣ
  /-- The sign of exchanging two generators. -/
  rel : ι → ι → ℤˣ

/-- `-1` for an antiunitary generator and `1` for a unitary one. -/
def Symm.phi (G : Symm) (i : G.ι) : ℤˣ := bif G.anti i then -1 else 1

/-- The data with one more generator: a unitary involution anticommuting with the Hamiltonian,
whose exchange sign with the old generator `i` is `c i * e i`. -/
@[simps]
def Symm.ext (G : Symm) (e : G.ι → ℤˣ) : Symm where
  ι := Option G.ι
  anti i := i.elim false G.anti
  c i := i.elim (-1) G.c
  sq i := i.elim 1 G.sq
  rel i j := i.elim (j.elim 1 fun j => G.c j * e j) fun i => j.elim (G.c i * e i) fun j => G.rel i j

/-- A representation of symmetry data on `ℂ^n`: the generator `i` acts by `v ↦ U i (conj v)` if it
is antiunitary and by `U i` otherwise. -/
structure Rep (G : Symm) (n : Type*) [Fintype n] [DecidableEq n] where
  /-- The matrix of a generator. -/
  U : G.ι → Matrix n n ℂ
  /-- The matrices are unitary. -/
  unitary : ∀ i, (U i)ᴴ * U i = 1
  /-- The squares. -/
  sq_mul : ∀ i, U i * cj (G.anti i) (U i) = sgn (G.sq i) • 1
  /-- The exchange relations. -/
  comm : ∀ i j, U i * cj (G.anti i) (U j) = sgn (G.rel i j) • (U j * cj (G.anti j) (U i))

namespace Rep

variable {G : Symm} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Representations with the same matrices are equal. -/
@[ext] lemma ext {R R' : Rep G n} (h : R.U = R'.U) : R = R' := by
  cases R; cases R'; cases h; rfl

/-- The other half of unitarity. -/
lemma unitary' (R : Rep G n) (i : G.ι) : R.U i * (R.U i)ᴴ = 1 :=
  mul_eq_one_comm.1 (R.unitary i)

omit [DecidableEq n] in
/-- Cancel an isometry on the left. -/
lemma isometry_cancel {k : Type*} {W : Matrix n m ℂ} (hW : Wᴴ * W = 1) {A B : Matrix m k ℂ}
    (h : W * A = W * B) : A = B := by
  have := congrArg (Wᴴ * ·) h
  simpa [← Matrix.mul_assoc, hW] using this

/-- A representation is carried back along an isometry intertwining it with matrices `U`. -/
def restrict (R : Rep G n) (W : Matrix n m ℂ) (hW : Wᴴ * W = 1) (U : G.ι → Matrix m m ℂ)
    (h : ∀ i, W * U i = R.U i * cj (G.anti i) W) : Rep G m where
  U := U
  unitary i := by
    have hc : (cj (G.anti i) W)ᴴ * cj (G.anti i) W = 1 := by
      rw [← cj_conjTranspose, ← cj_mul, hW, cj_one]
    calc (U i)ᴴ * U i = (W * U i)ᴴ * (W * U i) := by
          rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
      _ = _ := by
          rw [h, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R.U i)ᴴ, R.unitary,
            Matrix.one_mul, hc]
  sq_mul i := by
    apply isometry_cancel hW
    calc W * (U i * cj (G.anti i) (U i))
        = R.U i * cj (G.anti i) (W * U i) := by
          rw [cj_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
      _ = R.U i * cj (G.anti i) (R.U i) * W := by rw [h, cj_mul, cj_cj, Matrix.mul_assoc]
      _ = _ := by simp [R.sq_mul]
  comm i j := by
    apply isometry_cancel hW
    have key : ∀ i j, W * (U i * cj (G.anti i) (U j)) =
        R.U i * cj (G.anti i) (R.U j) * cj (G.anti i) (cj (G.anti j) W) := fun i j => by
      rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, ← cj_mul, h, cj_mul, Matrix.mul_assoc]
    rw [key, R.comm, Matrix.mul_smul, key, cj_comm, Matrix.smul_mul]

/-- The sum of two representations. -/
def sum (R : Rep G n) (S : Rep G m) : Rep G (n ⊕ m) where
  U i := fromBlocks (R.U i) 0 0 (S.U i)
  unitary i := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, R.unitary, S.unitary]
  sq_mul i := by
    simp [cj_fromBlocks, fromBlocks_multiply, R.sq_mul, S.sq_mul, fromBlocks_smul, ← fromBlocks_one]
  comm i j := by
    simp [cj_fromBlocks, fromBlocks_multiply, R.comm i j, S.comm i j, fromBlocks_smul]

/-- A representation with its index set renamed. -/
def reindex (R : Rep G n) (e : m ≃ n) : Rep G m where
  U i := (R.U i).submatrix e e
  unitary i := by simp [conjTranspose_submatrix, submatrix_mul_equiv, R.unitary]
  sq_mul i := by
    simp [cj_submatrix, submatrix_mul_equiv, R.sq_mul, submatrix_smul]
  comm i j := by
    simp [cj_submatrix, submatrix_mul_equiv, R.comm i j, submatrix_smul]

end Rep

/-- The pointwise conditions on a Hamiltonian: the values `A` at a point and `B` at its image under
the generator `i` match. -/
def EquivAt {G : Symm} [Fintype n] [DecidableEq n] (R : Rep G n) (i : G.ι)
    (A B : Matrix n n ℂ) : Prop :=
  R.U i * cj (G.anti i) A = sgn (G.c i) • (B * R.U i)

section Pointwise

variable {G : Symm} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Equivariance passes to an intertwining isometry. -/
lemma EquivAt.restrict {R : Rep G n} {S : Rep G m} {W : Matrix n m ℂ} (hW : Wᴴ * W = 1) {i : G.ι}
    (hU : W * S.U i = R.U i * cj (G.anti i) W) {A B : Matrix n n ℂ} {A' B' : Matrix m m ℂ}
    (hA : W * A' = A * W) (hB : W * B' = B * W) (h : EquivAt R i A B) : EquivAt S i A' B' := by
  apply Rep.isometry_cancel hW
  calc W * (S.U i * cj (G.anti i) A')
      = R.U i * cj (G.anti i) (W * A') := by rw [← Matrix.mul_assoc, hU, Matrix.mul_assoc, cj_mul]
    _ = (R.U i * cj (G.anti i) A) * cj (G.anti i) W := by rw [hA, cj_mul, Matrix.mul_assoc]
    _ = sgn (G.c i) • (B * (W * S.U i)) := by rw [h, Matrix.smul_mul, hU, Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_assoc B, ← hB, Matrix.mul_smul, Matrix.mul_assoc]

/-- A matrix with trivial kernel is invertible. -/
lemma isUnit_of_injective {A : Matrix n n ℂ} (h : ∀ v, A *ᵥ v = 0 → v = 0) : IsUnit A := by
  refine mulVec_injective_iff_isUnit.1 fun v w hvw => sub_eq_zero.1 (h _ ?_)
  rw [mulVec_sub]; exact sub_eq_zero.2 hvw

/-- Invertibility passes to an intertwining isometry. -/
lemma isUnit_of_intertwine {W : Matrix n m ℂ} (hW : Wᴴ * W = 1) {A : Matrix n n ℂ}
    {A' : Matrix m m ℂ} (hA : W * A' = A * W) (h : IsUnit A) : IsUnit A' := by
  refine isUnit_of_injective fun v hv => ?_
  have hz : A *ᵥ (W *ᵥ v) = 0 := by rw [mulVec_mulVec, ← hA, ← mulVec_mulVec, hv, mulVec_zero]
  have hWv : W *ᵥ v = 0 :=
    mulVec_injective_iff_isUnit.2 h (by rw [hz, mulVec_zero])
  have := congrArg (Wᴴ *ᵥ ·) hWv
  simpa [hW] using this

omit [DecidableEq n] in
/-- The matrix on the smaller space is a compression. -/
lemma eq_compression {W : Matrix n m ℂ} (hW : Wᴴ * W = 1) {A : Matrix n n ℂ} {A' : Matrix m m ℂ}
    (hA : W * A' = A * W) : A' = Wᴴ * A * W := by
  rw [Matrix.mul_assoc, ← hA, ← Matrix.mul_assoc, hW, Matrix.one_mul]

omit [DecidableEq n] in
/-- Hermitian matrices compress to Hermitian matrices. -/
lemma isHermitian_of_intertwine {W : Matrix n m ℂ} (hW : Wᴴ * W = 1) {A : Matrix n n ℂ}
    {A' : Matrix m m ℂ} (hA : W * A' = A * W) (h : A.IsHermitian) : A'.IsHermitian :=
  eq_compression hW hA ▸ isHermitian_conjTranspose_mul_mul W h

end Pointwise

end FreeFermion
