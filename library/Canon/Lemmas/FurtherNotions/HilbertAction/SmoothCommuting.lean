/-
Commuting matrices with a cyclic vector can be lifted along an ideal of square zero.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.NoncommRing

/-!
# Matrices that commute modulo an ideal of square zero

Two matrices `X`, `Y` with a cyclic vector that commute modulo an ideal of square zero can be
changed within the ideal so that they commute.  The obstruction is the commutator modulo the
matrices `X ε - ε X + Y δ - δ Y`; as the vector is cyclic, it is a product of the vector and a row,
and the row is the list of the traces of the commutator against the monomials, which vanish in
characteristic zero.  All changes can be made to vanish at a common eigenvector.  This is the reason
for the smoothness of the Hilbert schemes of points of the plane and of their nested forms.

## Main results

* `Supplements.HilbertKTheory.exists_commute_add`: the change.
-/

noncomputable section

open Matrix

namespace Supplements.HilbertKTheory

variable {B : Type*} [CommRing B] {N : Ideal B}

section Entries

variable {l m n : Type*}

/-- The matrix has its entries in the ideal. -/
def IsIn (N : Ideal B) (E : Matrix m n B) : Prop := ∀ i j, E i j ∈ N

theorem isIn_zero : IsIn N (0 : Matrix m n B) := fun _ _ => N.zero_mem

theorem IsIn.add {E F : Matrix m n B} (hE : IsIn N E) (hF : IsIn N F) : IsIn N (E + F) :=
  fun i j => N.add_mem (hE i j) (hF i j)

theorem IsIn.neg {E : Matrix m n B} (hE : IsIn N E) : IsIn N (-E) :=
  fun i j => N.neg_mem (hE i j)

theorem IsIn.mul_left [Fintype m] {E : Matrix m n B} (hE : IsIn N E) (P : Matrix l m B) :
    IsIn N (P * E) := fun i j => by
  rw [Matrix.mul_apply]
  exact N.sum_mem fun k _ => N.mul_mem_left _ (hE k j)

theorem IsIn.mul_right [Fintype m] {E : Matrix l m B} (hE : IsIn N E) (P : Matrix m n B) :
    IsIn N (E * P) := fun i j => by
  rw [Matrix.mul_apply]
  exact N.sum_mem fun k _ => N.mul_mem_right _ (hE i k)

/-- Over an ideal of square zero two such matrices have the product zero. -/
theorem IsIn.mul_eq_zero [Fintype m] (hN : N ^ 2 = ⊥) {E : Matrix l m B} {F : Matrix m n B}
    (hE : IsIn N E) (hF : IsIn N F) : E * F = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : E i k * F k j ∈ N ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (hE i k) (hF k j)
  rwa [hN, Ideal.mem_bot] at h

end Entries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The commutator of two powers is small if that of the matrices is. -/
theorem isIn_commutator_pow {X Y : Matrix ι ι B} (hE : IsIn N (X * Y - Y * X)) (b : ℕ) :
    IsIn N (X * Y ^ b - Y ^ b * X) := by
  induction b with
  | zero => simpa using isIn_zero
  | succ b ih =>
    have h : X * Y ^ (b + 1) - Y ^ (b + 1) * X =
        (X * Y ^ b - Y ^ b * X) * Y + Y ^ b * (X * Y - Y * X) := by
      rw [pow_succ]; noncomm_ring
    rw [h]
    exact (ih.mul_right Y).add (hE.mul_left _)

/-- The trace of a matrix times the commutator with a power. -/
theorem trace_mul_commutator_pow (hN : N ^ 2 = ⊥) {X Y : Matrix ι ι B}
    (hE : IsIn N (X * Y - Y * X)) (b : ℕ) : ∀ P : Matrix ι ι B, IsIn N (Y * P - P * Y) →
      Matrix.trace (P * (X * Y ^ (b + 1) - Y ^ (b + 1) * X)) =
        (b + 1) * Matrix.trace (P * Y ^ b * (X * Y - Y * X)) := by
  induction b with
  | zero => intro P _; simp
  | succ b ih =>
    intro P hP
    have h1 : P * (X * Y ^ (b + 1 + 1) - Y ^ (b + 1 + 1) * X) =
        P * (X * Y ^ (b + 1) - Y ^ (b + 1) * X) * Y + P * Y ^ (b + 1) * (X * Y - Y * X) := by
      rw [pow_succ Y (b + 1)]; noncomm_ring
    have h2 : Y * (P * (X * Y ^ (b + 1) - Y ^ (b + 1) * X)) =
        (P * Y) * (X * Y ^ (b + 1) - Y ^ (b + 1) * X) := by
      have := hP.mul_eq_zero hN (isIn_commutator_pow hE (b + 1))
      rw [sub_mul, sub_eq_zero] at this
      rw [← mul_assoc, this]
    have h3 : IsIn N (Y * (P * Y) - P * Y * Y) := by
      rw [← mul_assoc, ← sub_mul]
      exact hP.mul_right Y
    rw [h1, trace_add, trace_mul_comm _ Y, h2, ih _ h3, mul_assoc P Y, ← pow_succ']
    push_cast
    ring

/-- The commutator has no trace against the monomials. -/
theorem trace_monomial_commutator [Algebra ℚ B] (hN : N ^ 2 = ⊥) {X Y : Matrix ι ι B}
    (hE : IsIn N (X * Y - Y * X)) (a b : ℕ) :
    Matrix.trace (X ^ a * Y ^ b * (X * Y - Y * X)) = 0 := by
  have hP : IsIn N (Y * X ^ a - X ^ a * Y) := isIn_commutator_pow (by
    rw [← neg_sub]; exact hE.neg) a
  have h := trace_mul_commutator_pow hN hE b (X ^ a) hP
  have h0 : Matrix.trace (X ^ a * (X * Y ^ (b + 1) - Y ^ (b + 1) * X)) = 0 := by
    rw [mul_sub, trace_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc, trace_mul_comm _ X, ← mul_assoc,
      ← pow_succ, ← pow_succ']
  rw [h0] at h
  have hu : IsUnit ((b : B) + 1) := by
    have : ((b : B) + 1) = algebraMap ℚ B ((b : ℚ) + 1) := by simp
    rw [this]
    exact (IsUnit.mk0 _ (by positivity)).map _
  exact (hu.mul_right_eq_zero.1 h.symm)

/-- Moving a power of `X` from a column to a row costs a commutator with `X`. -/
theorem vecMulVec_pow_mulVec {X : Matrix ι ι B} (m : ι → B) (u : ι → B) {α : B}
    (hXu : X *ᵥ u = α • u) (a : ℕ) :
    ∀ φ : ι → B, (∀ j, φ j ∈ N) → φ ⬝ᵥ u = 0 →
      ∃ ε : Matrix ι ι B, IsIn N ε ∧ ε *ᵥ u = 0 ∧
        vecMulVec (X ^ a *ᵥ m) φ = vecMulVec m (φ ᵥ* X ^ a) + (X * ε - ε * X) := by
  induction a with
  | zero => exact fun φ _ _ => ⟨0, isIn_zero, by simp, by simp⟩
  | succ a ih =>
    intro φ hφ hu
    have hφ' : ∀ j, (φ ᵥ* X) j ∈ N := fun j => N.sum_mem fun k _ => N.mul_mem_right _ (hφ k)
    have hu' : (φ ᵥ* X) ⬝ᵥ u = 0 := by
      rw [← dotProduct_mulVec, hXu, dotProduct_smul, hu, smul_zero]
    obtain ⟨ε, h1, h2, h3⟩ := ih _ hφ' hu'
    refine ⟨ε + vecMulVec (X ^ a *ᵥ m) φ, h1.add fun i j => N.mul_mem_left _ (hφ j), ?_, ?_⟩
    · rw [add_mulVec, h2, zero_add, vecMulVec_mulVec, hu]
      simp
    · have e1 : vecMulVec (X ^ (a + 1) *ᵥ m) φ = X * vecMulVec (X ^ a *ᵥ m) φ := by
        rw [mul_vecMulVec, mulVec_mulVec, pow_succ']
      have e2 : vecMulVec (X ^ a *ᵥ m) φ * X = vecMulVec (X ^ a *ᵥ m) (φ ᵥ* X) :=
        vecMulVec_mul _ _ _
      have e3 : vecMulVec m (φ ᵥ* X ^ (a + 1)) = vecMulVec m ((φ ᵥ* X) ᵥ* X ^ a) := by
        rw [vecMul_vecMul, pow_succ']
      rw [e1, e3, mul_add, add_mul, e2, h3]
      abel

omit [DecidableEq ι] in
/-- A commutator with entries in the ideal has no trace against a matrix that commutes up to the
ideal. -/
theorem trace_mul_commutator (hN : N ^ 2 = ⊥) {X ε M : Matrix ι ι B} (hε : IsIn N ε)
    (hM : IsIn N (M * X - X * M)) : Matrix.trace (M * (X * ε - ε * X)) = 0 := by
  have h : Matrix.trace (M * (X * ε - ε * X)) = Matrix.trace ((M * X - X * M) * ε) := by
    rw [mul_sub, sub_mul, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm (M * ε),
      mul_assoc X]
  rw [h, hM.mul_eq_zero hN hε, trace_zero]

/-- **Two matrices with a cyclic vector that commute modulo an ideal of square zero can be changed
within the ideal so that they commute**, with the values at a common eigenvector kept. -/
theorem exists_commute_add [Algebra ℚ B] (hN : N ^ 2 = ⊥) {X Y : Matrix ι ι B}
    (hE : IsIn N (X * Y - Y * X)) (v : ι → B) (a b : ι → ℕ)
    (hv : ∀ c i, ((X ^ a c * Y ^ b c) *ᵥ v) i - (Pi.single c 1 : ι → B) i ∈ N) {u : ι → B}
    {α β : B} (hXu : X *ᵥ u = α • u) (hYu : Y *ᵥ u = β • u) :
    ∃ δ ε : Matrix ι ι B, IsIn N δ ∧ IsIn N ε ∧ δ *ᵥ u = 0 ∧ ε *ᵥ u = 0 ∧
      Commute (X + δ) (Y + ε) := by
  have hmul : ∀ {x y : B}, x ∈ N → y ∈ N → x * y = 0 := fun hx hy => by
    have h := Ideal.mul_mem_mul hx hy
    rwa [← pow_two, hN, Ideal.mem_bot] at h
  set E := X * Y - Y * X with hEdef
  have hEu : ∀ c, E c ⬝ᵥ u = 0 := fun c => by
    have h : E *ᵥ u = 0 := by
      rw [hEdef, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hXu, hYu, mulVec_smul, mulVec_smul,
        hXu, hYu, smul_comm, sub_self]
    exact congrFun h c
  -- one row of the commutator at a time
  have hrow : ∀ c, ∃ δ ε : Matrix ι ι B, IsIn N δ ∧ IsIn N ε ∧ δ *ᵥ u = 0 ∧ ε *ᵥ u = 0 ∧
      vecMulVec (Pi.single c 1) (E c) = vecMulVec v (E c ᵥ* X ^ a c ᵥ* Y ^ b c) +
        (X * ε - ε * X) + (Y * δ - δ * Y) := fun c => by
    obtain ⟨ε, h1, h2, h3⟩ := vecMulVec_pow_mulVec (Y ^ b c *ᵥ v) u hXu (a c) (E c) (hE c) (hEu c)
    obtain ⟨δ, h4, h5, h6⟩ := vecMulVec_pow_mulVec v u hYu (b c) (E c ᵥ* X ^ a c)
      (fun j => N.sum_mem fun k _ => N.mul_mem_right _ (hE c k)) (by
        rw [← dotProduct_mulVec]
        have : ∀ k : ℕ, X ^ k *ᵥ u = α ^ k • u := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, ← mulVec_mulVec, hXu, mulVec_smul, ih, smul_smul, pow_succ']
        rw [this, dotProduct_smul, hEu, smul_zero])
    refine ⟨δ, ε, h4, h1, h5, h2, ?_⟩
    have h7 : vecMulVec (Pi.single c 1) (E c) = vecMulVec (X ^ a c *ᵥ (Y ^ b c *ᵥ v)) (E c) := by
      ext i j
      rw [vecMulVec_apply, vecMulVec_apply, mulVec_mulVec, ← sub_eq_zero, ← sub_mul, ← neg_sub,
        neg_mul, hmul (hv c i) (hE c j), neg_zero]
    rw [h7, h3, h6]
    abel
  choose δ ε h1 h2 h3 h4 h5 using hrow
  have hsum : E = vecMulVec v (∑ c, E c ᵥ* X ^ a c ᵥ* Y ^ b c) +
      (X * ∑ c, ε c - (∑ c, ε c) * X) + (Y * ∑ c, δ c - (∑ c, δ c) * Y) := by
    have e1 : E = ∑ c, vecMulVec (Pi.single c 1) (E c) := by
      ext i j
      simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]
    have e2 : vecMulVec v (∑ c, E c ᵥ* X ^ a c ᵥ* Y ^ b c) =
        ∑ c, vecMulVec v (E c ᵥ* X ^ a c ᵥ* Y ^ b c) := by
      ext i j
      simp [Matrix.sum_apply, vecMulVec_apply, Finset.mul_sum]
    rw [e2, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact e1.trans (Finset.sum_congr rfl fun c _ => h5 c)
  have hin : ∀ {f : ι → Matrix ι ι B}, (∀ c, IsIn N (f c)) → IsIn N (∑ c, f c) := fun hf i j => by
    rw [Matrix.sum_apply]
    exact N.sum_mem fun c _ => hf c i j
  set ψ := ∑ c, E c ᵥ* X ^ a c ᵥ* Y ^ b c with hψdef
  have hψN : ∀ j, ψ j ∈ N := fun j => by
    rw [hψdef, Finset.sum_apply]
    exact N.sum_mem fun c _ => N.sum_mem fun k _ => N.mul_mem_right _ (N.sum_mem fun l _ =>
      N.mul_mem_right _ (hE c l))
  have hψ : ψ = 0 := funext fun c => by
    have hM : IsIn N (X ^ a c * Y ^ b c * X - X * (X ^ a c * Y ^ b c)) := by
      have e : X ^ a c * Y ^ b c * X - X * (X ^ a c * Y ^ b c) =
          -(X ^ a c * (X * Y ^ b c - Y ^ b c * X)) := by
        rw [← mul_assoc X, ← pow_succ', pow_succ]; noncomm_ring
      rw [e]
      exact ((isIn_commutator_pow hE _).mul_left _).neg
    have hM' : IsIn N (X ^ a c * Y ^ b c * Y - Y * (X ^ a c * Y ^ b c)) := by
      have e : X ^ a c * Y ^ b c * Y - Y * (X ^ a c * Y ^ b c) =
          -(Y * X ^ a c - X ^ a c * Y) * Y ^ b c := by
        rw [mul_assoc, ← pow_succ, pow_succ']; noncomm_ring
      rw [e]
      exact (isIn_commutator_pow (by rw [← neg_sub]; exact hE.neg) _).neg.mul_right _
    have e1 : Matrix.trace (X ^ a c * Y ^ b c * vecMulVec v ψ) = 0 := by
      have h := congrArg (fun F => Matrix.trace (X ^ a c * Y ^ b c * F)) hsum
      simp only [mul_add, trace_add] at h
      rw [trace_monomial_commutator hN hE, trace_mul_commutator hN (hin h2) hM,
        trace_mul_commutator hN (hin h1) hM', add_zero, add_zero] at h
      exact h.symm
    rw [mul_vecMulVec, trace_vecMulVec] at e1
    have e2 : ((X ^ a c * Y ^ b c) *ᵥ v) ⬝ᵥ ψ = (Pi.single c 1 : ι → B) ⬝ᵥ ψ := by
      rw [← sub_eq_zero, ← sub_dotProduct]
      exact Finset.sum_eq_zero fun i _ => hmul (hv c i) (hψN i)
    have e3 := e2.symm.trans e1
    rwa [single_dotProduct, one_mul] at e3
  rw [hψ] at hsum
  have hz : vecMulVec v (0 : ι → B) = 0 := by ext; simp [vecMulVec_apply]
  rw [hz, zero_add] at hsum
  have hsumu : ∀ {f : ι → Matrix ι ι B}, (∀ c, f c *ᵥ u = 0) → (∑ c, f c) *ᵥ u = 0 := fun hf => by
    rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun c _ => hf c
  refine ⟨∑ c, δ c, -∑ c, ε c, hin h1, (hin h2).neg, hsumu h3, by
    rw [neg_mulVec, hsumu h4, neg_zero], ?_⟩
  have h0 := (hin h1).mul_eq_zero hN (hin h2)
  have h0' := (hin h2).mul_eq_zero hN (hin h1)
  rw [commute_iff_eq, ← sub_eq_zero]
  have : (X + ∑ c, δ c) * (Y + -∑ c, ε c) - (Y + -∑ c, ε c) * (X + ∑ c, δ c) =
      E - (X * ∑ c, ε c - (∑ c, ε c) * X) - (Y * ∑ c, δ c - (∑ c, δ c) * Y) -
        (∑ c, δ c) * (∑ c, ε c) + (∑ c, ε c) * ∑ c, δ c := by
    rw [hEdef]; noncomm_ring
  rw [this, h0, h0', sub_zero, add_zero]
  nth_rewrite 1 [hsum]
  abel

end Supplements.HilbertKTheory

end
