/-
Derivations of two by two complex matrices given on a quaternionic triple.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NoncommRing

/-!
# Quaternionic triples of two by two complex matrices

Three anticommuting square roots `U₀, U₁, U₂` of `-1` with `U₀ U₁ U₂ = 1` span, with `1`, all two
by two matrices.  So values `T k` for a derivation on the triple which are compatible with these
relations are those of exactly one commutator with a traceless matrix, namely
`-(1/4) ∑ T k U k` (`Matrix.IsQuaternionTriple.commutator_correction`,
`Matrix.IsQuaternionTriple.eq_zero_of_commute`).
-/

open Matrix

noncomputable section

namespace Matrix

/-- Three anticommuting square roots of `-1` with product `1`. -/
structure IsQuaternionTriple (U : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  /-- Each squares to `-1`. -/
  sq : ∀ k, U k * U k = -1
  /-- They anticommute. -/
  anticomm : ∀ j k, j ≠ k → U j * U k = -(U k * U j)
  /-- Their product is `1`. -/
  prod : U 0 * U 1 * U 2 = 1

namespace IsQuaternionTriple

variable {U : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ} (hU : IsQuaternionTriple U)
include hU

/-- The product of the first two is minus the third. -/
theorem mul_zero_one : U 0 * U 1 = -U 2 := by
  have h := congrArg (· * U 2) hU.prod
  simp only [Matrix.mul_assoc, hU.sq] at h
  simpa [Matrix.mul_assoc] using congrArg Neg.neg h

/-- The product of the last two is minus the first. -/
theorem mul_one_two : U 1 * U 2 = -U 0 := by
  have h := congrArg (U 0 * ·) hU.prod
  simp only [← Matrix.mul_assoc, hU.sq] at h
  simpa [Matrix.mul_assoc] using congrArg Neg.neg h

/-- The product of the third and the first is minus the second. -/
theorem mul_two_zero : U 2 * U 0 = -U 1 := by
  calc U 2 * U 0 = -(U 0 * U 1 * U 0) := by rw [hU.mul_zero_one]; simp
    _ = U 0 * U 0 * U 1 := by rw [Matrix.mul_assoc, hU.anticomm 1 0 (by decide)]; simp [Matrix.mul_assoc]
    _ = -U 1 := by rw [hU.sq]; simp

/-- Each of them is traceless. -/
theorem trace_eq_zero (k : Fin 3) : (U k).trace = 0 := by
  have key : ∀ i j, i ≠ j → (U i * U j).trace = 0 := fun i j hij => by
    have h := congrArg Matrix.trace (hU.anticomm i j hij)
    rw [trace_neg, trace_mul_comm (U j)] at h
    linear_combination h / 2
  fin_cases k
  · simpa [hU.mul_one_two] using key 1 2 (by decide)
  · simpa [hU.mul_two_zero] using key 2 0 (by decide)
  · simpa [hU.mul_zero_one] using key 0 1 (by decide)

/-- The product with a second member of the triple is the third up to sign. -/
theorem exists_mul_eq (j k : Fin 3) (hjk : k ≠ j) :
    ∃ l, l ≠ j ∧ l ≠ k ∧ (U j * U k = U l ∨ U j * U k = -U l) := by
  have e01 := hU.mul_zero_one
  have e12 := hU.mul_one_two
  have e20 := hU.mul_two_zero
  have a10 := hU.anticomm 1 0 (by decide)
  have a21 := hU.anticomm 2 1 (by decide)
  have a02 := hU.anticomm 0 2 (by decide)
  fin_cases j <;> fin_cases k
  all_goals first
    | exact absurd rfl hjk
    | (refine ⟨2, by decide, by decide, ?_⟩; simp_all)
    | (refine ⟨1, by decide, by decide, ?_⟩; simp_all)
    | (refine ⟨0, by decide, by decide, ?_⟩; simp_all)

variable (T : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)

/-- The matrix `-(1/4) ∑ T k U k` has the commutators `T k` with the triple, if the values `T k`
respect its relations. -/
theorem commutator_correction
    (hT : ∀ j k, T j * U k + U j * T k + (T k * U j + U k * T j) = 0) (j : Fin 3) :
    (-(1 / 4 : ℂ) • ∑ k, T k * U k) * U j - U j * (-(1 / 4 : ℂ) • ∑ k, T k * U k) = T j := by
  have hs : ∀ k, U k * T k = -(T k * U k) := fun k => by
    have h := hT k k
    have h2 : (2 : ℂ) • (U k * T k + T k * U k) = 0 := by rw [two_smul, ← h]; abel
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  have diag : ∀ k, U k * (T k * U k) - T k * U k * U k = (2 : ℂ) • T k := fun k => by
    rw [← Matrix.mul_assoc, hs, Matrix.neg_mul, Matrix.mul_assoc, hU.sq]
    simp [two_smul]
  have off : ∀ k, k ≠ j → U j * (T k * U k) - T k * U k * U j = T j - U k * T j * U k :=
    fun k hk => by
    have h2 : T k * U j + U j * T k = -(T j * U k + U k * T j) :=
      eq_neg_of_add_eq_zero_left (by rw [← hT j k]; abel)
    calc U j * (T k * U k) - T k * U k * U j
        = (T k * U j + U j * T k) * U k := by
          rw [Matrix.mul_assoc (T k) (U k), hU.anticomm k j hk]; noncomm_ring
      _ = _ := by rw [h2, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc (T j), hU.sq]; simp; abel
  have vanish : ∀ k l, k ≠ j → l ≠ j → k ≠ l → U k * T j * U k + U l * T j * U l = 0 :=
    fun k l hk hl hkl => by
    obtain ⟨l', hl'j, hl'k, hsign⟩ := hU.exists_mul_eq j k hk
    obtain rfl : l' = l := by omega
    have hval : U l' * T j * U l' = U j * U k * T j * (U j * U k) := by
      rcases hsign with h | h <;> simp [h]
    have hc : U k * T j * U j = -(U k * U j * T j) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hs j]; simp
    rw [hval, ← Matrix.mul_assoc (U j * U k * T j), Matrix.mul_assoc (U j) (U k),
      Matrix.mul_assoc (U j) (U k * T j), hc, hU.anticomm k j hk]
    simp only [Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc, hU.sq]
    simp
  have total : U j * (∑ k, T k * U k) - (∑ k, T k * U k) * U j = (4 : ℂ) • T j := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fin.sum_univ_three]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · have v := vanish 1 2 (by decide) (by decide) (by decide)
      rw [diag, off 1 (by decide), off 2 (by decide)]
      linear_combination (norm := module) -v
    · have v := vanish 0 2 (by decide) (by decide) (by decide)
      rw [diag, off 0 (by decide), off 2 (by decide)]
      linear_combination (norm := module) -v
    · have v := vanish 0 1 (by decide) (by decide) (by decide)
      rw [diag, off 0 (by decide), off 1 (by decide)]
      linear_combination (norm := module) -v
  rw [Matrix.smul_mul, Matrix.mul_smul]
  linear_combination (norm := module) (1 / 4 : ℂ) • total

omit hU in
/-- The correction is traceless, if the values `T k` respect the relations. -/
theorem trace_correction
    (hT : ∀ j k, T j * U k + U j * T k + (T k * U j + U k * T j) = 0) :
    (-(1 / 4 : ℂ) • ∑ k, T k * U k).trace = 0 := by
  have h : ∀ k, (T k * U k).trace = 0 := fun k => by
    have h := congrArg Matrix.trace (hT k k)
    simp only [trace_add, trace_mul_comm (U k), trace_zero] at h
    linear_combination h / 4
  simp [trace_sum, h]

/-- `1` and the triple are linearly independent. -/
theorem linearIndependent : LinearIndependent ℂ ![1, U 0, U 1, U 2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_four, Matrix.cons_val] at hc
  have t := congrArg Matrix.trace hc
  simp [hU.trace_eq_zero] at t
  have key : ∀ k, ((c 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + c 1 • U 0 + c 2 • U 1 + c 3 • U 2) *
      U k).trace = 0 := fun k => by rw [hc]; simp
  have z := hU.trace_eq_zero
  have p : ∀ i j, i ≠ j → (U i * U j).trace = 0 := fun i j h => by
    obtain ⟨l, -, -, e | e⟩ := hU.exists_mul_eq i j h.symm <;> simp [e, z]
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  simp [Matrix.add_mul, hU.sq, z, p 1 0 (by decide), p 2 0 (by decide)] at k0
  simp [Matrix.add_mul, hU.sq, z, p 0 1 (by decide), p 2 1 (by decide)] at k1
  simp [Matrix.add_mul, hU.sq, z, p 0 2 (by decide), p 1 2 (by decide)] at k2
  intro i
  fin_cases i <;> simp_all

/-- A traceless matrix which commutes with the triple is zero. -/
theorem eq_zero_of_commute {X : Matrix (Fin 2) (Fin 2) ℂ} (h : ∀ k, X * U k = U k * X)
    (hX : X.trace = 0) : X = 0 := by
  have hspan : Submodule.span ℂ (Set.range ![1, U 0, U 1, U 2]) = ⊤ :=
    hU.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [Module.finrank_matrix])
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (hspan ▸ Submodule.mem_top : X ∈ _)
  simp only [Fin.sum_univ_four, Matrix.cons_val] at hc
  have c0 : c 0 = 0 := by
    rw [← hc] at hX
    simpa [hU.trace_eq_zero] using hX
  have e01 := hU.mul_zero_one
  have e10 : U 1 * U 0 = U 2 := by rw [hU.anticomm 1 0 (by decide), e01, neg_neg]
  have e20 := hU.mul_two_zero
  have e02 : U 0 * U 2 = U 1 := by rw [hU.anticomm 0 2 (by decide), e20, neg_neg]
  have e12 := hU.mul_one_two
  have e21 : U 2 * U 1 = U 0 := by rw [hU.anticomm 2 1 (by decide), e12, neg_neg]
  have h0 := h 0
  have h1 := h 1
  rw [← hc] at h0 h1
  simp only [c0, zero_smul, zero_add, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, hU.sq, e01, e10, e20, e02, e12, e21] at h0 h1
  have li := Fintype.linearIndependent_iff.1 hU.linearIndependent
  have r0 := li ![0, 0, -2 * c 3, 2 * c 2] (by
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    linear_combination (norm := module) h0)
  have r1 := li ![0, 2 * c 3, 0, -2 * c 1] (by
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    linear_combination (norm := module) h1)
  have c2 : c 2 = 0 := by simpa using r0 3
  have c3 : c 3 = 0 := by simpa using r0 2
  have c1 : c 1 = 0 := by simpa using r1 3
  rw [← hc, c0, c1, c2, c3]
  simp

end IsQuaternionTriple

end Matrix
