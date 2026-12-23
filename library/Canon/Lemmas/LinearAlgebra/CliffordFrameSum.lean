/-
The sum over a Clifford frame of conjugates, and the closed form of its connection matrices.
-/
import Canon.Lemmas.LinearAlgebra.CliffordFrameFour

/-!
# Sums over a Clifford frame in dimension four

For a Clifford frame `P` the sum `∑ₐ Pₐᴴ X Pₐ` is `2 trace X`.  So the pair `(ω, η)` with
`η Pₐ - Pₐ ω = Rₐ` and `trace ω = τ` is
`ω = ½ (τ + trace (P₀ᴴ R₀)) - ¼ ∑ₐ Pₐᴴ Rₐ`, `η = (R₀ + P₀ ω) P₀ᴴ`.
-/

open Matrix

noncomputable section

namespace Matrix

variable {U : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ} {P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ}

/-- The sum of the conjugates of a matrix by a quaternionic triple. -/
theorem IsQuaternionTriple.sum_mul_mul (hU : IsQuaternionTriple U)
    (Y : Matrix (Fin 2) (Fin 2) ℂ) : ∑ k, U k * Y * U k = Y - (2 * Y.trace) • 1 := by
  have hspan : Submodule.span ℂ (Set.range ![1, U 0, U 1, U 2]) = ⊤ :=
    hU.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [Module.finrank_matrix])
  have hY : Y ∈ Submodule.span ℂ (Set.range ![1, U 0, U 1, U 2]) := hspan ▸ Submodule.mem_top
  induction hY using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, ha, hb, trace_add]
    module
  | smul c a _ ha =>
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, ha, trace_smul, smul_eq_mul]
    module
  | mem a ha =>
    obtain ⟨r, rfl⟩ := ha
    have key : ∀ j k, k ≠ j → U k * U j * U k = U j := fun j k h => by
      rw [hU.anticomm k j h, Matrix.neg_mul, Matrix.mul_assoc, hU.sq, Matrix.mul_neg, Matrix.mul_one,
        neg_neg]
    have same : ∀ j, U j * U j * U j = -U j := fun j => by rw [hU.sq, Matrix.neg_mul, Matrix.one_mul]
    fin_cases r
    · simp only [Fin.zero_eta, Matrix.cons_val, Fin.sum_univ_three, Matrix.mul_one, hU.sq, trace_one,
        Fintype.card_fin]
      module
    all_goals
      simp [Fin.sum_univ_three, hU.trace_eq_zero, key, same]

namespace IsCliffordFrameFour

/-- The sum of the conjugates of a matrix by a Clifford frame is twice its trace. -/
theorem sum_conjTranspose_mul_mul (hP : IsCliffordFrameFour P) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ a, (P a)ᴴ * X * P a = (2 * X.trace) • 1 := by
  set U : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun k => (P 0)ᴴ * P k.succ with hU
  have hq : IsQuaternionTriple U := hP.isQuaternionTriple
  set Y : Matrix (Fin 2) (Fin 2) ℂ := (P 0)ᴴ * X * P 0 with hY
  have hs : ∀ k : Fin 3, (P k.succ)ᴴ * P 0 = -U k := fun k =>
    eq_neg_of_add_eq_zero_left ((hP.rel k.succ 0).trans (if_neg (Fin.succ_ne_zero k)))
  have hk : ∀ k : Fin 3, (P k.succ)ᴴ * X * P k.succ = -(U k * Y * U k) := fun k => by
    calc (P k.succ)ᴴ * X * P k.succ
        = (P k.succ)ᴴ * P 0 * ((P 0)ᴴ * X * P 0) * ((P 0)ᴴ * P k.succ) := by
          simp only [Matrix.mul_assoc, hP.cancel]
      _ = _ := by rw [hs, ← hY, Matrix.neg_mul, Matrix.neg_mul]
  have ht : Y.trace = X.trace := by
    rw [hY, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP.mul_conjTranspose, Matrix.one_mul]
  rw [Fin.sum_univ_succ, ← hY, Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib,
    hq.sum_mul_mul, ht]
  abel

end IsCliffordFrameFour

/-- The connection matrices of unitary `Pₐ` with `∑ₐ Pₐᴴ X Pₐ = 2 trace X`, given by the values
`η Pₐ - Pₐ ω` and the trace of `ω`. -/
theorem eq_of_sum_conjTranspose_mul_mul (hu : ∀ a, (P a)ᴴ * P a = 1)
    (hsum : ∀ X, ∑ a, (P a)ᴴ * X * P a = (2 * X.trace) • 1)
    {ω η : Matrix (Fin 2) (Fin 2) ℂ} {R : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ a, η * P a - P a * ω = R a) :
    ω = (1 / 2 * (ω.trace + ((P 0)ᴴ * R 0).trace) : ℂ) • 1 - (1 / 4 : ℂ) • ∑ a, (P a)ᴴ * R a ∧
      η = (R 0 + P 0 * ω) * (P 0)ᴴ := by
  have hη : η = (R 0 + P 0 * ω) * (P 0)ᴴ := by
    rw [← h 0, sub_add_cancel, Matrix.mul_assoc, mul_eq_one_comm.1 (hu 0), Matrix.mul_one]
  have ht : η.trace = ω.trace + ((P 0)ᴴ * R 0).trace := by
    rw [hη, Matrix.trace_mul_comm, Matrix.mul_add, trace_add, ← Matrix.mul_assoc, hu,
      Matrix.one_mul, add_comm]
  have hR : ∑ a, (P a)ᴴ * R a = (2 * η.trace) • 1 - (4 : ℂ) • ω := by
    rw [← hsum η, ← Finset.sum_congr rfl fun a _ => congrArg ((P a)ᴴ * ·) (h a)]
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hu, Matrix.one_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  refine ⟨?_, hη⟩
  rw [hR, ht]
  module

end Matrix
