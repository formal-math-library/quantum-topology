import Canon.Lemmas.FurtherTheorems.KnotsQuivers.PhaseFamily

/-!
# The monomials with phases from which all others are built
-/

open Finset QuiverSeries

namespace FurtherTheorems.KnotsQuivers

variable {ι : Type*} [Fintype ι] {K : Type*} [Field K] {q b : K}

/-- The phases of a monomial, rewritten. -/
theorem IsPhaseMonomial.congr {φ ψ : ι → ZMod 4} {μ : (ι → ℕ) → K}
    (hμ : IsPhaseMonomial q b φ μ) (h : φ = ψ) : IsPhaseMonomial q b ψ μ := h ▸ hμ

/-- The inverse of a monomial has the opposite phases. -/
theorem IsPhaseMonomial.fun_inv {φ : ι → ZMod 4} {μ : (ι → ℕ) → K} (hμ : IsPhaseMonomial q b φ μ) :
    IsPhaseMonomial q b (-φ) fun d => (μ d)⁻¹ := by
  obtain ⟨x, y, C, hC, hφ, h⟩ := hμ
  refine ⟨-x, -y, -C, hC.neg, fun i => ?_, fun d => ?_⟩
  · simp only [Pi.neg_apply, Matrix.neg_apply, ← hφ i]
    push_cast
    ring
  · simp only [h, mul_inv, ← zpow_neg, Pi.neg_apply, Matrix.neg_apply, neg_mul, sum_neg_distrib]

variable [DecidableEq ι]

/-- A power of `-q` with one coordinate as exponent. -/
theorem isPhaseMonomial_neg (i : ι) :
    IsPhaseMonomial q b (-Pi.single i 1) fun d : ι → ℕ => (-q) ^ d i := by
  refine ⟨Pi.single i 1, 0, 0, Matrix.isSymm_zero, fun j => ?_, fun d => ?_⟩
  · rw [Pi.neg_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  · simp [Pi.single_apply]

/-- A power of `b` with one coordinate as exponent. -/
theorem isPhaseMonomial_base (i : ι) :
    IsPhaseMonomial q b 0 fun d : ι → ℕ => b ^ d i := by
  refine ⟨0, Pi.single i 1, 0, Matrix.isSymm_zero, fun j => by simp, fun d => ?_⟩
  simp [Pi.single_apply]

/-- A power of `q` with the square of a coordinate as exponent. -/
theorem isPhaseMonomial_sq (i : ι) :
    IsPhaseMonomial q b (Pi.single i 1) fun d : ι → ℕ => q ^ d i ^ 2 := by
  refine ⟨0, 0, Matrix.single i i 1, Matrix.transpose_single .., fun j => ?_, fun d => ?_⟩
  · by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · have h : ∑ k, ∑ l, (Matrix.single i i (1 : ℤ) k l) * (d k : ℤ) * (d l : ℤ) = (d i ^ 2 : ℕ) := by
      simp [Matrix.single_apply, ite_and, sq]
    simp only [h, zpow_natCast]
    simp

/-- A power of `q` with a doubled product of two coordinates as exponent. -/
theorem isPhaseMonomial_twoMul (i j : ι) :
    IsPhaseMonomial q b (fun k => if i = k ∧ j = k then 2 else 0)
      fun d : ι → ℕ => q ^ (2 * d i * d j) := by
  refine ⟨0, 0, Matrix.single i j 1 + Matrix.single j i 1, ?_, fun k => ?_, fun d => ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single,
      add_comm]
  · by_cases h1 : i = k <;> by_cases h2 : j = k <;> simp [h1, h2]
  · have h : ∑ k, ∑ l, (Matrix.single i j (1 : ℤ) k l + Matrix.single j i 1 k l) * (d k : ℤ) *
        (d l : ℤ) = (2 * d i * d j : ℕ) := by
      simp [Matrix.single_apply, ite_and, add_mul, sum_add_distrib]
      ring
    simp only [Matrix.add_apply, h, zpow_natCast]
    simp

end FurtherTheorems.KnotsQuivers
