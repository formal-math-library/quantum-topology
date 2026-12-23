/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Lie/Sl2.lean
  Copyright (c) 2024 Oliver Nash. Authors: Oliver Nash
-/
/-
`sl₂`-triples and copies of `su(2)` in Lie algebras of matrices.
-/
import Canon.Lemmas.Gauge.IntegralLattice
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.Matrix

/-!
# `sl₂`-triples and copies of `su(2)` in Lie algebras of matrices

* `IsSl2Triple.exists_int_of_lie_eq_smul`: the eigenvalues of `h` in a finite-dimensional
  representation of an `sl₂` triple are integers.
* `Gauge.isSl2Triple_of_su2Triple`: three complex matrices with `⁅X₁, X₂⁆ = X₃`,
  `⁅X₂, X₃⁆ = X₁`, `⁅X₃, X₁⁆ = X₂` and `X₃ ≠ 0`, which span a copy of `su(2)`, give the `sl₂`
  triple `h = -2 i X₃`, `e = X₁ - i X₂`, `f = -X₁ - i X₂`.
* `Gauge.map_conj_eq_self_of_forall_exp`: a matrix `X` has real entries when the matrices
  `exp (t X)` have.
-/

open scoped Matrix.Norms.L2Operator
open Matrix LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In a finite-dimensional representation of an `sl₂` triple over a field of characteristic
zero, every eigenvalue of `h` is an integer. -/
theorem IsSl2Triple.exists_int_of_lie_eq_smul {R L M : Type*} [Field R] [CharZero R] [LieRing L]
    [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [FiniteDimensional R M] {h e f : L} (t : IsSl2Triple h e f) {m : M} (hm : m ≠ 0) {μ : R}
    (hμ : ⁅h, m⁆ = μ • m) : ∃ z : ℤ, μ = z := by
  let evals (n : ℕ) : R := μ + 2 * (n : R)
  let e_vecs (n : ℕ) : M := ((toEnd R L M e) ^ n) m
  have h_exists_zero : ∃ k, e_vecs k = 0 := by
    by_contra! contra
    have h_inj : Function.Injective evals := fun a b hab ↦ by
      simpa [evals, add_right_inj, mul_eq_mul_left_iff, Nat.cast_inj] using hab
    have aux (ν : Set.range evals) :
        (toEnd R L M h).HasEigenvector ν (e_vecs ν.property.choose) := by
      set n := ν.property.choose
      refine ⟨?_, contra n⟩
      rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply, ← ν.property.choose_spec]
      exact t.lie_h_pow_toEnd_e hμ n
    have _i := ((toEnd R L M h).eigenvectors_linearIndependent (Set.range evals) _ aux).finite
    exact (Set.infinite_range_of_injective h_inj) (Set.toFinite _)
  obtain ⟨n, hn_ne, hn_zero⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hm h_exists_zero
  have P : t.HasPrimitiveVectorWith (e_vecs n) (evals n) :=
    { ne_zero := hn_ne
      lie_h := t.lie_h_pow_toEnd_e hμ n
      lie_e := by rwa [IsSl2Triple.lie_e_pow_toEnd_e n] }
  obtain ⟨N, hN⟩ := P.exists_nat
  refine ⟨N - 2 * n, ?_⟩
  push_cast
  simp only [evals] at hN
  linear_combination hN

namespace Gauge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Three complex matrices with `⁅X₁, X₂⁆ = X₃`, `⁅X₂, X₃⁆ = X₁`, `⁅X₃, X₁⁆ = X₂` and `X₃ ≠ 0`
give the `sl₂` triple `h = -2 i X₃`, `e = X₁ - i X₂`, `f = -X₁ - i X₂`. -/
theorem isSl2Triple_of_su2Triple {X₁ X₂ X₃ : Matrix n n ℂ} (h12 : ⁅X₁, X₂⁆ = X₃)
    (h23 : ⁅X₂, X₃⁆ = X₁) (h31 : ⁅X₃, X₁⁆ = X₂) (h0 : X₃ ≠ 0) :
    IsSl2Triple ((-2 * Complex.I) • X₃) (X₁ - Complex.I • X₂) (-X₁ - Complex.I • X₂) where
  h_ne_zero := by
    intro h
    rcases smul_eq_zero.mp h with h | h
    · simp at h
    · exact h0 h
  lie_e_f := by
    have h21 : ⁅X₂, X₁⁆ = -X₃ := by rw [← lie_skew, h12]
    simp only [sub_lie, lie_sub, lie_neg, lie_smul, smul_lie, lie_self, h12, h21]
    module
  lie_h_e_nsmul := by
    have h32 : ⁅X₃, X₂⁆ = -X₁ := by rw [← lie_skew, h23]
    simp only [lie_sub, lie_smul, smul_lie, h31, h32, smul_neg, smul_smul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [show Complex.I * (-2 * Complex.I) = 2 by linear_combination (-2 : ℂ) * hI]
    module
  lie_h_f_nsmul := by
    have h32 : ⁅X₃, X₂⁆ = -X₁ := by rw [← lie_skew, h23]
    simp only [lie_sub, lie_neg, lie_smul, smul_lie, h31, h32, smul_neg, smul_smul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [show Complex.I * (-2 * Complex.I) = 2 by linear_combination (-2 : ℂ) * hI]
    module

/-- If `exp (t X)` has real entries for every real `t`, then `X` has real entries. -/
theorem map_conj_eq_self_of_forall_exp {X : Matrix n n ℂ}
    (hX : ∀ t : ℝ, (NormedSpace.exp (t • X)).map (starRingEnd ℂ) = NormedSpace.exp (t • X)) :
    X.map (starRingEnd ℂ) = X := by
  have hmap : ∀ Y : Matrix n n ℂ, Y.map (starRingEnd ℂ) = Yᴴᵀ := by
    intro Y
    ext i j
    simp
  have hfg : ∀ t : ℝ, NormedSpace.exp (t • X.map (starRingEnd ℂ)) = NormedSpace.exp (t • X) := by
    intro t
    have h1 : t • X.map (starRingEnd ℂ) = (t • X).map (starRingEnd ℂ) := by
      ext i j
      simp
    rw [h1, hmap, Matrix.exp_transpose, Matrix.exp_conjTranspose, ← hmap, hX t]
  have hf : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X.map (starRingEnd ℂ)))
      (X.map (starRingEnd ℂ)) 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (X.map (starRingEnd ℂ)) (0 : ℝ)
  have hg : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have hfg' : (fun t : ℝ => NormedSpace.exp (t • X.map (starRingEnd ℂ))) =
      fun t : ℝ => NormedSpace.exp (t • X) := funext hfg
  rw [hfg'] at hf
  exact hg.unique hf |>.symm

end Gauge
