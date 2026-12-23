import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Star.Module
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Tauto

/-!
# Complex spans of skew-adjoint elements, polynomials in an operator, spectral idempotents

Let `𝔸` be a complex algebra with a star operation (the matrices, or a product of matrix
algebras) and `L` a real subspace of skew-adjoint elements, for instance the Lie algebra of a
closed group of unitary matrices. The real structure of `𝔸` is the one that its complex
structure gives. An element of `L` is filtered by applying a polynomial in a conjugation that
preserves `L`: the result lies in the complex span of `L`, and in `L` when it is skew-adjoint.

* `exists_eq_add_I_smul_of_mem_span`, `mem_of_mem_span_of_star_eq_neg`: the complex span of `L`
  is `L + i L`, and its skew-adjoint elements lie in `L`.
* `aeval_apply_of_apply_eq_smul`, `aeval_apply_mem`: a polynomial in an endomorphism acts on an
  eigenvector by its value at the eigenvalue, and preserves the subspaces that the endomorphism
  preserves.
* `conjMap`: the map `X ↦ S X S'` as a complex linear endomorphism of `𝔸`.
* `spectral_of_aeval_eq_zero`: when `S` is annihilated by a product `∏ (X - μ j)` of distinct
  linear factors, the values `Q j` at `S` of the Lagrange basis polynomials are orthogonal
  idempotents with sum `1` and `S = ∑ μ j • Q j`; then `S Q j = μ j Q j` (`mul_spectral`).
-/

namespace JonesRep

open Polynomial

section Skew

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸]

/-- An element of the complex span of a real subspace `L` is `Y₁ + i Y₂` with `Y₁`, `Y₂` in
`L`. -/
theorem exists_eq_add_I_smul_of_mem_span {L : Submodule ℝ 𝔸} {Z : 𝔸}
    (hZ : Z ∈ Submodule.span ℂ (L : Set 𝔸)) :
    ∃ Y₁ ∈ L, ∃ Y₂ ∈ L, Z = Y₁ + Complex.I • Y₂ := by
  induction hZ using Submodule.span_induction with
  | mem x hx => exact ⟨x, hx, 0, L.zero_mem, by rw [smul_zero, add_zero]⟩
  | zero => exact ⟨0, L.zero_mem, 0, L.zero_mem, by rw [smul_zero, add_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    exact ⟨a + c, L.add_mem ha hc, b + d, L.add_mem hb hd, by rw [smul_add]; abel⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    refine ⟨c.re • a - c.im • b, L.sub_mem (L.smul_mem _ ha) (L.smul_mem _ hb),
      c.im • a + c.re • b, L.add_mem (L.smul_mem _ ha) (L.smul_mem _ hb), ?_⟩
    rw [← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul]
    have h1 : c = (c.re : ℂ) + Complex.I * (c.im : ℂ) := by
      rw [mul_comm]
      exact (Complex.re_add_im c).symm
    have h2 : c * Complex.I = -(c.im : ℂ) + Complex.I * (c.re : ℂ) := by
      conv_lhs => rw [h1]
      rw [add_mul, mul_right_comm, Complex.I_mul_I]
      ring
    rw [smul_add, smul_smul, h2, smul_add, smul_smul, smul_smul]
    nth_rewrite 1 [h1]
    module

variable [StarRing 𝔸] [StarModule ℂ 𝔸]

/-- Let `L` be a real subspace of skew-adjoint elements. A skew-adjoint element of the complex
span of `L` lies in `L`. -/
theorem mem_of_mem_span_of_star_eq_neg {L : Submodule ℝ 𝔸} (hskew : ∀ X ∈ L, star X = -X)
    {Z : 𝔸} (hZ : Z ∈ Submodule.span ℂ (L : Set 𝔸)) (hZs : star Z = -Z) : Z ∈ L := by
  obtain ⟨Y₁, h1, Y₂, h2, rfl⟩ := exists_eq_add_I_smul_of_mem_span hZ
  rw [star_add, star_smul, hskew Y₁ h1, hskew Y₂ h2, Complex.star_def, Complex.conj_I, smul_neg,
    neg_smul, neg_neg, neg_add] at hZs
  have h3 : Complex.I • Y₂ + Complex.I • Y₂ = 0 := by
    rw [add_right_inj] at hZs
    nth_rewrite 2 [hZs]
    exact add_neg_cancel _
  have h4 : Complex.I • Y₂ = 0 := by
    have := congrArg (fun W => (2⁻¹ : ℂ) • W) h3
    simp only [smul_zero] at this
    rw [← two_smul ℂ (Complex.I • Y₂), smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul]
      at this
    exact this
  rw [h4, add_zero]
  exact h1

end Skew

section Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A polynomial in an endomorphism acts on a vector `x` with `T x = c • x` by its value at
`c`. -/
theorem aeval_apply_of_apply_eq_smul {T : Module.End ℂ V} {c : ℂ} {x : V} (h : T x = c • x)
    (p : ℂ[X]) : aeval T p x = p.eval c • x := by
  have hn : ∀ n : ℕ, (T ^ n) x = c ^ n • x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Module.End.mul_apply, h, map_smul, ih, smul_smul, pow_succ']
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, eval_add, add_smul]
  | monomial n a =>
    rw [aeval_monomial, eval_monomial, Module.algebraMap_end_eq_smul_id, Module.End.mul_apply,
      hn, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]

/-- A polynomial in an endomorphism preserves every subspace that the endomorphism
preserves. -/
theorem aeval_apply_mem {M : Submodule ℂ V} {T : Module.End ℂ V} (hT : ∀ x ∈ M, T x ∈ M)
    (p : ℂ[X]) {x : V} (hx : x ∈ M) : aeval T p x ∈ M := by
  have hn : ∀ n : ℕ, ∀ y ∈ M, (T ^ n) y ∈ M := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih => intro y hy; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hT y hy)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact M.add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial, Module.algebraMap_end_eq_smul_id, Module.End.mul_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
    exact M.smul_mem _ (hn n x hx)

end Polynomial

section Conjugation

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸]

/-- The conjugation `X ↦ S X S'` as a complex linear map. -/
def conjMap (S S' : 𝔸) : Module.End ℂ 𝔸 :=
  (LinearMap.mulLeft ℂ S).comp (LinearMap.mulRight ℂ S')

theorem conjMap_apply (S S' X : 𝔸) : conjMap S S' X = S * X * S' := by
  simp [conjMap, mul_assoc]

end Conjugation

section Spectral

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S : 𝔸} {μ : ι → ℂ} {Q : ι → 𝔸}

/-- For `S = ∑ μ j • Q j` with orthogonal idempotents `Q j`: `S Q j = μ j Q j`. -/
theorem mul_spectral (hQ : ∀ j k, Q j * Q k = if j = k then Q j else 0)
    (hS : S = ∑ j, μ j • Q j) (j : ι) : S * Q j = μ j • Q j := by
  rw [hS, Finset.sum_mul]
  simp only [smul_mul_assoc, hQ, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]

/-- A polynomial in `S` acts on the left of an element `E` with `S E = c E` by its value at
`c`. -/
theorem aeval_mul_of_mul_eq_smul {c : ℂ} {E : 𝔸} (h : S * E = c • E) (f : ℂ[X]) :
    aeval S f * E = f.eval c • E := by
  have h1 : Algebra.lmul ℂ 𝔸 S E = c • E := h
  have h2 := aeval_apply_of_apply_eq_smul h1 f
  rwa [aeval_algHom_apply] at h2

/-- The Lagrange basis polynomial at the node `μ j`, multiplied by `X - μ j`, is a multiple of
the product of all the factors `X - μ i`. -/
theorem X_sub_C_mul_basis (μ : ι → ℂ) (j : ι) :
    (X - C (μ j)) * Lagrange.basis Finset.univ μ j =
      C (∏ i ∈ Finset.univ.erase j, (μ j - μ i)⁻¹) * ∏ i, (X - C (μ i)) := by
  rw [Lagrange.basis]
  simp only [Lagrange.basisDivisor]
  rw [Finset.prod_mul_distrib, ← map_prod, mul_left_comm,
    Finset.mul_prod_erase Finset.univ (fun i => X - C (μ i)) (Finset.mem_univ j)]

/-- **Spectral idempotents.** An element `S` of a complex algebra that is annihilated by a
product `∏ (X - μ j)` of distinct linear factors is `∑ μ j • Q j` for orthogonal idempotents
`Q j` with sum `1`, the values at `S` of the Lagrange basis polynomials. -/
theorem spectral_of_aeval_eq_zero [Nonempty ι] (hinj : Function.Injective μ)
    (h : aeval S (∏ j, (X - C (μ j))) = 0) :
    (∀ j k, aeval S (Lagrange.basis Finset.univ μ j) * aeval S (Lagrange.basis Finset.univ μ k) =
      if j = k then aeval S (Lagrange.basis Finset.univ μ j) else 0) ∧
    ∑ j, aeval S (Lagrange.basis Finset.univ μ j) = 1 ∧
    S = ∑ j, μ j • aeval S (Lagrange.basis Finset.univ μ j) := by
  have hSQ : ∀ j, S * aeval S (Lagrange.basis Finset.univ μ j) =
      μ j • aeval S (Lagrange.basis Finset.univ μ j) := by
    intro j
    have h1 := congrArg (aeval S) (X_sub_C_mul_basis μ j)
    rw [map_mul, map_mul, h, mul_zero, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h1
    exact h1
  have hsum : ∑ j, aeval S (Lagrange.basis Finset.univ μ j) = 1 := by
    rw [← map_sum, Lagrange.sum_basis hinj.injOn Finset.univ_nonempty, map_one]
  refine ⟨fun j k => ?_, hsum, ?_⟩
  · rw [aeval_mul_of_mul_eq_smul (hSQ k)]
    by_cases hjk : j = k
    · subst hjk
      rw [Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ j), one_smul, if_pos rfl]
    · rw [Lagrange.eval_basis_of_ne hjk (Finset.mem_univ k), zero_smul, if_neg hjk]
  · conv_lhs => rw [← mul_one S, ← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hSQ j

end Spectral

end JonesRep
