/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Instances.Matrix

/-!
# Symmetric powers of matrices

A square matrix acts on the polynomials by linear substitution.  In the basis of the monomials of
degree `N` this gives its symmetric power, a homomorphism of monoids.

## Main definitions

* `KTheory.CompactThom.linSub`: the linear substitution;
* `KTheory.CompactThom.symPow`: the symmetric power in the basis of the monomials.
-/

noncomputable section

open MvPolynomial

namespace KTheory.CompactThom

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exponents of the monomials of degree `N`. -/
abbrev Exponent (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) : Type _ :=
  {a : ι →₀ ℕ // a ∈ (Finset.univ : Finset ι).finsuppAntidiag N}

/-- The exponents have the degree `N`. -/
theorem mem_exponent_iff {N : ℕ} {a : ι →₀ ℕ} :
    a ∈ (Finset.univ : Finset ι).finsuppAntidiag N ↔ a.degree = N := by
  rw [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  simp

omit [DecidableEq ι] in
/-- The linear substitution of a matrix: the variable `X i` goes to the column `i`. -/
def linSub (g : Matrix ι ι ℂ) : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  aeval fun i => ∑ j, C (g j i) * X j

omit [DecidableEq ι] in
/-- The substitution of a variable. -/
@[simp]
theorem linSub_X (g : Matrix ι ι ℂ) (i : ι) : linSub g (X i) = ∑ j, C (g j i) * X j :=
  aeval_X _ _

omit [DecidableEq ι] in
/-- Substitutions compose. -/
theorem linSub_mul (g h : Matrix ι ι ℂ) : linSub (g * h) = (linSub g).comp (linSub h) := by
  refine algHom_ext fun i => ?_
  simp only [linSub_X, AlgHom.comp_apply, map_sum, map_mul, algHom_C, algebraMap_eq,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The identity matrix substitutes nothing. -/
theorem linSub_one : linSub (1 : Matrix ι ι ℂ) = AlgHom.id ℂ _ := by
  refine algHom_ext fun i => ?_
  rw [linSub_X, AlgHom.id_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Matrix.one_apply_ne h]
  · simp

omit [DecidableEq ι] in
/-- Substitutions keep the degree. -/
theorem isHomogeneous_linSub {N : ℕ} (g : Matrix ι ι ℂ) {p : MvPolynomial ι ℂ}
    (hp : p.IsHomogeneous N) : (linSub g p).IsHomogeneous N := by
  have h := hp.aeval (S := ℂ) (n := 1) (fun i => ∑ j, C (g j i) * X j) fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
  rwa [one_mul] at h

/-- A homogeneous polynomial is the sum of its monomials. -/
theorem sum_monomial_coeff {N : ℕ} {p : MvPolynomial ι ℂ} (hp : p.IsHomogeneous N) :
    ∑ b : Exponent ι N, monomial b.1 (p.coeff b.1) = p := by
  conv_rhs => rw [p.as_sum]
  rw [Finset.sum_coe_sort ((Finset.univ : Finset ι).finsuppAntidiag N)
    fun b => monomial b (p.coeff b)]
  refine (Finset.sum_subset (fun b hb => ?_) fun b _ hb => ?_).symm
  · by_contra h
    exact mem_support_iff.1 hb (hp.coeff_eq_zero fun h' => h (mem_exponent_iff.2 h'))
  · rw [notMem_support_iff.1 hb, monomial_zero]

variable (N : ℕ)

/-- **The symmetric power** of a matrix in the basis of the monomials. -/
def symPow : Matrix ι ι ℂ →* Matrix (Exponent ι N) (Exponent ι N) ℂ where
  toFun g := Matrix.of fun b a => (linSub g (monomial a.1 1)).coeff b.1
  map_one' := by
    ext b a
    rw [Matrix.of_apply, linSub_one, AlgHom.id_apply, coeff_monomial, Matrix.one_apply]
    exact if_congr (eq_comm.trans Subtype.ext_iff.symm) rfl rfl
  map_mul' g h := by
    ext c a
    have hp : (linSub h (monomial a.1 1)).IsHomogeneous N :=
      isHomogeneous_linSub h (isHomogeneous_monomial _ (mem_exponent_iff.1 a.2))
    rw [Matrix.of_apply, linSub_mul, AlgHom.comp_apply, ← sum_monomial_coeff hp, map_sum, coeff_sum,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.of_apply, Matrix.of_apply, mul_comm, ← smul_eq_mul, ← coeff_smul, ← map_smul,
      smul_monomial, smul_eq_mul, mul_one]

/-- The entries of a symmetric power. -/
theorem symPow_apply (g : Matrix ι ι ℂ) (b a : Exponent ι N) :
    symPow N g b a = (linSub g (monomial a.1 1)).coeff b.1 := rfl

omit [DecidableEq ι] in
/-- The coefficients of a substituted polynomial depend continuously on the matrix. -/
theorem continuous_coeff_linSub (p : MvPolynomial ι ℂ) :
    ∀ b : ι →₀ ℕ, Continuous fun g : Matrix ι ι ℂ => (linSub g p).coeff b := by
  classical
  induction p using MvPolynomial.induction_on with
  | C z => intro b; simp only [algHom_C]; exact continuous_const
  | add p q hp hq => intro b; simp only [map_add, coeff_add]; exact (hp b).add (hq b)
  | mul_X p i hp =>
    intro b
    have hX : ∀ c, Continuous fun g : Matrix ι ι ℂ => (linSub g (X i)).coeff c := fun c => by
      simp only [linSub_X, coeff_sum, coeff_C_mul]
      exact continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem j i).mul continuous_const
    simp only [map_mul, coeff_mul]
    exact continuous_finsetSum _ fun x _ => (hp x.1).mul (hX x.2)

/-- The symmetric power is continuous. -/
theorem continuous_symPow : Continuous (symPow (ι := ι) N) :=
  continuous_matrix fun b _ => continuous_coeff_linSub _ b.1

/-- The symmetric power of a diagonal matrix. -/
theorem symPow_diagonal (d : ι → ℂ) :
    symPow N (Matrix.diagonal d) = Matrix.diagonal fun a : Exponent ι N => ∏ i, d i ^ a.1 i := by
  ext b a
  have hX : ∀ i, linSub (Matrix.diagonal d) (X i) = C (d i) * X i := fun i => by
    rw [linSub_X, Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [Matrix.diagonal_apply_ne _ h]
    · simp
  have h : linSub (Matrix.diagonal d) (monomial a.1 1) = monomial a.1 (∏ i, d i ^ a.1 i) := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_prod]
    simp only [map_pow, hX, mul_pow, Finset.prod_mul_distrib]
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_prod]
    simp only [map_pow]
  rw [symPow_apply, h, coeff_monomial, Matrix.diagonal_apply]
  by_cases hab : b = a
  · subst hab
    simp
  · rw [if_neg fun h => hab (Subtype.ext h.symm), if_neg hab]

end KTheory.CompactThom

end
