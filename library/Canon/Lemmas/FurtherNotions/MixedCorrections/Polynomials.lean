/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic.LinearCombination

/-!
# Polynomials in an invertible and a strictly upper triangular matrix of size three

Three one-parameter groups act on the pairs of a matrix `u` and a strictly upper triangular matrix
`Y`: one from the left on `u`, two from the right on `u` and by conjugation on `Y`.  A system of
equations between the derivatives of polynomials along them has no solution, since it would give a
nonzero polynomial that is orthogonal to itself for a definite pairing.

## Main definitions

* `FurtherNotions.MixedCorrections.Poly`: the polynomials, with the derivations `leftTop`, `rightFirst`
  and `rightSecond`.

## Main results

* `FurtherNotions.MixedCorrections.false_of_first` and `false_of_second`.
-/

noncomputable section

open MvPolynomial

namespace FurtherNotions.MixedCorrections

section Pairing

variable {σ : Type} [Fintype σ]

/-- The pairing for which the monomials are orthogonal and the square of a monomial is the product
of the factorials of its exponents. -/
def pairing : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ →ₗ[ℂ] ℂ :=
  ((basisMonomials σ ℂ).constr ℂ).toLinearMap ∘ₗ
    LinearMap.pi fun m => (∏ i, ((m i).factorial : ℂ)) • lcoeff ℂ m

/-- The values of the pairing on monomials. -/
theorem pairing_monomial (Q : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    pairing Q (monomial m 1) = (∏ i, ((m i).factorial : ℂ)) * Q.coeff m := by
  have h := (basisMonomials σ ℂ).constr_basis ℂ
    (LinearMap.pi (fun m => (∏ i, ((m i).factorial : ℂ)) • lcoeff ℂ m) Q) m
  rwa [coe_basisMonomials] at h

/-- The factorials of the exponents after multiplication by a variable. -/
theorem prod_factorial_add (m : σ →₀ ℕ) (i : σ) :
    ∏ j, (((m + Finsupp.single i 1 : σ →₀ ℕ) j).factorial : ℂ) =
      (m i + 1) * ∏ j, ((m j).factorial : ℂ) := by
  classical
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i, ← mul_assoc]
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun j hj => ?_)
  · simp [Nat.factorial_succ]
  · have hj' : j ≠ i := by simpa using hj
    simp [Finsupp.single_eq_of_ne hj']

/-- Multiplication by a variable is adjoint to the derivative. -/
theorem pairing_X_mul (i : σ) (P Q : MvPolynomial σ ℂ) :
    pairing Q (X i * P) = pairing (pderiv i Q) P := by
  refine LinearMap.congr_fun (f := pairing Q ∘ₗ LinearMap.mulLeft ℂ (X i))
    ((basisMonomials σ ℂ).ext fun m => ?_) P
  simp only [coe_basisMonomials, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [X, monomial_mul, one_mul, pairing_monomial, pairing_monomial, coeff_pderiv, add_comm,
    prod_factorial_add]
  ring

/-- The derivative is adjoint to multiplication by a variable. -/
theorem pairing_pderiv (i : σ) (P Q : MvPolynomial σ ℂ) :
    pairing Q (pderiv i P) = pairing (X i * Q) P := by
  classical
  refine LinearMap.congr_fun (f := pairing Q ∘ₗ (pderiv i).toLinearMap)
    ((basisMonomials σ ℂ).ext fun m => ?_) P
  simp only [coe_basisMonomials, LinearMap.comp_apply, Derivation.coeFn_coe]
  rw [pderiv_monomial, pairing_monomial, one_mul, coeff_X_mul']
  by_cases h : m i = 0
  · simp [h]
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + Finsupp.single i 1 :=
      ⟨m - Finsupp.single i 1, (tsub_add_cancel_of_le (by
        simpa [Nat.one_le_iff_ne_zero] using h)).symm⟩
    rw [if_pos (by simp), add_tsub_cancel_right, prod_factorial_add, ← mul_one ((_ : ℕ) : ℂ),
      ← smul_eq_mul, ← smul_monomial, map_smul, pairing_monomial]
    simp
    ring

/-- The pairing is definite on real polynomials. -/
theorem pairing_self_ne_zero {q : MvPolynomial σ ℝ} (hq : q ≠ 0) :
    pairing (map Complex.ofRealHom q) (map Complex.ofRealHom q) ≠ 0 := by
  have h : pairing (map Complex.ofRealHom q) (map Complex.ofRealHom q) =
      ((∑ m ∈ q.support, q.coeff m ^ 2 * ∏ i, ((m i).factorial : ℝ) : ℝ) : ℂ) := by
    conv_lhs => enter [2]; rw [q.as_sum]
    rw [map_sum, map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_monomial, ← mul_one (Complex.ofRealHom _), ← smul_eq_mul, ← smul_monomial, map_smul,
      pairing_monomial, coeff_map]
    simp
    ring
  rw [h, Complex.ofReal_ne_zero]
  refine (Finset.sum_pos (fun m hm => ?_) (support_nonempty.2 hq)).ne'
  have := mem_support_iff.1 hm
  positivity

end Pairing

/-- Polynomials in the entries `u i j` of a matrix of size three and in the entries `y 0 = Y 0 1`,
`y 1 = Y 0 2` and `y 2 = Y 1 2` of a strictly upper triangular matrix `Y`. -/
abbrev Poly := MvPolynomial (Fin 3 × Fin 3 ⊕ Fin 3) ℂ

/-- The entry of the matrix. -/
abbrev u (i j : Fin 3) : Poly := X (Sum.inl (i, j))

/-- The entry of the strictly upper triangular matrix. -/
abbrev y (i : Fin 3) : Poly := X (Sum.inr i)

/-- The determinant of the matrix. -/
def det : Poly := (Matrix.of u).det

/-- `u ↦ (1 - t E₀₂) u`. -/
def leftTop : Derivation ℂ Poly Poly :=
  mkDerivation ℂ (Sum.elim (fun p => if p.1 = 0 then -u 2 p.2 else 0) 0)

/-- `(u, Y) ↦ (u (1 + t E₀₁), (1 - t E₀₁) Y (1 + t E₀₁))`. -/
def rightFirst : Derivation ℂ Poly Poly :=
  mkDerivation ℂ (Sum.elim (fun p => if p.2 = 1 then u p.1 0 else 0)
    fun i => if i = 1 then -y 2 else 0)

/-- `(u, Y) ↦ (u (1 + t E₁₂), (1 - t E₁₂) Y (1 + t E₁₂))`. -/
def rightSecond : Derivation ℂ Poly Poly :=
  mkDerivation ℂ (Sum.elim (fun p => if p.2 = 2 then u p.1 1 else 0)
    fun i => if i = 1 then y 0 else 0)

/-- The numerator of the entry `1 1` of `u Y u⁻¹`. -/
def potentialNum : Poly :=
  u 1 0 * (y 0 * (u 0 0 * u 2 2 - u 0 2 * u 2 0) + y 1 * (u 0 1 * u 2 0 - u 0 0 * u 2 1)) +
    u 1 1 * y 2 * (u 0 1 * u 2 0 - u 0 0 * u 2 1)

theorem leftTop_apply (P : Poly) : leftTop P = -(u 2 0 * pderiv (Sum.inl (0, 0)) P +
    u 2 1 * pderiv (Sum.inl (0, 1)) P + u 2 2 * pderiv (Sum.inl (0, 2)) P) := by
  refine DFunLike.congr_fun (f := leftTop) (g := -(u 2 0 • pderiv (Sum.inl (0, 0)) +
    u 2 1 • pderiv (Sum.inl (0, 1)) + u 2 2 • pderiv (Sum.inl (0, 2))))
    (derivation_ext fun i => ?_) P
  rcases i with ⟨i, j⟩ | i
  · fin_cases i <;> fin_cases j <;> simp [leftTop]
  · simp [leftTop]

theorem rightFirst_apply (P : Poly) : rightFirst P = u 0 0 * pderiv (Sum.inl (0, 1)) P +
    u 1 0 * pderiv (Sum.inl (1, 1)) P + u 2 0 * pderiv (Sum.inl (2, 1)) P -
      y 2 * pderiv (Sum.inr 1) P := by
  refine DFunLike.congr_fun (f := rightFirst) (g := u 0 0 • pderiv (Sum.inl (0, 1)) +
    u 1 0 • pderiv (Sum.inl (1, 1)) + u 2 0 • pderiv (Sum.inl (2, 1)) - y 2 • pderiv (Sum.inr 1))
    (derivation_ext fun i => ?_) P
  rcases i with ⟨i, j⟩ | i
  · fin_cases i <;> fin_cases j <;> simp [rightFirst]
  · fin_cases i <;> simp [rightFirst]

theorem rightSecond_apply (P : Poly) : rightSecond P = u 0 1 * pderiv (Sum.inl (0, 2)) P +
    u 1 1 * pderiv (Sum.inl (1, 2)) P + u 2 1 * pderiv (Sum.inl (2, 2)) P +
      y 0 * pderiv (Sum.inr 1) P := by
  refine DFunLike.congr_fun (f := rightSecond) (g := u 0 1 • pderiv (Sum.inl (0, 2)) +
    u 1 1 • pderiv (Sum.inl (1, 2)) + u 2 1 • pderiv (Sum.inl (2, 2)) + y 0 • pderiv (Sum.inr 1))
    (derivation_ext fun i => ?_) P
  rcases i with ⟨i, j⟩ | i
  · fin_cases i <;> fin_cases j <;> simp [rightSecond]
  · fin_cases i <;> simp [rightSecond]

theorem pairing_mul_pderiv {σ : Type} [Fintype σ] (i j : σ) (P Q : MvPolynomial σ ℂ) :
    pairing Q (X i * pderiv j P) = pairing (X j * pderiv i Q) P := by
  rw [pairing_X_mul, pairing_pderiv]

theorem det_eq : det = u 0 0 * u 1 1 * u 2 2 - u 0 0 * u 1 2 * u 2 1 - u 0 1 * u 1 0 * u 2 2 +
    u 0 1 * u 1 2 * u 2 0 + u 0 2 * u 1 0 * u 2 1 - u 0 2 * u 1 1 * u 2 0 :=
  Matrix.det_fin_three _

/-- The adjoint of the action on the rows kills the determinant and the entries of `Y`. -/
theorem pairing_leftTop (i : Fin 3) (N : ℕ) (P : Poly) :
    pairing (y i * det ^ N) (leftTop P) = 0 := by
  let D : Derivation ℂ Poly Poly := u 0 0 • pderiv (Sum.inl (2, 0)) +
    u 0 1 • pderiv (Sum.inl (2, 1)) + u 0 2 • pderiv (Sum.inl (2, 2))
  have hD : D det = 0 := by
    rw [det_eq]
    simp [D]
    ring
  have hD' : D (y i * det ^ N) = 0 := by
    rw [D.leibniz, D.leibniz_pow, hD]
    simp [D]
  rw [leftTop_apply, map_neg, map_add, map_add, pairing_mul_pderiv, pairing_mul_pderiv,
    pairing_mul_pderiv, ← LinearMap.add_apply, ← map_add, ← LinearMap.add_apply, ← map_add,
    neg_eq_zero]
  exact (congrArg (pairing · P) hD').trans (by simp)

theorem pairing_rightFirst (N : ℕ) (P : Poly) :
    pairing (y 2 * det ^ N) (rightFirst P) = -pairing (y 1 * det ^ N) P := by
  let D : Derivation ℂ Poly Poly := u 0 1 • pderiv (Sum.inl (0, 0)) +
    u 1 1 • pderiv (Sum.inl (1, 0)) + u 2 1 • pderiv (Sum.inl (2, 0)) - y 1 • pderiv (Sum.inr 2)
  have hD : D det = 0 := by
    rw [det_eq]
    simp [D]
    ring
  have hD' : D (y 2 * det ^ N) = -(y 1 * det ^ N) := by
    rw [D.leibniz, D.leibniz_pow, hD]
    simp [D, mul_comm]
  rw [rightFirst_apply, map_sub, map_add, map_add, pairing_mul_pderiv, pairing_mul_pderiv,
    pairing_mul_pderiv, pairing_mul_pderiv, ← LinearMap.add_apply, ← map_add,
    ← LinearMap.add_apply, ← map_add, ← LinearMap.sub_apply, ← map_sub]
  exact (congrArg (pairing · P) hD').trans (by simp)

theorem pairing_rightSecond (N : ℕ) (P : Poly) :
    pairing (y 0 * det ^ N) (rightSecond P) = pairing (y 1 * det ^ N) P := by
  let D : Derivation ℂ Poly Poly := u 0 2 • pderiv (Sum.inl (0, 1)) +
    u 1 2 • pderiv (Sum.inl (1, 1)) + u 2 2 • pderiv (Sum.inl (2, 1)) + y 1 • pderiv (Sum.inr 0)
  have hD : D det = 0 := by
    rw [det_eq]
    simp [D]
    ring
  have hD' : D (y 0 * det ^ N) = y 1 * det ^ N := by
    rw [D.leibniz, D.leibniz_pow, hD]
    simp [D, mul_comm]
  rw [rightSecond_apply, map_add, map_add, map_add, pairing_mul_pderiv, pairing_mul_pderiv,
    pairing_mul_pderiv, pairing_mul_pderiv, ← LinearMap.add_apply, ← map_add,
    ← LinearMap.add_apply, ← map_add, ← LinearMap.add_apply, ← map_add]
  exact congrArg (pairing · P) hD'

/-- No polynomials solve these two equations. -/
theorem false_of_primitive {k : ℂ} (hk : k ≠ 0) {N : ℕ} {a b c : Poly}
    (h₁ : leftTop b - rightFirst a = k • (y 2 * det ^ N)) (h₂ : leftTop c = rightSecond a) :
    False := by
  have e₁ := congrArg (pairing (y 2 * det ^ N)) h₁
  have e₂ := congrArg (pairing (y 0 * det ^ N)) h₂
  rw [pairing_leftTop, pairing_rightSecond] at e₂
  rw [map_sub, pairing_leftTop, pairing_rightFirst, ← e₂, neg_zero, sub_zero, map_smul] at e₁
  let q : MvPolynomial (Fin 3 × Fin 3 ⊕ Fin 3) ℝ :=
    X (Sum.inr 2) * (Matrix.of fun i j => X (Sum.inl (i, j))).det ^ N
  have hq : map Complex.ofRealHom q = y 2 * det ^ N := by
    simp [q, det, Matrix.det_fin_three]
  refine pairing_self_ne_zero (q := q) (fun h0 => ?_)
    (hq ▸ (smul_eq_zero.1 e₁.symm).resolve_left hk)
  have h := congrArg (eval (Sum.elim (fun p => if p.1 = p.2 then 1 else 0) 1)) h0
  simp [q, Matrix.det_fin_three] at h

/-! ### Division by the entries -/

/-- Two variables generate a prime ideal that no other variable is in. -/
theorem exists_eq_of_X_mul {σ : Type} {i j k : σ} (hj : i ≠ j) (hk : i ≠ k)
    {g p q : MvPolynomial σ ℂ} (h : X i * g = X j * p + X k * q) :
    ∃ s t, g = X j * s + X k * t := by
  classical
  have hg : g ∈ Ideal.span (X '' ({j, k} : Set σ)) := by
    rw [mem_ideal_span_X_image]
    intro m hm
    have h' : X i * g ∈ Ideal.span (X '' ({j, k} : Set σ)) := by
      rw [h, Set.image_pair]
      exact Ideal.mem_span_pair.2 ⟨p, q, by ring⟩
    rw [mem_ideal_span_X_image] at h'
    obtain ⟨l, hl, hml⟩ := h' (Finsupp.single i 1 + m) (by
      rwa [mem_support_iff, coeff_X_mul, ← mem_support_iff])
    refine ⟨l, hl, fun h0 => hml ?_⟩
    have hil : l ≠ i := by
      rcases hl with rfl | rfl
      exacts [hj.symm, hk.symm]
    simp [h0, Finsupp.single_eq_of_ne hil]
  rw [Set.image_pair] at hg
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.1 hg
  exact ⟨s, t, by rw [← hst]; ring⟩

/-- A variable generates a prime ideal that no other variable is in. -/
theorem exists_eq_X_mul {σ : Type} {i j : σ} (hij : i ≠ j) {p q : MvPolynomial σ ℂ}
    (h : X j * p = X i * q) : ∃ r, p = X i * r :=
  (X_prime.dvd_or_dvd (Dvd.intro _ h.symm)).resolve_left fun h' => hij (X_dvd_X.1 h')

theorem leftTop_X (i : Fin 3 × Fin 3 ⊕ Fin 3) : leftTop (X i) =
    Sum.elim (fun p => if p.1 = 0 then -u 2 p.2 else 0) 0 i :=
  mkDerivation_X _ _ _

theorem rightFirst_X (i : Fin 3 × Fin 3 ⊕ Fin 3) : rightFirst (X i) =
    Sum.elim (fun p => if p.2 = 1 then u p.1 0 else 0) (fun i => if i = 1 then -y 2 else 0) i :=
  mkDerivation_X _ _ _

theorem rightSecond_X (i : Fin 3 × Fin 3 ⊕ Fin 3) : rightSecond (X i) =
    Sum.elim (fun p => if p.2 = 2 then u p.1 1 else 0) (fun i => if i = 1 then y 0 else 0) i :=
  mkDerivation_X _ _ _

theorem leftTop_det : leftTop det = 0 := by
  rw [det_eq]
  simp [leftTop_X]
  ring

theorem rightFirst_det : rightFirst det = 0 := by
  rw [det_eq]
  simp [rightFirst_X]
  ring

theorem rightSecond_det : rightSecond det = 0 := by
  rw [det_eq]
  simp [rightSecond_X]
  ring

theorem leftTop_rightFirst (P : Poly) : leftTop (rightFirst P) = rightFirst (leftTop P) := by
  rw [← sub_eq_zero, ← Derivation.commutator_apply]
  refine DFunLike.congr_fun (f := ⁅leftTop, rightFirst⁆) (g := 0) (derivation_ext fun i => ?_) P
  rcases i with ⟨i, j⟩ | i
  · fin_cases i <;> fin_cases j <;>
      simp [Derivation.commutator_apply, leftTop_X, rightFirst_X]
  · fin_cases i <;> simp [Derivation.commutator_apply, leftTop_X, rightFirst_X]

theorem leftTop_rightSecond (P : Poly) : leftTop (rightSecond P) = rightSecond (leftTop P) := by
  rw [← sub_eq_zero, ← Derivation.commutator_apply]
  refine DFunLike.congr_fun (f := ⁅leftTop, rightSecond⁆) (g := 0) (derivation_ext fun i => ?_) P
  rcases i with ⟨i, j⟩ | i
  · fin_cases i <;> fin_cases j <;>
      simp [Derivation.commutator_apply, leftTop_X, rightSecond_X]
  · fin_cases i <;> simp [Derivation.commutator_apply, leftTop_X, rightSecond_X]

/-- The system after division by the entry `2 0`, which the three derivations kill. -/
theorem false_of_divided {i : Fin 3 × Fin 3 ⊕ Fin 3} (hi : Sum.inl (2, 0) ≠ i) {k : ℂ} (hk : k ≠ 0)
    {N : ℕ} {t a b c xl yl x₁ y₁ x₂ y₂ : Poly}
    (hl : u 2 0 * xl + X i * yl = u 2 0 * a + X i * leftTop t)
    (h₁ : u 2 0 * x₁ + X i * y₁ =
      u 2 0 * b + X i * (rightFirst t + k • (u 0 0 * (y 2 * det ^ N))))
    (h₂ : u 2 0 * x₂ + X i * y₂ = u 2 0 * c + X i * rightSecond t)
    (hc₁ : leftTop y₁ = rightFirst yl) (hc₂ : leftTop y₂ = rightSecond yl) : False := by
  obtain ⟨dl, hdl⟩ := exists_eq_X_mul hi (p := leftTop t - yl) (q := xl - a)
    (by linear_combination -hl)
  obtain ⟨d₁, hd₁⟩ := exists_eq_X_mul hi
    (p := rightFirst t + k • (u 0 0 * (y 2 * det ^ N)) - y₁) (q := x₁ - b)
    (by linear_combination -h₁)
  obtain ⟨d₂, hd₂⟩ := exists_eq_X_mul hi (p := rightSecond t - y₂) (q := x₂ - c)
    (by linear_combination -h₂)
  have e₁ : leftTop (rightFirst t) - k • (u 2 0 * (y 2 * det ^ N)) - leftTop y₁ =
      u 2 0 * leftTop d₁ := by
    have h := congrArg leftTop hd₁
    simp [leftTop_det, leftTop_X] at h
    rw [smul_eq_C_mul] at h ⊢
    linear_combination h
  have e₂ : leftTop (rightSecond t) - leftTop y₂ = u 2 0 * leftTop d₂ := by
    have h := congrArg leftTop hd₂
    simpa [leftTop_X] using h
  have e₃ : rightFirst (leftTop t) - rightFirst yl = u 2 0 * rightFirst dl := by
    have h := congrArg rightFirst hdl
    simpa [rightFirst_X] using h
  have e₄ : rightSecond (leftTop t) - rightSecond yl = u 2 0 * rightSecond dl := by
    have h := congrArg rightSecond hdl
    simpa [rightSecond_X] using h
  refine false_of_primitive (neg_ne_zero.2 hk) (N := N) (a := dl) (b := d₁) (c := d₂)
    (mul_left_cancel₀ (X_ne_zero (Sum.inl (2, 0))) ?_)
    (mul_left_cancel₀ (X_ne_zero (Sum.inl (2, 0))) ?_)
  · rw [mul_sub, ← e₁, ← e₃, hc₁, leftTop_rightFirst, neg_smul, mul_neg, mul_smul_comm]
    ring
  · rw [← e₂, ← e₄, hc₂, leftTop_rightSecond]

/-- Case `t = (1,0)`, `w = (2,1)`. -/
theorem false_of_first {N : ℕ} {f b₁ b₂ xl yl x₁ y₁ x₂ y₂ : Poly}
    (h : u 1 0 * f + u 2 0 * b₁ + u 2 1 * b₂ = -(det ^ N * potentialNum))
    (hl : leftTop f = u 2 0 * xl + u 2 1 * yl)
    (h₁ : rightFirst f = u 2 0 * x₁ + u 2 1 * y₁)
    (h₂ : rightSecond f = u 2 0 * x₂ + u 2 1 * y₂)
    (hc₁ : leftTop y₁ = rightFirst yl) (hc₂ : leftTop y₂ = rightSecond yl) : False := by
  obtain ⟨s, t, hf⟩ := exists_eq_of_X_mul (i := Sum.inl (1, 0)) (j := Sum.inl (2, 0))
    (k := Sum.inl (2, 1)) (by simp) (by simp) (g := f + det ^ N * (y 0 * (u 0 0 * u 2 2 -
      u 0 2 * u 2 0) + y 1 * (u 0 1 * u 2 0 - u 0 0 * u 2 1)))
    (p := -(b₁ + det ^ N * (u 1 1 * y 2 * u 0 1))) (q := -(b₂ - det ^ N * (u 1 1 * y 2 * u 0 0)))
    (by rw [potentialNum] at h; linear_combination h)
  refine false_of_divided (i := Sum.inl (2, 1)) (k := -1) (by simp) (by simp) (N := N) (t := t)
    (a := leftTop s) (b := rightFirst s + t + det ^ N * u 0 1 * y 2) (c := rightSecond s)
    (xl := xl) (x₁ := x₁) (x₂ := x₂) ?_ ?_ ?_ hc₁ hc₂
  · have e := congrArg leftTop hf
    simp [leftTop_det, leftTop_X, hl] at e
    linear_combination e
  · have e := congrArg rightFirst hf
    simp [rightFirst_det, rightFirst_X, h₁] at e
    rw [neg_one_smul]
    linear_combination e
  · have e := congrArg rightSecond hf
    simp [rightSecond_det, rightSecond_X, h₂] at e
    linear_combination e

/-- Case `t = (2,1)`, `w = (1,0)`. -/
theorem false_of_second {N : ℕ} {f b₁ b₂ xl yl x₁ y₁ x₂ y₂ : Poly}
    (h : u 2 1 * f + u 2 0 * b₁ + u 1 0 * b₂ = -(det ^ N * potentialNum))
    (hl : leftTop f = u 2 0 * xl + u 1 0 * yl)
    (h₁ : rightFirst f = u 2 0 * x₁ + u 1 0 * y₁)
    (h₂ : rightSecond f = u 2 0 * x₂ + u 1 0 * y₂)
    (hc₁ : leftTop y₁ = rightFirst yl) (hc₂ : leftTop y₂ = rightSecond yl) : False := by
  obtain ⟨s, t, hf⟩ := exists_eq_of_X_mul (i := Sum.inl (2, 1)) (j := Sum.inl (2, 0))
    (k := Sum.inl (1, 0)) (by simp) (by simp) (g := f - det ^ N * (u 1 1 * u 0 0 * y 2))
    (p := -(b₁ + det ^ N * (u 1 1 * y 2 * u 0 1))) (q := -(b₂ + det ^ N * (y 0 * (u 0 0 * u 2 2 -
      u 0 2 * u 2 0) + y 1 * (u 0 1 * u 2 0 - u 0 0 * u 2 1))))
    (by rw [potentialNum] at h; linear_combination h)
  refine false_of_divided (i := Sum.inl (1, 0)) (k := 1) (by simp) (by simp) (N := N) (t := t)
    (a := leftTop s - det ^ N * u 1 1 * y 2) (b := rightFirst s) (c := rightSecond s)
    (xl := xl) (x₁ := x₁) (x₂ := x₂) ?_ ?_ ?_ hc₁ hc₂
  · have e := congrArg leftTop hf
    simp [leftTop_det, leftTop_X, hl] at e
    linear_combination e
  · have e := congrArg rightFirst hf
    simp [rightFirst_det, rightFirst_X, h₁] at e
    rw [one_smul]
    linear_combination e
  · have e := congrArg rightSecond hf
    simp [rightSecond_det, rightSecond_X, h₂] at e
    linear_combination e

end FurtherNotions.MixedCorrections
