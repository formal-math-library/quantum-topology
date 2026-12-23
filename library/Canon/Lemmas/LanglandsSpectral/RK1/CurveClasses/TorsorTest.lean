import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The functions on an affine torsor over two charts

Let two algebras of functions `A₁`, `A₂` in a field `K` be glued along `τ ∈ A₁`, `τ⁻¹ ∈ A₂`, as for
the charts of a curve where a rational function `τ` is regular and where its inverse is.  Their
affine test algebra is the algebra of the bundle of complements of `τ` in the projective line: the
polynomials with coefficients in `A₁` whose rewriting in the other coordinate has coefficients in
`A₂`.  The element `-τ X` and its complement cut out two opens which map to the two charts, and an
element that is the ratio of units on the two opens is the ratio of units on the two charts.

Original citation: Jouanolou, Une suite exacte de Mayer-Vietoris en K-théorie algébrique.
See more: Asok and Østvær, A^1-homotopy theory and contractible varieties: a survey,
arXiv:1903.07851, Lemma 3.1.4, Example 3.1.6 (after Jouanolou, 1973); Asok, The Jouanolou-Thomason
homotopy lemma, Remark 4.4; Brenner, Vector bundles and ideal closure operations, Definition 2.4.

## Main definitions

* `LanglandsSpectral.CurveClasses.testAlgebra A₁ A₂ τ`, with `testElement τ`.

## Main results

* `exists_mul_pow_mem_testAlgebra`, `exists_mul_pow_mem_testAlgebra'`: the opens map to the charts.
* `exists_units_of_ratio`: ratios of units upstairs are ratios of units of the charts.
-/

noncomputable section

open Polynomial

namespace LanglandsSpectral.CurveClasses

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The polynomials with coefficients in a subalgebra. -/
def coeffsIn (A : Subalgebra k K) : Subalgebra k K[X] where
  carrier := {P | ∀ i, P.coeff i ∈ A}
  mul_mem' {P Q} hP hQ i := by
    rw [coeff_mul]
    exact sum_mem fun x _ => mul_mem (hP x.1) (hQ x.2)
  add_mem' {P Q} hP hQ i := by
    rw [coeff_add]
    exact add_mem (hP i) (hQ i)
  algebraMap_mem' c i := by
    rw [IsScalarTower.algebraMap_apply k K K[X], Polynomial.algebraMap_eq, coeff_C]
    split_ifs with h
    · exact A.algebraMap_mem c
    · exact zero_mem A

variable (A₁ A₂ : Subalgebra k K) (τ : K)

/-- The change to the coordinate of the second chart. -/
def flipCoord : K[X] →ₐ[K] K[X] :=
  aeval (-C (τ⁻¹ ^ 2) * X - C τ⁻¹)

/-- The functions on the affine torsor. -/
def testAlgebra : Subalgebra k K[X] :=
  coeffsIn A₁ ⊓ (coeffsIn A₂).comap ((flipCoord τ).restrictScalars k)

/-- The element cutting out the open over the second chart. -/
def testElement : K[X] :=
  -C τ * X

variable {A₁ A₂ τ}

/-- Membership in the test algebra, coefficient by coefficient in both coordinates. -/
theorem mem_testAlgebra_iff {P : K[X]} :
    P ∈ testAlgebra A₁ A₂ τ ↔
      (∀ i, P.coeff i ∈ A₁) ∧ ∀ i, (flipCoord τ P).coeff i ∈ A₂ :=
  Iff.rfl

/-- Constants in a subalgebra. -/
theorem C_mem_coeffsIn {A : Subalgebra k K} {x : K} (hx : x ∈ A) : C x ∈ coeffsIn A := fun i => by
  rw [coeff_C]
  split_ifs
  · exact hx
  · exact zero_mem A

/-- The variable has coefficients in every subalgebra. -/
theorem X_mem_coeffsIn (A : Subalgebra k K) : X ∈ coeffsIn A := fun i => by
  rw [coeff_X]
  split_ifs
  · exact one_mem A
  · exact zero_mem A

/-- The element in the second coordinate. -/
theorem flipCoord_testElement (hτ : τ ≠ 0) :
    flipCoord τ (testElement τ) = C τ⁻¹ * X + 1 := by
  have h : C τ * C τ⁻¹ = (1 : K[X]) := by rw [← map_mul, mul_inv_cancel₀ hτ, map_one]
  simp only [flipCoord, testElement, map_mul, map_neg, aeval_C, aeval_X, algebraMap_eq, map_pow]
  linear_combination (C τ⁻¹ * X + 1) * h

/-- The complement in the second coordinate. -/
theorem flipCoord_one_sub_testElement (hτ : τ ≠ 0) :
    flipCoord τ (1 - testElement τ) = -C τ⁻¹ * X := by
  rw [map_sub, map_one, flipCoord_testElement hτ]
  ring

/-- The element lies in the algebra. -/
theorem testElement_mem (hτ : τ ≠ 0) (h₁ : τ ∈ A₁) (h₂ : τ⁻¹ ∈ A₂) :
    testElement τ ∈ testAlgebra A₁ A₂ τ :=
  ⟨mul_mem (neg_mem (C_mem_coeffsIn h₁)) (X_mem_coeffsIn A₁), by
    change flipCoord τ (testElement τ) ∈ coeffsIn A₂
    rw [flipCoord_testElement hτ]
    exact add_mem (mul_mem (C_mem_coeffsIn h₂) (X_mem_coeffsIn A₂)) (one_mem _)⟩

/-- **The open where the complement is a unit maps to the first chart.** -/
theorem exists_mul_pow_mem_testAlgebra (hτ : τ ≠ 0) (h₁ : τ ∈ A₁) {x : K} (hx : x ∈ A₁)
    {n : ℕ} (hn : x * τ⁻¹ ^ n ∈ A₂) :
    C x * (1 - testElement τ) ^ n ∈ testAlgebra A₁ A₂ τ :=
  ⟨mul_mem (C_mem_coeffsIn hx)
      (pow_mem (sub_mem (one_mem _) (mul_mem (neg_mem (C_mem_coeffsIn h₁)) (X_mem_coeffsIn A₁))) n),
    by
      change flipCoord τ (C x * (1 - testElement τ) ^ n) ∈ coeffsIn A₂
      rw [map_mul, map_pow, flipCoord_one_sub_testElement hτ, flipCoord, aeval_C, algebraMap_eq,
        show C x * (-C τ⁻¹ * X) ^ n = C (x * τ⁻¹ ^ n) * (-X) ^ n by
          rw [map_mul, map_pow, mul_assoc, ← mul_pow, neg_mul, mul_neg]]
      exact mul_mem (C_mem_coeffsIn hn) (pow_mem (neg_mem (X_mem_coeffsIn A₂)) n)⟩

/-- **The open where the element is a unit maps to the second chart.** -/
theorem exists_mul_pow_mem_testAlgebra' (hτ : τ ≠ 0) (h₂ : τ⁻¹ ∈ A₂) {y : K} (hy : y ∈ A₂)
    {n : ℕ} (hn : y * τ ^ n ∈ A₁) :
    C y * testElement τ ^ n ∈ testAlgebra A₁ A₂ τ :=
  ⟨by
    rw [show C y * testElement τ ^ n = C (y * τ ^ n) * (-X) ^ n by
      rw [map_mul, map_pow, mul_assoc, ← mul_pow, testElement, neg_mul, mul_neg]]
    exact mul_mem (C_mem_coeffsIn hn) (pow_mem (neg_mem (X_mem_coeffsIn A₁)) n), by
      change flipCoord τ (C y * testElement τ ^ n) ∈ coeffsIn A₂
      rw [map_mul, map_pow, flipCoord_testElement hτ, flipCoord, aeval_C, algebraMap_eq]
      exact mul_mem (C_mem_coeffsIn hy)
        (pow_mem (add_mem (mul_mem (C_mem_coeffsIn h₂) (X_mem_coeffsIn A₂)) (one_mem _)) n)⟩

/-- A divisor of a power of a linear polynomial is a constant times a power. -/
theorem exists_eq_C_mul_pow {E P Q : K[X]} (hE : E.degree = 1) {N : ℕ} (h : P * Q = E ^ N) :
    ∃ (j : ℕ) (c : K), c ≠ 0 ∧ P = C c * E ^ j := by
  have hp : Prime E := (irreducible_of_degree_eq_one hE).prime
  obtain ⟨j, -, u, hu⟩ := (dvd_prime_pow hp N).1 ⟨Q, h.symm⟩
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.1 (u⁻¹).isUnit
  exact ⟨j, c, hc.ne_zero, by rw [hcu, ← hu]; simp [mul_comm]⟩

/-- **Ratios of units upstairs are ratios of units of the charts.** -/
theorem exists_units_of_ratio (hτ : τ ≠ 0) {c : K} {P Q P' Q' : K[X]}
    (hP : P ∈ testAlgebra A₁ A₂ τ) (hQ : Q ∈ testAlgebra A₁ A₂ τ)
    (hP' : P' ∈ testAlgebra A₁ A₂ τ) (hQ' : Q' ∈ testAlgebra A₁ A₂ τ) {N M a b : ℕ}
    (hPQ : P * Q = (1 - testElement τ) ^ N) (hPQ' : P' * Q' = testElement τ ^ M)
    (heq : C c * P' * (1 - testElement τ) ^ a = P * testElement τ ^ b) :
    ∃ r s : K, r ∈ A₁ ∧ r⁻¹ ∈ A₁ ∧ s ∈ A₂ ∧ s⁻¹ ∈ A₂ ∧ r ≠ 0 ∧ s ≠ 0 ∧ c * s = r := by
  have he : testElement τ = C (-τ) * X := by rw [testElement, map_neg]
  have he₀ : (testElement τ).eval 0 = 0 := by simp [testElement]
  have hd : (testElement τ).degree = 1 := by rw [he, degree_C_mul_X (neg_ne_zero.2 hτ)]
  have hd' : (1 - testElement τ).degree = 1 := by
    rw [degree_sub_eq_right_of_degree_lt] <;> simp [hd]
  obtain ⟨j, r, hr, hPr⟩ := exists_eq_C_mul_pow hd' hPQ
  obtain ⟨i, s, hs, hPs⟩ := exists_eq_C_mul_pow hd hPQ'
  have hr₁ : r = P.coeff 0 := by simp [coeff_zero_eq_eval_zero, hPr, he₀]
  have hr₂ : r⁻¹ = Q.coeff 0 := by
    have h := congrArg (eval 0) hPQ
    simp only [eval_mul, eval_pow, eval_sub, eval_one, he₀, sub_zero, one_pow, eval_C, hPr,
      mul_one] at h
    rw [coeff_zero_eq_eval_zero]
    exact inv_eq_of_mul_eq_one_right h
  have hflip : (flipCoord τ (testElement τ)).eval 0 = 1 := by
    simp [flipCoord_testElement hτ]
  have hs₁ : s = (flipCoord τ P').coeff 0 := by
    rw [coeff_zero_eq_eval_zero, hPs, map_mul, map_pow, eval_mul, eval_pow, hflip, one_pow,
      mul_one, flipCoord, aeval_C, algebraMap_eq, eval_C]
  have hs₂ : s⁻¹ = (flipCoord τ Q').coeff 0 := by
    have h := congrArg (fun R => (flipCoord τ R).eval 0) hPQ'
    simp only [map_mul, map_pow, eval_mul, eval_pow, hflip, one_pow,
      ← coeff_zero_eq_eval_zero, ← hs₁] at h
    exact inv_eq_of_mul_eq_one_right h
  refine ⟨r, s, hr₁ ▸ hP.1 0, hr₂ ▸ hQ.1 0, hs₁ ▸ hP'.2 0, hs₂ ▸ hQ'.2 0, hr, hs, ?_⟩
  rw [hPr, hPs] at heq
  -- compare the orders at zero, then evaluate there
  have hu : ∀ (n : ℕ) (x : K), (C x * (1 - testElement τ) ^ n).eval 0 = x := fun n x => by
    simp [he₀]
  have hib : i = b := by
    by_contra hne
    have hne' := congrArg (rootMultiplicity 0) heq
    have hm : ∀ (x : K) (n l : ℕ), x ≠ 0 → rootMultiplicity 0
        (C x * testElement τ ^ n * (1 - testElement τ) ^ l) = n := fun x n l hx => by
      have hnz : C x * (1 - testElement τ) ^ l * C ((-τ) ^ n) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (C_ne_zero.2 hx) (pow_ne_zero _ fun h => by simp [h] at hd'))
          (C_ne_zero.2 (pow_ne_zero _ (neg_ne_zero.2 hτ)))
      rw [show C x * testElement τ ^ n * (1 - testElement τ) ^ l =
        (C x * (1 - testElement τ) ^ l * C ((-τ) ^ n)) * (X - C 0) ^ n by
          rw [he, mul_pow, map_pow, map_zero, sub_zero]; ring,
        rootMultiplicity_mul_X_sub_C_pow hnz, rootMultiplicity_eq_zero, zero_add]
      simp [he₀, hx, hτ]
    have hc : c ≠ 0 := by
      rintro rfl
      have h0 := heq
      rw [map_zero, zero_mul, zero_mul] at h0
      exact mul_ne_zero (mul_ne_zero (C_ne_zero.2 hr) (pow_ne_zero j fun h => by simp [h] at hd'))
        (pow_ne_zero b fun h => by simp [h] at hd) h0.symm
    rw [show C c * (C s * testElement τ ^ i) * (1 - testElement τ) ^ a =
        C (c * s) * testElement τ ^ i * (1 - testElement τ) ^ a by rw [map_mul]; ring,
      show C r * (1 - testElement τ) ^ j * testElement τ ^ b =
        C r * testElement τ ^ b * (1 - testElement τ) ^ j by ring,
      hm _ _ _ (mul_ne_zero hc hs), hm _ _ _ hr] at hne'
    exact hne hne'
  subst hib
  have h := mul_right_cancel₀ (pow_ne_zero i fun h => by simp [h] at hd)
    (show C (c * s) * (1 - testElement τ) ^ a * testElement τ ^ i =
      C r * (1 - testElement τ) ^ j * testElement τ ^ i by rw [← heq, map_mul]; ring)
  simpa [hu, he₀] using congrArg (eval 0) h

end LanglandsSpectral.CurveClasses
