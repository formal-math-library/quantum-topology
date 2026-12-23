/-
Alternating polynomials are multiples of the Vandermonde product.
-/
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# The Vandermonde product

A polynomial in `n` variables that changes sign when two variables are exchanged is a multiple of
the product `∏ (X j - X i)` over the pairs `i < j`, so a homogeneous one of lower degree is zero.

## Main definitions and results

* `SlTrace.vandermondeProd`
* `SlTrace.vandermondeProd_dvd`
* `SlTrace.eq_zero_of_antisymmetric_of_degree_lt`
-/

noncomputable section

open Finset MvPolynomial

namespace SlTrace

variable {n : ℕ} {K : Type*} [CommRing K]

variable (n) in
/-- The pairs `i < j`. -/
def orderedPairs : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 < p.2

variable (n K) in
/-- The product of the differences of the variables. -/
def vandermondeProd : MvPolynomial (Fin n) K :=
  ∏ p ∈ orderedPairs n, (X p.2 - X p.1)

theorem vandermondeProd_eq_prod_Ioi :
    vandermondeProd n K = ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i) := by
  rw [vandermondeProd, orderedPairs, Finset.prod_filter, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter]
  exact prod_congr (by ext j; simp) fun _ _ => rfl

/-- A polynomial is congruent to its substitution of one variable for another modulo their
difference. -/
theorem sub_dvd_sub_update (i j : Fin n) (p : MvPolynomial (Fin n) K) :
    (X i - X j) ∣ p - aeval (Function.update X i (X j)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p k hp =>
    rw [map_mul, aeval_X]
    rcases eq_or_ne k i with rfl | hk
    · rw [Function.update_self, show p * X k - aeval (Function.update X k (X j)) p * X j =
        (p - aeval (Function.update X k (X j)) p) * X k +
          aeval (Function.update X k (X j)) p * (X k - X j) by ring]
      exact dvd_add (hp.mul_right _) (dvd_mul_left _ _)
    · rw [Function.update_of_ne hk, ← sub_mul]
      exact hp.mul_right _

/-- A difference of variables divides what vanishes when they are identified. -/
theorem sub_dvd_iff {i j : Fin n} (hij : i ≠ j) (p : MvPolynomial (Fin n) K) :
    (X i - X j : MvPolynomial (Fin n) K) ∣ p ↔
      aeval (R := K) (Function.update (X : Fin n → MvPolynomial (Fin n) K) i (X j)) p = 0 := by
  refine ⟨fun ⟨q, hq⟩ => ?_, fun h => ?_⟩
  · simp [hq, Function.update_of_ne hij.symm]
  · simpa [h] using sub_dvd_sub_update i j p

variable [IsDomain K]

theorem sub_ne_zero_of_ne {i j : Fin n} (hij : i ≠ j) :
    (X i - X j : MvPolynomial (Fin n) K) ≠ 0 :=
  sub_ne_zero.2 (X_injective.ne hij)

/-- A difference of two variables is prime. -/
theorem prime_sub {i j : Fin n} (hij : i ≠ j) :
    Prime (X i - X j : MvPolynomial (Fin n) K) := by
  refine (Ideal.span_singleton_prime (sub_ne_zero_of_ne hij)).1 ?_
  have h : Ideal.span {X i - X j} =
      RingHom.ker (aeval (R := K) (Function.update (X : Fin n → MvPolynomial (Fin n) K) i (X j))) :=
    Ideal.ext fun p => by rw [Ideal.mem_span_singleton, RingHom.mem_ker, sub_dvd_iff hij]
  rw [h]
  exact RingHom.ker_isPrime _

theorem vandermondeProd_ne_zero : vandermondeProd n K ≠ 0 :=
  prod_ne_zero_iff.2 fun _ hp =>
    sub_ne_zero_of_ne (mem_filter.1 hp).2.ne'

omit [IsDomain K] in
/-- The degree of the product is the number of pairs. -/
theorem isHomogeneous_vandermondeProd :
    (vandermondeProd n K).IsHomogeneous (orderedPairs n).card := by
  rw [card_eq_sum_ones]
  exact IsHomogeneous.prod _ _ _ fun p _ => (isHomogeneous_X K _).sub (isHomogeneous_X K _)

variable [CharZero K] [UniqueFactorizationMonoid K]

/-- **An alternating polynomial is a multiple of the Vandermonde product.** -/
theorem vandermondeProd_dvd {p : MvPolynomial (Fin n) K}
    (h : ∀ i j, i ≠ j → rename (Equiv.swap i j) p = -p) : vandermondeProd n K ∣ p := by
  refine Finset.prod_dvd_of_isRelPrime ?_ fun q hq => ?_
  · intro a ha b hb hab
    have ha' : a.1 < a.2 := (mem_filter.1 ha).2
    have hb' : b.1 < b.2 := (mem_filter.1 hb).2
    refine ((prime_sub ha'.ne').irreducible.isRelPrime_iff_not_dvd).2 fun hd => ?_
    rw [sub_dvd_iff ha'.ne', map_sub, aeval_X, aeval_X, sub_eq_zero] at hd
    simp only [Function.update_apply] at hd
    split_ifs at hd <;> have hx := X_injective hd <;>
      first
        | exact hb'.ne' hx
        | exact hab (Prod.ext (by omega) (by omega))
  · have hq' : q.2 ≠ q.1 := (mem_filter.1 hq).2.ne'
    rw [sub_dvd_iff hq']
    set f := aeval (R := K) (Function.update (X : Fin n → MvPolynomial (Fin n) K) q.2 (X q.1))
    have hf : ∀ r : MvPolynomial (Fin n) K, f (rename (Equiv.swap q.2 q.1) r) = f r := fun r => by
      simp only [f, aeval_rename]
      refine congrArg (fun g => aeval g r) (funext fun k => ?_)
      simp only [Function.comp_apply, Equiv.swap_apply_def, Function.update_apply]
      split_ifs <;> simp_all
    have e := hf p
    rw [h _ _ hq', map_neg, neg_eq_iff_add_eq_zero, ← two_mul] at e
    exact (mul_eq_zero.1 e).resolve_left two_ne_zero

/-- An alternating homogeneous polynomial of low degree is zero. -/
theorem eq_zero_of_antisymmetric_of_degree_lt {p : MvPolynomial (Fin n) K} {k : ℕ}
    (h : ∀ i j, i ≠ j → rename (Equiv.swap i j) p = -p) (hp : p.IsHomogeneous k)
    (hk : k < (orderedPairs n).card) : p = 0 := by
  by_contra h0
  obtain ⟨q, hq⟩ := vandermondeProd_dvd h
  have hq0 : q ≠ 0 := fun e => h0 (by rw [hq, e, mul_zero])
  have hd := congrArg totalDegree hq
  rw [totalDegree_mul_of_isDomain vandermondeProd_ne_zero hq0, hp.totalDegree h0,
    isHomogeneous_vandermondeProd.totalDegree vandermondeProd_ne_zero] at hd
  omega

end SlTrace

end
