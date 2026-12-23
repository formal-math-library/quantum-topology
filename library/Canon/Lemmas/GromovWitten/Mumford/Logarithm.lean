/-
The exponents of an exponential sequence.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.TaylorPart
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.ExpSeq

/-!
# Logarithms of sequences

A sequence `e` with `e 0 = 1` in an algebra over `ℂ` is that of the coefficients of a unique
exponential `exp (∑ s_i t^(i+1) / (i+1))`.  For the Chern classes of a bundle the exponents are, up
to signs and factorials, the Chern characters.

## Main definitions

* `GromovWitten.logSeq e`: the exponents `s`.

## Main results

* `GromovWitten.isExpSeq_logSeq`, `GromovWitten.eq_logSeq_of_isExpSeq`: existence, uniqueness.
* `GromovWitten.map_logSeq`, `GromovWitten.logSeq_mul`: homomorphisms and products.
* `GromovWitten.eq_aeval_chernClassPolynomial`: a sequence with odd logarithm is given by the
  polynomials for the classes `λ_j`.
-/

open Finset MvPolynomial StableMappingClass.Recon
open scoped Nat

noncomputable section

namespace GromovWitten

section Ring

variable {R S : Type*} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S] {s e f : ℕ → R}

/-- The exponents of the exponential with the coefficients `e`. -/
def logSeq (e : ℕ → R) (m : ℕ) : R :=
  ((m + 1 : ℕ) : ℂ) • e (m + 1) - ∑ i : Fin m, logSeq e i * e (m - i)

omit [Algebra ℂ R] in
/-- The sum in the recursion of an exponential with its last term apart. -/
theorem sum_antidiagonal_eq_add (s e : ℕ → R) (m : ℕ) :
    ∑ p ∈ antidiagonal m, s p.1 * e p.2 = ∑ i : Fin m, s i * e (m - i) + s m * e 0 := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ fun i j => s i * e j, sum_range_succ, Nat.sub_self,
    Fin.sum_univ_eq_sum_range fun i => s i * e (m - i)]

/-- **Existence of the logarithm.** -/
theorem isExpSeq_logSeq (he : e 0 = 1) : IsExpSeq (logSeq e) e where
  zero := he
  succ m := by
    have : logSeq e m = ((m + 1 : ℕ) : ℂ) • e (m + 1) - ∑ i : Fin m, logSeq e i * e (m - i) := by
      rw [logSeq]
    rw [sum_antidiagonal_eq_add, he, mul_one, this, add_sub_cancel]

/-- **Uniqueness of the logarithm.** -/
theorem eq_logSeq_of_isExpSeq (h : IsExpSeq s e) : s = logSeq e := by
  refine funext fun m => ?_
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have := h.succ m
  rw [sum_antidiagonal_eq_add, h.zero, mul_one, sum_congr rfl fun i _ => by rw [ih i i.2]] at this
  rw [logSeq, this, add_sub_cancel_left]

/-- Homomorphisms respect logarithms. -/
theorem map_logSeq (F : R →ₐ[ℂ] S) {f : ℕ → S} (he : e 0 = 1) (hf : ∀ j, F (e j) = f j) (m : ℕ) :
    F (logSeq e m) = logSeq f m := by
  obtain rfl : (fun j => F (e j)) = f := funext hf
  exact congrFun (eq_logSeq_of_isExpSeq ((isExpSeq_logSeq he).map F)) m

/-- **The logarithm of a product** is the sum of the logarithms. -/
theorem logSeq_mul {h : ℕ → R} (he : e 0 = 1) (hf : f 0 = 1) (hc : ∀ i x, Commute (logSeq f i) x)
    (hh : ∀ m, h m = ∑ p ∈ antidiagonal m, e p.1 * f p.2) (m : ℕ) :
    logSeq h m = logSeq e m + logSeq f m := by
  obtain rfl : h = fun m => ∑ p ∈ antidiagonal m, e p.1 * f p.2 := funext hh
  exact (congrFun (eq_logSeq_of_isExpSeq ((isExpSeq_logSeq he).mul (isExpSeq_logSeq hf) hc)) m).symm

end Ring

/-- The exponents of the classes `λ_j` are the Chern characters of odd degree. -/
theorem isExpSeq_chernClassPolynomial :
    IsExpSeq (fun m => if Even m then C ((m + 1)! : ℂ) * X (m / 2) else 0)
      fun j => MvPolynomial.map (algebraMap ℚ ℂ) (chernClassPolynomial j) where
  zero := (isExponentialSequence_chernClassPolynomial (A := ℂ)).zero
  succ m := by
    have h := (isExponentialSequence_chernClassPolynomial (A := ℂ)).recursion (m + 1)
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, h,
      Nat.sum_antidiagonal_eq_sum_range_succ fun i j => (if Even i then C ((i + 1)! : ℂ) * X (i / 2)
        else 0) * MvPolynomial.map (algebraMap ℚ ℂ) (chernClassPolynomial j)]
    simp only [ite_mul, zero_mul]
    rw [← sum_filter]
    refine sum_nbij (2 * ·) (fun p hp => ?_) (fun p _ q _ hpq => ?_) (fun i hi => ?_) fun p _ => ?_
    · rw [mem_range] at hp
      rw [mem_filter, mem_range]
      exact ⟨by omega, even_two_mul p⟩
    · simpa using hpq
    · obtain ⟨h1, p, h2⟩ := mem_filter.1 (mem_coe.1 hi)
      rw [mem_range] at h1
      exact ⟨p, mem_coe.2 (mem_range.2 (by omega)), by simp only; omega⟩
    · simp only [Nat.add_sub_cancel, Nat.mul_div_cancel_left p two_pos, mul_assoc]

/-- **Chern classes from Chern characters**: a sequence whose logarithm is odd is given by the
polynomials for the classes `λ_j`. -/
theorem eq_aeval_chernClassPolynomial {R : Type*} [CommRing R] [Algebra ℂ R] {e y : ℕ → R}
    (he : e 0 = 1) (h : ∀ p, logSeq e (2 * p) = ((2 * p + 1)! : ℂ) • y p)
    (h' : ∀ i, Odd i → logSeq e i = 0) (j : ℕ) :
    e j = aeval y (MvPolynomial.map (algebraMap ℚ ℂ) (chernClassPolynomial j)) := by
  refine congrFun ((isExpSeq_logSeq he).unique (f := fun j =>
    aeval y (MvPolynomial.map (algebraMap ℚ ℂ) (chernClassPolynomial j))) ?_) j
  convert isExpSeq_chernClassPolynomial.map (aeval (R := ℂ) y) using 1
  refine funext fun m => ?_
  obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [if_pos (even_two_mul p), h, Nat.mul_div_cancel_left p two_pos, map_mul, aeval_C, aeval_X,
      Algebra.smul_def]
  · rw [if_neg (by simp), h' _ (odd_two_mul_add_one p), map_zero]

end GromovWitten
