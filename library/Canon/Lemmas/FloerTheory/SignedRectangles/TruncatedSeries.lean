/-
Lemmas only: counts of each multiplicity as truncated series.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Truncated
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.RingTheory.AdjoinRoot

/-!
# Truncated series of counts

Counts of the multiplicities up to `N` are the coefficients of a series in a variable `x` with
`x ^ (N + 1) = 0`, over any ring of coefficients.  Convolutions become products.  At the variable
of `R[X]/(X ^ (N + 1))` the series determines its coefficients, and so it does with labels.

## Main definitions

* `FloerTheory.SignedRectangles.truncSum`: the series.

## Main results

* `FloerTheory.SignedRectangles.sum_truncSum_mul`: convolutions become sums of products.
* `FloerTheory.SignedRectangles.eq_of_truncSum_eq`: the coefficients are determined.
* `FloerTheory.SignedRectangles.coeff_truncSum_labelled`: the series of one label.
-/

open FloerAnalysis.FlavourLevels (convolve)
open scoped Polynomial

noncomputable section

namespace FloerTheory.SignedRectangles

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- The series of the values at `0, …, N` in the variable `x`. -/
def truncSum (ι : R →+* R') (x : R') (N : ℕ) (a : ℤ → R) : R' :=
  ∑ n ∈ Finset.range (N + 1), ι (a n) * x ^ n

variable {ι : R →+* R'} {x : R'} {N : ℕ}

/-- The series is the value of a polynomial. -/
theorem truncSum_eq_eval₂ (a : ℤ → R) :
    truncSum ι x N a =
      (∑ n ∈ Finset.range (N + 1), Polynomial.C (a n) * Polynomial.X ^ n).eval₂ ι x := by
  simp [truncSum, Polynomial.eval₂_finsetSum]

/-- The coefficients of the polynomial. -/
theorem coeff_sum_C_mul_X_pow (a : ℤ → R) {n : ℕ} (hn : n ≤ N) :
    (∑ i ∈ Finset.range (N + 1), Polynomial.C (a i) * Polynomial.X ^ i).coeff n = a n := by
  simp [Polynomial.coeff_X_pow, Nat.lt_succ_of_le hn]

/-- The series of zero is zero. -/
theorem truncSum_zero : truncSum ι x N (0 : ℤ → R) = 0 := by simp [truncSum]

/-- The series is additive. -/
theorem truncSum_add (a b : ℤ → R) :
    truncSum ι x N (a + b) = truncSum ι x N a + truncSum ι x N b := by
  simp [truncSum, add_mul, Finset.sum_add_distrib]

/-- Constants pass out of the series. -/
theorem truncSum_const_mul (r : R) (a : ℤ → R) :
    truncSum ι x N (fun n => r * a n) = ι r * truncSum ι x N a := by
  simp [truncSum, Finset.mul_sum, mul_assoc]

/-- The series depends on the values up to `N`. -/
theorem truncSum_congr {a b : ℤ → R} (h : ∀ n : ℕ, n ≤ N → a n = b n) :
    truncSum ι x N a = truncSum ι x N b :=
  Finset.sum_congr rfl fun n hn => by rw [h n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))]

/-- The series of a finite sum. -/
theorem truncSum_sum {κ : Type*} (s : Finset κ) (a : κ → ℤ → R) :
    truncSum ι x N (fun n => ∑ i ∈ s, a i n) = ∑ i ∈ s, truncSum ι x N (a i) := by
  simp only [truncSum, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- **The Cauchy product becomes the product.** -/
theorem truncSum_mul (hx : x ^ (N + 1) = 0) (a b : ℤ → R) :
    truncSum ι x N a * truncSum ι x N b =
      truncSum ι x N fun n => ∑ k ∈ Finset.Icc 0 n, a k * b (n - k) := by
  rw [truncSum_eq_eval₂, truncSum_eq_eval₂, truncSum_eq_eval₂, ← Polynomial.eval₂_mul,
    ← sub_eq_zero, ← Polynomial.eval₂_sub]
  refine Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero ι x
    (Polynomial.X_pow_dvd_iff.2 fun n hn => ?_) (show (Polynomial.X ^ (N + 1)).eval₂ ι x = 0 by
      rw [Polynomial.eval₂_X_pow, hx])
  have e := coeff_sum_C_mul_X_pow (fun m : ℤ => ∑ k ∈ Finset.Icc 0 m, a k * b (m - k))
    (Nat.lt_succ_iff.1 hn)
  beta_reduce at e
  rw [Polynomial.coeff_sub, e, sub_eq_zero,
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_bij' (fun i _ => (i : ℤ)) (fun k _ => k.toNat) (fun i hi => ?_)
    (fun k hk => ?_) (fun i _ => Int.toNat_natCast i) (fun k hk => ?_) fun i hi => ?_
  all_goals simp only [Finset.mem_Icc, Finset.mem_range] at *
  · omega
  · omega
  · exact Int.toNat_of_nonneg hk.1
  · rw [coeff_sum_C_mul_X_pow _ (by omega), coeff_sum_C_mul_X_pow _ (by omega),
      Nat.cast_sub (by omega)]

/-- **A convolution becomes a sum of products.** -/
theorem sum_truncSum_mul (hx : x ^ (N + 1) = 0) {A B C : Type*} [Fintype B]
    (a : A → B → ℤ → R) (b : B → C → ℤ → R) (p : A) (v : C) :
    ∑ y, truncSum ι x N (a p y) * truncSum ι x N (b y v) =
      truncSum ι x N (convolve a b p v) := by
  rw [show convolve a b p v = fun n => ∑ y, ∑ k ∈ Finset.Icc 0 n, a p y k * b y v (n - k) from
    funext fun n => finsum_eq_sum_of_fintype _, truncSum_sum]
  exact Finset.sum_congr rfl fun y _ => truncSum_mul hx _ _

variable (R N) in
/-- The root is nilpotent. -/
theorem root_pow_eq_zero :
    AdjoinRoot.root ((Polynomial.X : R[X]) ^ (N + 1)) ^ (N + 1) = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

/-- **At the root the series determines its coefficients.** -/
theorem eq_of_truncSum_eq {a b : ℤ → R}
    (h : truncSum (AdjoinRoot.of ((Polynomial.X : R[X]) ^ (N + 1))) (AdjoinRoot.root _) N a =
      truncSum (AdjoinRoot.of _) (AdjoinRoot.root _) N b) {n : ℕ} (hn : n ≤ N) : a n = b n := by
  have key : ∀ c : ℤ → R, truncSum (AdjoinRoot.of ((Polynomial.X : R[X]) ^ (N + 1)))
      (AdjoinRoot.root _) N c = AdjoinRoot.mk _
        (∑ i ∈ Finset.range (N + 1), Polynomial.C (c i) * Polynomial.X ^ i) := fun c => by
    simp [truncSum, map_sum]
  rw [key, key, AdjoinRoot.mk_eq_mk] at h
  have := Polynomial.X_pow_dvd_iff.1 h n (Nat.lt_succ_of_le hn)
  rwa [Polynomial.coeff_sub, coeff_sum_C_mul_X_pow _ hn, coeff_sum_C_mul_X_pow _ hn,
    sub_eq_zero] at this

/-- **The series of one label.** -/
theorem coeff_truncSum_labelled {M : Type*} [AddCommMonoid M]
    (a : ℤ → AddMonoidAlgebra R M) (e : M) :
    (truncSum (AddMonoidAlgebra.mapRingHom M ι) (AddMonoidAlgebra.single 0 x) N a).coeff e =
      truncSum ι x N fun n => (a n).coeff e := by
  simp only [truncSum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.single_pow, smul_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul e fun _ _ => by simp,
    AddMonoidAlgebra.coeff_mapRingHom]

end FloerTheory.SignedRectangles
