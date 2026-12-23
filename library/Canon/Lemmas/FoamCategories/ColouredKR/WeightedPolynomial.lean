import Canon.Lemmas.FoamCategories.ColouredKR.RootReduction
import Canon.Algebra.Homology.MatrixFactorization.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Weights and one further variable

A polynomial in one further variable of weight `d` over a weighted polynomial ring is homogeneous
of weight `c` if its coefficient of degree `i` is homogeneous of weight `c - d i`.  Reduction by
a monic homogeneous modulus, evaluation at homogeneous elements and difference quotients respect
this.

## Main results

* `FoamCat.IsGradedPoly.modByMonic`: the reduction.
* `FoamCat.isWeightedHomogeneous_differenceQuotient`: the difference quotient.
-/

open Polynomial

namespace FoamCat

variable {ι : Type*} {k : Type*} [CommRing k] {w : ι → ℤ} {d : ℤ}

/-- A polynomial in one further variable of weight `d` is homogeneous of weight `c`. -/
def IsGradedPoly (w : ι → ℤ) (d : ℤ) (P : (MvPolynomial ι k)[X]) (c : ℤ) : Prop :=
  ∀ i : ℕ, MvPolynomial.IsWeightedHomogeneous w (P.coeff i) (c - d * i)

/-- Zero has every weight. -/
theorem isGradedPoly_zero (c : ℤ) : IsGradedPoly (k := k) w d 0 c := fun i => by
  rw [coeff_zero]
  exact MvPolynomial.isWeightedHomogeneous_zero k w _

/-- A coefficient has its own weight. -/
theorem isGradedPoly_C {p : MvPolynomial ι k} {c : ℤ}
    (hp : MvPolynomial.IsWeightedHomogeneous w p c) : IsGradedPoly w d (C p) c := fun i => by
  rcases i with _ | i
  · simpa using hp
  · rw [coeff_C_succ]
    exact MvPolynomial.isWeightedHomogeneous_zero k w _

/-- One has the weight zero. -/
theorem isGradedPoly_one : IsGradedPoly (k := k) w d 1 0 := by
  rw [← C_1]
  exact isGradedPoly_C (MvPolynomial.isWeightedHomogeneous_one k w)

/-- The variable has the weight `d`. -/
theorem isGradedPoly_X : IsGradedPoly (k := k) w d X d := fun i => by
  rw [coeff_X]
  split_ifs with h
  · subst h
    simpa using MvPolynomial.isWeightedHomogeneous_one k w
  · exact MvPolynomial.isWeightedHomogeneous_zero k w _

/-- Sums of polynomials of one weight. -/
theorem IsGradedPoly.add {P Q : (MvPolynomial ι k)[X]} {c : ℤ} (hP : IsGradedPoly w d P c)
    (hQ : IsGradedPoly w d Q c) : IsGradedPoly w d (P + Q) c := fun i => by
  rw [coeff_add]
  exact (hP i).add (hQ i)

/-- Differences of polynomials of one weight. -/
theorem IsGradedPoly.sub {P Q : (MvPolynomial ι k)[X]} {c : ℤ} (hP : IsGradedPoly w d P c)
    (hQ : IsGradedPoly w d Q c) : IsGradedPoly w d (P - Q) c := fun i => by
  rw [coeff_sub]
  exact (hP i).sub (hQ i)

/-- Finite sums of polynomials of one weight. -/
theorem IsGradedPoly.sum {α : Type*} {s : Finset α} {P : α → (MvPolynomial ι k)[X]} {c : ℤ}
    (h : ∀ i ∈ s, IsGradedPoly w d (P i) c) : IsGradedPoly w d (∑ i ∈ s, P i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isGradedPoly_zero c
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Weights add in products. -/
theorem IsGradedPoly.mul {P Q : (MvPolynomial ι k)[X]} {c c' : ℤ} (hP : IsGradedPoly w d P c)
    (hQ : IsGradedPoly w d Q c') : IsGradedPoly w d (P * Q) (c + c') := fun i => by
  rw [coeff_mul]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_
  have h := (hP x.1).mul (hQ x.2)
  rw [Finset.mem_antidiagonal] at hx
  subst hx
  convert h using 1
  push_cast
  ring

/-- Weights multiply in powers. -/
theorem IsGradedPoly.pow {P : (MvPolynomial ι k)[X]} {c : ℤ} (hP : IsGradedPoly w d P c) :
    ∀ n : ℕ, IsGradedPoly w d (P ^ n) (n * c)
  | 0 => by simpa using isGradedPoly_one
  | n + 1 => by
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (hP.pow n).mul hP

/-- Negation preserves the weight. -/
theorem IsGradedPoly.neg {P : (MvPolynomial ι k)[X]} {c : ℤ} (hP : IsGradedPoly w d P c) :
    IsGradedPoly w d (-P) c := by
  rw [← zero_sub]
  exact (isGradedPoly_zero c).sub hP

/-- Signs do not change the weight. -/
theorem IsGradedPoly.neg_one_pow_mul {P : (MvPolynomial ι k)[X]} {c : ℤ}
    (hP : IsGradedPoly w d P c) (n : ℕ) : IsGradedPoly w d ((-1) ^ n * P) c := by
  simpa using (isGradedPoly_one.neg.pow n).mul hP

/-- The recursion that takes out a root respects weights. -/
theorem isGradedPoly_dropRoot {e : ℕ → (MvPolynomial ι k)[X]}
    (he : ∀ i : ℕ, IsGradedPoly w d (e i) (d * i)) :
    ∀ i : ℕ, IsGradedPoly w d (dropRoot X e i) (d * i)
  | 0 => he 0
  | i + 1 => by
    refine (he (i + 1)).sub ?_
    rw [Nat.cast_succ, mul_add, mul_one, add_comm (d * (i : ℤ))]
    exact isGradedPoly_X.mul (isGradedPoly_dropRoot he i)

/-- The root polynomial is homogeneous. -/
theorem isGradedPoly_rootPoly {e : ℕ → MvPolynomial ι k}
    (he : ∀ i : ℕ, MvPolynomial.IsWeightedHomogeneous w (e i) (d * i)) (m : ℕ) :
    IsGradedPoly w d (rootPoly e m) (d * m) := by
  refine IsGradedPoly.sum fun i hi => ?_
  rw [map_mul, map_pow, map_neg, map_one, mul_assoc]
  refine IsGradedPoly.neg_one_pow_mul ?_ i
  convert (isGradedPoly_C (he i)).mul ((isGradedPoly_X (w := w) (d := d)).pow (m - i)) using 1
  rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  ring

/-- **Reduction by a monic homogeneous modulus respects weights.** -/
theorem IsGradedPoly.modByMonic {P W : (MvPolynomial ι k)[X]} {c : ℤ}
    (hW : W.Monic) (hWg : IsGradedPoly w d W (d * W.natDegree)) (hP : IsGradedPoly w d P c) :
    IsGradedPoly w d (P %ₘ W) c := by
  rcases subsingleton_or_nontrivial (MvPolynomial ι k) with hA | hA
  · rw [Subsingleton.elim (P %ₘ W) P]
    exact hP
  suffices key : ∀ (n : ℕ) (P : (MvPolynomial ι k)[X]), P.natDegree ≤ n → IsGradedPoly w d P c →
      IsGradedPoly w d (P %ₘ W) c from key _ P le_rfl hP
  intro n
  induction n with
  | zero =>
    intro P hn hP
    rcases Nat.eq_zero_or_pos W.natDegree with h0 | h0
    · rw [hW.natDegree_eq_zero.1 h0, modByMonic_one]
      exact isGradedPoly_zero c
    · rw [(modByMonic_eq_self_iff hW).2 (degree_lt_degree (by omega))]
      exact hP
  | succ n ih =>
    intro P hn hP
    by_cases hlt : n + 1 < W.natDegree
    · rw [(modByMonic_eq_self_iff hW).2 (degree_lt_degree (by omega))]
      exact hP
    · set Q := C (P.coeff (n + 1)) * X ^ (n + 1 - W.natDegree) * W with hQ
      have hQg : IsGradedPoly w d Q c := by
        convert ((isGradedPoly_C (hP (n + 1))).mul
          ((isGradedPoly_X (w := w) (d := d)).pow (n + 1 - W.natDegree))).mul hWg using 1
        rw [Nat.cast_sub (not_lt.1 hlt)]
        ring
      have hQc : Q.coeff (n + 1) = P.coeff (n + 1) := by
        rw [hQ, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
        rw [if_pos (by omega), show n + 1 - (n + 1 - W.natDegree) = W.natDegree by omega,
          hW.coeff_natDegree, mul_one]
      have hQd : Q.natDegree ≤ n + 1 := by
        refine natDegree_mul_le.trans ?_
        have := natDegree_C_mul_X_pow_le (P.coeff (n + 1)) (n + 1 - W.natDegree)
        omega
      have hmod : P %ₘ W = (P - Q) %ₘ W := by
        rw [sub_modByMonic, hQ, mul_comm _ W, self_mul_modByMonic hW, sub_zero]
      rw [hmod]
      refine ih _ ?_ (hP.sub hQg)
      refine natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
      rw [coeff_sub]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with h | h
      · rw [← h, Nat.succ_eq_add_one, hQc, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega),
          coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]

/-- The reduced coefficient of a homogeneous polynomial. -/
theorem isWeightedHomogeneous_topCoeff {P W : (MvPolynomial ι k)[X]} {c : ℤ} (hW : W.Monic)
    (hWg : IsGradedPoly w d W (d * W.natDegree)) (hP : IsGradedPoly w d P c) (n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous w (topCoeff W n P) (c - d * n) :=
  IsGradedPoly.modByMonic hW hWg hP n

/-- The value at elements of given weights of a homogeneous polynomial is homogeneous, for any
notion of homogeneity closed under sums and products. -/
theorem aeval_induction {σ B : Type*} [CommRing B] [Algebra k B] {u : σ → ℤ}
    (Φ : B → ℤ → Prop) (zero : ∀ c, Φ 0 c) (scalar : ∀ r, Φ (algebraMap k B r) 0)
    (add : ∀ {x y c}, Φ x c → Φ y c → Φ (x + y) c)
    (mul : ∀ {x y c e}, Φ x c → Φ y e → Φ (x * y) (c + e))
    {g : σ → B} (hg : ∀ i, Φ (g i) (u i)) {p : MvPolynomial σ k} {e : ℤ}
    (hp : MvPolynomial.IsWeightedHomogeneous u p e) : Φ (MvPolynomial.aeval g p) e := by
  classical
  have one : Φ (1 : B) 0 := by simpa using scalar 1
  have hpow : ∀ (i : σ) (n : ℕ), Φ (g i ^ n) (n * u i) := fun i n => by
    induction n with
    | zero => simpa using one
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact mul ih (hg i)
  have hprod : ∀ (s : Finset σ) (μ : σ → ℕ),
      Φ (∏ i ∈ s, g i ^ μ i) (∑ i ∈ s, (μ i : ℤ) * u i) := fun s μ => by
    induction s using Finset.induction_on with
    | empty => simpa using one
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact mul (hpow i (μ i)) ih
  rw [p.as_sum, map_sum]
  refine Finset.sum_induction _ (fun x => Φ x e) (fun _ _ => add) (zero e) fun μ hμ => ?_
  rw [MvPolynomial.aeval_monomial, ← hp (MvPolynomial.mem_support_iff.1 hμ),
    Finsupp.prod, ← zero_add (Finsupp.weight u μ)]
  refine mul (scalar _) ?_
  convert hprod μ.support μ using 1
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp

/-- A homogeneous polynomial at homogeneous polynomials of one further variable. -/
theorem isGradedPoly_aeval {σ : Type*} {u : σ → ℤ} {g : σ → (MvPolynomial ι k)[X]}
    (hg : ∀ i, IsGradedPoly w d (g i) (u i)) {p : MvPolynomial σ k} {e : ℤ}
    (hp : MvPolynomial.IsWeightedHomogeneous u p e) :
    IsGradedPoly w d (MvPolynomial.aeval g p) e :=
  aeval_induction (IsGradedPoly w d) isGradedPoly_zero
    (fun r => show IsGradedPoly w d (C (MvPolynomial.C r)) 0 from
      isGradedPoly_C (MvPolynomial.isWeightedHomogeneous_C w r))
    IsGradedPoly.add IsGradedPoly.mul hg hp

/-- A homogeneous polynomial at homogeneous polynomials. -/
theorem isWeightedHomogeneous_aeval {σ : Type*} {u : σ → ℤ} {g : σ → MvPolynomial ι k}
    (hg : ∀ i, MvPolynomial.IsWeightedHomogeneous w (g i) (u i)) {p : MvPolynomial σ k} {e : ℤ}
    (hp : MvPolynomial.IsWeightedHomogeneous u p e) :
    MvPolynomial.IsWeightedHomogeneous w (MvPolynomial.aeval g p) e :=
  aeval_induction (fun x c => MvPolynomial.IsWeightedHomogeneous w x c)
    (MvPolynomial.isWeightedHomogeneous_zero k w) (MvPolynomial.isWeightedHomogeneous_C w)
    MvPolynomial.IsWeightedHomogeneous.add MvPolynomial.IsWeightedHomogeneous.mul hg hp

/-- The difference quotient is the sum over the coefficients of those of the powers. -/
theorem differenceQuotient_eq_sum {A : Type*} [CommRing A] (p : A[X]) (a b : A) :
    p.differenceQuotient a b = ∑ i ∈ p.support,
      p.coeff i * ∑ j ∈ Finset.range i, a ^ j * b ^ (i - 1 - j) := by
  set q : A[X] := ∑ i ∈ p.support,
    C (p.coeff i) * ∑ j ∈ Finset.range i, X ^ j * C b ^ (i - 1 - j) with hq
  have h : p - C (p.eval b) = (X - C b) * q := by
    rw [hq, Finset.mul_sum, Finset.sum_congr rfl fun i _ => (mul_left_comm (X - C b) _ _).trans
      (congrArg (C (p.coeff i) * ·) ((mul_comm _ _).trans (geom_sum₂_mul X (C b) i)))]
    simp only [mul_sub, Finset.sum_sub_distrib, ← map_pow, ← map_mul, ← map_sum]
    congr 1
    · exact p.as_sum_support_C_mul_X_pow
    · rw [eval_eq_sum, Polynomial.sum]
  rw [differenceQuotient, h, mul_divByMonic_cancel_left _ (monic_X_sub_C b), hq, eval_finsetSum]
  simp [eval_finsetSum]

/-- **The difference quotient of a homogeneous polynomial at elements of the weight of the
variable is homogeneous.** -/
theorem isWeightedHomogeneous_differenceQuotient {p : (MvPolynomial ι k)[X]} {c : ℤ}
    {a b : MvPolynomial ι k} (hp : IsGradedPoly w d p c)
    (ha : MvPolynomial.IsWeightedHomogeneous w a d)
    (hb : MvPolynomial.IsWeightedHomogeneous w b d) :
    MvPolynomial.IsWeightedHomogeneous w (p.differenceQuotient a b) (c - d) := by
  rw [differenceQuotient_eq_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rw [Finset.mul_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  convert (hp i).mul ((ha.pow j).mul (hb.pow (i - 1 - j))) using 1
  have hij := Finset.mem_range.1 hj
  rw [nsmul_eq_mul, nsmul_eq_mul, Nat.sub_sub, Nat.cast_sub (by omega)]
  push_cast
  ring

end FoamCat
