/-
The summand of the surgery sum of a Seifert manifold as a signed sum of the functions `f(β, x)`.
-/
import Canon.Lemmas.FurtherTheory.SeifertSummand
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Vacuum
import Canon.Lemmas.NumberTheory.DedekindReciprocity

/-!
# The functions `f(β, x)` and the summand of the surgery sum

The product of the sines of the fibres is a signed sum over the Weyl group elements `w_1, …, w_n`
of the fibres.  So the summand, at weights moved by `δ` along the diagonal, is a constant times the
signed sum of the functions `f(β, x)` at `x = ∑ (w_m(ρ) - q_m δ) / p_m`.

So the contribution of the trivial connection is a constant times the integral of the summand.  A
change of the orientation is complex conjugation.

## Main results

* `FurtherTheory.seifertSurgerySummand_eq_sum_weightFunction`
* `FurtherTheory.seifertSurgerySummand_add_eq_fibreSum`
* `FurtherTheory.sum_seifertSurgerySum_eq_sum_summand`
* `FurtherTheory.conj_seifertWeightFunction`
* `FurtherTheory.seifertTrivialContribution_eq_summand`
* `FurtherTheory.seifertTrivialContribution_neg`
-/

noncomputable section

open Finset MeasureTheory
open scoped Real

namespace FurtherTheory

open ChernSimons UnitaryPlumbing

variable {n N : ℕ}

/-- The denominator of `f(β, x)` in sines. -/
theorem exp_sub_exp_neg_eq_sin (l u : ℂ) :
    Complex.exp (π * Complex.I / l * u) - Complex.exp (-(π * Complex.I / l * u)) =
      2 * Complex.I * Complex.sin (π * u / l) := by
  rw [Complex.sin, show -(π * u / l) * Complex.I = -(π * Complex.I / l * u) by ring,
    show π * u / l * Complex.I = π * Complex.I / l * u by ring]
  linear_combination (Complex.exp (π * Complex.I / l * u) -
    Complex.exp (-(π * Complex.I / l * u))) * Complex.I_sq

/-- The summand is a signed sum of the functions `f(β, x)`, `x = -∑ w_m ρ / p_m`, times a power of
`2i`. -/
theorem seifertSurgerySummand_eq_sum_weightFunction (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (β : Fin N → ℂ) :
    seifertSurgerySummand k p q β =
      ((2 * Complex.I) ^ ((n : ℤ) - 2)) ^ (∑ i : Fin N, (Ioi i).card) *
        ∑ w : Fin n → Equiv.Perm (Fin N), (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) *
          seifertWeightFunction k p q β fun i => -∑ m, rootHalfSum N (w m i) / (p m : ℂ) := by
  set l : ℂ := ((k + N : ℕ) : ℂ)
  have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hwave : ∀ w : Fin n → Equiv.Perm (Fin N),
      Complex.exp (2 * π * Complex.I / l *
          ∑ i, β i * -∑ m, rootHalfSum N (w m i) / (p m : ℂ)) =
        ∏ m, Complex.exp (-(2 * π * Complex.I * ∑ i, β i * rootHalfSum N (w m i)) /
          (l * (p m : ℂ))) := fun w => by
    rw [← Complex.exp_sum]
    congr 1
    simp only [mul_sum, sum_div, neg_div, sum_neg_distrib, mul_neg]
    rw [Finset.sum_comm]
    refine congrArg _ (sum_congr rfl fun m _ => sum_congr rfl fun i _ => ?_)
    ring
  have hCD : ((2 * Complex.I : ℂ) ^ ((n : ℤ) - 2)) ^ (∑ i : Fin N, (Ioi i).card) ≠ 0 :=
    pow_ne_zero _ (zpow_ne_zero _ hne)
  set C := (2 * Complex.I : ℂ) ^ ((n : ℤ) - 2)
  have hdenprod : ∏ i, ∏ j ∈ Ioi i,
      (Complex.exp (π * Complex.I / l * (β i - β j)) -
        Complex.exp (-(π * Complex.I / l * (β i - β j)))) ^ ((n : ℤ) - 2) =
      C ^ (∑ i : Fin N, (Ioi i).card) *
        ∏ i, ∏ j ∈ Ioi i, Complex.sin (π * (β i - β j) / l) ^ ((n : ℤ) - 2) := by
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by rw [exp_sub_exp_neg_eq_sin, mul_zpow]
  have hterm : ∀ w : Fin n → Equiv.Perm (Fin N),
      (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) *
          seifertWeightFunction k p q β (fun i => -∑ m, rootHalfSum N (w m i) / (p m : ℂ)) =
        Complex.exp (-(π * Complex.I * (seifertH p q : ℂ) * ∑ i, β i ^ 2) /
            (l * ((∏ m, p m : ℕ) : ℂ))) *
          (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ) *
            Complex.exp (-(2 * π * Complex.I * ∑ i, β i * rootHalfSum N (w m i)) /
              (l * (p m : ℂ)))) /
          (C ^ (∑ i : Fin N, (Ioi i).card) *
            ∏ i, ∏ j ∈ Ioi i, Complex.sin (π * (β i - β j) / l) ^ ((n : ℤ) - 2)) := fun w => by
    rw [prod_mul_distrib, ← hwave, ← hdenprod, seifertWeightFunction]
    ring
  simp only [hterm, ← sum_div, ← mul_sum]
  rw [← Fintype.prod_sum fun m (σ : Equiv.Perm (Fin N)) => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    Complex.exp (-(2 * π * Complex.I * ∑ i, β i * rootHalfSum N (σ i)) / (l * (p m : ℂ)))]
  simp only [weylSum_eq_prod_sin]
  rw [show (∏ m, ∏ i : Fin N, ∏ j ∈ Ioi i, -2 * Complex.I *
      Complex.sin (π * (β i - β j) / (l * (p m : ℂ)))) = ∏ i : Fin N, ∏ j ∈ Ioi i, ∏ m,
      -2 * Complex.I * Complex.sin (π * (β i - β j) / (l * (p m : ℂ))) from
    Finset.prod_comm.trans (prod_congr rfl fun i _ => Finset.prod_comm)]
  rw [seifertSurgerySummand]
  simp only [prod_div_distrib]
  rw [← mul_div_assoc, ← mul_div_assoc, mul_div_mul_left _ _ hCD]

/-- Both arguments may change their sign, at the cost of one for each positive root and each of the
`n - 2` powers. -/
theorem seifertWeightFunction_neg_neg (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (β x : Fin N → ℂ) :
    seifertWeightFunction k p q (fun i => -β i) (fun i => -x i) =
      ((-1) ^ ((n : ℤ) - 2)) ^ (∑ i : Fin N, (Ioi i).card) * seifertWeightFunction k p q β x := by
  have hsq : ((-1 : ℂ) ^ ((n : ℤ) - 2)) * (-1) ^ ((n : ℤ) - 2) = 1 := by
    rw [← mul_zpow]; norm_num
  have hden : ∏ i, ∏ j ∈ Ioi i,
      (Complex.exp (π * Complex.I / ((k + N : ℕ) : ℂ) * (-β i - -β j)) -
        Complex.exp (-(π * Complex.I / ((k + N : ℕ) : ℂ) * (-β i - -β j)))) ^ ((n : ℤ) - 2) =
      ((-1) ^ ((n : ℤ) - 2)) ^ (∑ i : Fin N, (Ioi i).card) * ∏ i, ∏ j ∈ Ioi i,
        (Complex.exp (π * Complex.I / ((k + N : ℕ) : ℂ) * (β i - β j)) -
          Complex.exp (-(π * Complex.I / ((k + N : ℕ) : ℂ) * (β i - β j)))) ^ ((n : ℤ) - 2) := by
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [← mul_zpow, show -β i - -β j = -(β i - β j) by ring, mul_neg, neg_neg]
    ring_nf
  simp only [seifertWeightFunction, neg_sq, neg_mul_neg, hden]
  have hs : (((-1 : ℂ) ^ ((n : ℤ) - 2)) ^ (∑ i : Fin N, (Ioi i).card))⁻¹ =
      ((-1) ^ ((n : ℤ) - 2)) ^ (∑ i : Fin N, (Ioi i).card) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← mul_pow, hsq, one_pow]
  rw [div_eq_mul_inv, mul_inv, hs, div_eq_mul_inv]
  ring

/-- The summand is even. -/
theorem seifertSurgerySummand_neg (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (β : Fin N → ℂ) :
    (seifertSurgerySummand k p q fun i => -β i) = seifertSurgerySummand k p q β := by
  simp only [seifertSurgerySummand_eq_pairs, neg_sq, neg_sub_neg]
  refine congrArg _ (prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_)
  rw [← pairFactor_neg, neg_sub]

/-- The point `x = ∑ (w_m(ρ) - q_m δ) / p_m` of the Weyl group elements `w_1, …, w_n`. -/
def fibrePoint (p : Fin n → ℕ) (q : Fin n → ℤ) (δ : ℂ) (w : Fin n → Equiv.Perm (Fin N))
    (i : Fin N) : ℂ :=
  ∑ m, (((N : ℂ) - 1) / 2 - ((w m i : ℕ) : ℂ) - (q m : ℂ) * δ) / (p m : ℂ)

/-- The signed sum of the functions `f(β, x)` over the Weyl group elements of the fibres. -/
def fibreSum (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (δ : ℂ) (β : Fin N → ℂ) : ℂ :=
  ∑ w : Fin n → Equiv.Perm (Fin N), (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) *
    seifertWeightFunction k p q β (fibrePoint p q δ w)

/-- A translation of `x` along the diagonal multiplies `f(β, x)` by an exponential. -/
theorem seifertWeightFunction_add_const (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (β x : Fin N → ℂ)
    (c : ℂ) :
    (seifertWeightFunction k p q β fun i => x i + c) =
      Complex.exp (2 * π * Complex.I / ((k + N : ℕ) : ℂ) * (c * ∑ i, β i)) *
        seifertWeightFunction k p q β x := by
  rw [seifertWeightFunction, seifertWeightFunction, show ∑ i, β i * (x i + c) =
    ∑ i, β i * x i + c * ∑ i, β i by rw [mul_sum, ← sum_add_distrib]; congr 1; funext i; ring,
    mul_add, Complex.exp_add]
  ring

/-- The number `H` over the product is the sum of the quotients. -/
theorem seifertH_div_prod (p : Fin n → ℕ) (q : Fin n → ℤ) (hp : ∀ m, p m ≠ 0) :
    (seifertH p q : ℂ) / ((∏ m, p m : ℕ) : ℂ) = ∑ m, (q m : ℂ) / (p m : ℂ) := by
  rw [seifertH, Int.cast_sum, sum_div]
  refine sum_congr rfl fun m _ => ?_
  rw [Int.cast_mul, Int.cast_natCast,
    Nat.cast_div (dvd_prod_of_mem p (mem_univ m)) (Nat.cast_ne_zero.2 (hp m))]
  have : ((∏ i, p i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => hp i)
  field_simp

/-- **The summand at weights moved along the diagonal** is a constant times the signed sum of the
functions `f(β, x)`. -/
theorem seifertSurgerySummand_add_eq_fibreSum (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (δ : ℂ) (β : Fin N → ℂ) :
    (Complex.I / 2) ^ (((n : ℤ) - 2) * ((N * (N - 1) / 2 : ℕ) : ℤ)) *
        (seifertSurgerySummand k p q fun i => β i + δ) =
      Complex.exp (-(π * Complex.I * (seifertH p q : ℂ) * (N : ℂ) * δ ^ 2) /
        (((k + N) * ∏ m, p m : ℕ) : ℂ)) * fibreSum k p q δ β := by
  set l : ℂ := ((k + N : ℕ) : ℂ)
  set P : ℂ := ((∏ m, p m : ℕ) : ℂ)
  have hlP : (((k + N) * ∏ m, p m : ℕ) : ℂ) = l * P := Nat.cast_mul _ _
  -- the translation of the summand
  have htrans : (seifertSurgerySummand k p q fun i => β i + δ) =
      Complex.exp (-(π * Complex.I * (seifertH p q : ℂ) * (N : ℂ) * δ ^ 2) / (l * P)) *
        (Complex.exp (2 * π * Complex.I / l * (-(δ * ((seifertH p q : ℂ) / P)) * ∑ i, β i)) *
          seifertSurgerySummand k p q β) := by
    simp only [seifertSurgerySummand_eq_pairs, add_sub_add_right_eq_sub]
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    have : ∑ i, (β i + δ) ^ 2 = ∑ i, β i ^ 2 + 2 * δ * ∑ i, β i + N * δ ^ 2 := by
      simp only [add_sq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_sum]
      congr 2
      exact sum_congr rfl fun i _ => by ring
    rw [this]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  -- the summand as a signed sum, with the signs of both arguments changed
  have hsum : seifertSurgerySummand k p q β =
      ((-(2 * Complex.I)) ^ ((n : ℤ) - 2)) ^ (N * (N - 1) / 2) * fibreSum k p q 0 β := by
    have hfac : (-(2 * Complex.I)) ^ ((n : ℤ) - 2) =
        (2 * Complex.I) ^ ((n : ℤ) - 2) * (-1) ^ ((n : ℤ) - 2) := by
      rw [← mul_zpow, mul_neg_one]
    rw [← seifertSurgerySummand_neg, seifertSurgerySummand_eq_sum_weightFunction, sum_card_Ioi,
      fibreSum, hfac, mul_pow, mul_assoc]
    refine congrArg _ ?_
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [seifertWeightFunction_neg_neg, sum_card_Ioi, mul_left_comm,
      show fibrePoint p q 0 w = fun i => ∑ m, rootHalfSum N (w m i) / (p m : ℂ) by
        funext i; simp [fibrePoint, rootHalfSum]]
  have hpoint : ∀ w : Fin n → Equiv.Perm (Fin N), fibrePoint p q δ w =
      fun i => fibrePoint p q 0 w i + -(δ * ((seifertH p q : ℂ) / P)) := fun w => by
    funext i
    rw [seifertH_div_prod p q hp, fibrePoint, fibrePoint, ← sub_eq_add_neg, mul_sum,
      ← sum_sub_distrib]
    exact sum_congr rfl fun m _ => by ring
  have hshift : fibreSum k p q δ β =
      Complex.exp (2 * π * Complex.I / l * (-(δ * ((seifertH p q : ℂ) / P)) * ∑ i, β i)) *
        fibreSum k p q 0 β := by
    rw [fibreSum, fibreSum, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [hpoint, seifertWeightFunction_add_const]
    ring
  have hone : (Complex.I / 2) ^ (((n : ℤ) - 2) * ((N * (N - 1) / 2 : ℕ) : ℤ)) *
      ((-(2 * Complex.I)) ^ ((n : ℤ) - 2)) ^ (N * (N - 1) / 2) = 1 := by
    rw [zpow_mul, zpow_natCast, ← mul_pow, ← mul_zpow,
      show Complex.I / 2 * -(2 * Complex.I) = 1 by linear_combination -Complex.I_sq, one_zpow,
      one_pow]
  rw [htrans, hsum, hshift, hlP]
  linear_combination (Complex.exp (-(π * Complex.I * (seifertH p q : ℂ) * (N : ℂ) * δ ^ 2) /
    (l * P)) * Complex.exp (2 * π * Complex.I / l *
      (-(δ * ((seifertH p q : ℂ) / P)) * ∑ i, β i)) * fibreSum k p q 0 β) * hone

open Classical in
/-- The signed sum of the surgery sums is, with its constants, the sum of the summand over the
weights of a period off the walls, moved by `δ`. -/
theorem sum_seifertSurgerySum_eq_sum_summand (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (δ : ℂ) :
    Complex.exp (-(π * Complex.I * (seifertH p q : ℂ) * (N : ℂ) * δ ^ 2) /
        (((k + N) * ∏ m, p m : ℕ) : ℂ)) *
        ∑ w : Fin n → Equiv.Perm (Fin N), (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) *
          seifertSurgerySum k p q (fibrePoint p q δ w) =
      (Complex.I / 2) ^ (((n : ℤ) - 2) * ((N * (N - 1) / 2 : ℕ) : ℤ)) *
        ∑ m ∈ univ.filter fun m : Fin N → Fin ((k + N) * ∏ j, p j) =>
            (fun i => ((m i : ℕ) : ℝ)) ∉ seifertWalls N (k + N),
          seifertSurgerySummand k p q fun i => ((m i : ℕ) : ℂ) + δ := by
  simp only [seifertSurgerySum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [seifertSurgerySummand_add_eq_fibreSum k p q hp _ fun i => ((m i : ℕ) : ℂ), fibreSum, mul_sum]

/-- The number `H` of the mirror image. -/
theorem seifertH_neg (p : Fin n → ℕ) (q : Fin n → ℤ) : seifertH p (-q) = -seifertH p q := by
  simp only [seifertH, Pi.neg_apply, neg_mul, sum_neg_distrib]

/-- The number `φ` of the mirror image. -/
theorem seifertPhi_neg (p : Fin n → ℕ) (q : Fin n → ℤ) : seifertPhi p (-q) = -seifertPhi p q := by
  simp only [seifertPhi, seifertH_neg, Pi.neg_apply, dedekindSum_neg, Int.sign_neg, Int.cast_neg]
  rw [neg_add, ← sum_neg_distrib]
  exact congrArg₂ _ (by ring) (sum_congr rfl fun m _ => by ring)

/-- For the mirror image `f(β, x)` is the complex conjugate, at the conjugate of `-β`. -/
theorem conj_seifertWeightFunction (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (β x : Fin N → ℂ) :
    (starRingEnd ℂ) (seifertWeightFunction k p (-q) (fun i => (starRingEnd ℂ) (β i)) x) =
      seifertWeightFunction k p q (fun i => -β i) fun i => (starRingEnd ℂ) (x i) := by
  simp only [seifertWeightFunction, map_div₀, map_mul, map_prod, map_zpow₀, map_sub, map_sum,
    ← Complex.exp_conj, map_neg, map_pow, Complex.conj_I, Complex.conj_ofReal, map_natCast,
    map_intCast, map_ofNat, Complex.conj_conj, seifertH_neg, Int.cast_neg]
  refine congrArg₂ (· / ·) (congrArg₂ (· * ·) (congrArg _ ?_) (congrArg _ ?_))
    (prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_)
  · ring_nf
  · simp only [neg_mul, sum_neg_distrib]
    ring
  · ring_nf

/-- The signed sum of the functions `f(β, x)` at the points `x = ∑ w_m(ρ) / p_m` is the summand
times a constant for each positive root. -/
theorem sum_seifertWeightFunction_eq_summand (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (β : Fin N → ℂ) :
    (∑ w : Fin n → Equiv.Perm (Fin N), (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) *
        seifertWeightFunction k p q β fun i =>
          ∑ m, (((N : ℂ) - 1) / 2 - ((w m i : ℕ) : ℂ)) / (p m : ℂ)) =
      (Complex.I / 2) ^ (((n : ℤ) - 2) * ((N * (N - 1) / 2 : ℕ) : ℤ)) *
        seifertSurgerySummand k p q β := by
  have h := seifertSurgerySummand_add_eq_fibreSum k p q hp 0 β
  simp only [add_zero] at h
  rw [h, zero_pow two_ne_zero, mul_zero, neg_zero, zero_div, Complex.exp_zero, one_mul]
  exact sum_congr rfl fun w _ => congrArg _ (congrArg _ (funext fun i => by simp [fibrePoint]))

/-- The prefactor of the mirror image is the complex conjugate, up to a sign for each coordinate. -/
theorem conj_seifertSurgeryPrefactor (N k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) :
    (starRingEnd ℂ) (seifertSurgeryPrefactor N k p (-q)) =
      (-1) ^ N * seifertSurgeryPrefactor N k p q := by
  simp only [seifertSurgeryPrefactor, seifertH_neg, seifertPhi_neg, map_div₀, map_mul, map_pow,
    ← Complex.exp_conj, map_neg, map_sub, map_one, map_natCast, map_intCast, map_ofNat,
    map_ratCast, Complex.conj_I, Complex.conj_ofReal, Int.sign_neg, Int.cast_neg, Rat.cast_neg]
  rw [show 2 * (π : ℂ) * -Complex.I = -1 * (2 * π * Complex.I) by ring, mul_pow (-1 : ℂ),
    div_eq_mul_inv, mul_inv, mul_inv, mul_inv, ← inv_pow (-1 : ℂ), inv_neg_one]
  ring_nf

/-- The complex conjugate of an integral over a line is one over the conjugate line. -/
theorem conj_rotatedContourIntegral (ω : ℂ) (F : (Fin N → ℂ) → ℂ) :
    (starRingEnd ℂ) (rotatedContourIntegral ω F) =
      rotatedContourIntegral ((starRingEnd ℂ) ω) fun β =>
        (starRingEnd ℂ) (F fun i => (starRingEnd ℂ) (β i)) := by
  simp only [rotatedContourIntegral, map_mul, map_pow, ← integral_conj, Complex.conj_conj,
    Complex.conj_ofReal]

/-- A constant factor of the integrand. -/
theorem rotatedContourIntegral_const_mul (ω c : ℂ) (F : (Fin N → ℂ) → ℂ) :
    (rotatedContourIntegral ω fun β => c * F β) = c * rotatedContourIntegral ω F := by
  rw [rotatedContourIntegral, integral_const_mul, mul_left_comm, rotatedContourIntegral]

/-- The integral over a line does not change with the sign of the variable. -/
theorem rotatedContourIntegral_comp_neg (ω : ℂ) (F : (Fin N → ℂ) → ℂ) :
    (rotatedContourIntegral ω fun β => F fun i => -β i) = rotatedContourIntegral ω F := by
  have h := integral_neg_eq_self (fun u : Fin N → ℝ => F fun i => ω * (u i : ℂ)) volume
  simp only [Pi.neg_apply, Complex.ofReal_neg, mul_neg] at h
  simp only [rotatedContourIntegral, h]

/-- Turning the arrow of the line is the sign `(-1)^N`. -/
theorem rotatedContourIntegral_neg (ω : ℂ) (F : (Fin N → ℂ) → ℂ) :
    rotatedContourIntegral (-ω) F = (-1) ^ N * rotatedContourIntegral ω F := by
  rw [← rotatedContourIntegral_comp_neg ω]
  simp only [rotatedContourIntegral, neg_mul, neg_pow ω, mul_assoc]

/-- The contribution of the trivial connection in terms of the summand. -/
theorem seifertTrivialContribution_eq_summand (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (ω : ℂ) :
    seifertTrivialContribution N k p q ω =
      seifertSurgeryPrefactor N k p q * (2 * π * Complex.I / ((k + N : ℕ) : ℂ)) ^ N *
        ((Complex.I / 2) ^ (((n : ℤ) - 2) * ((N * (N - 1) / 2 : ℕ) : ℤ)) *
          rotatedContourIntegral (N := N) ω (seifertSurgerySummand k p q)) := by
  simp only [seifertTrivialContribution, sum_seifertWeightFunction_eq_summand k p q hp,
    rotatedContourIntegral_const_mul]

/-- **The mirror image.**  The contribution for the mirror image, over the conjugate line, is the
complex conjugate. -/
theorem seifertTrivialContribution_neg (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (ω : ℂ) :
    seifertTrivialContribution N k p (-q) ((starRingEnd ℂ) ω) =
      (starRingEnd ℂ) (seifertTrivialContribution N k p q ω) := by
  have hN : (-1 : ℂ) ^ N * (-1) ^ N = 1 := by rw [← mul_pow]; norm_num
  have h := conj_seifertSurgeryPrefactor N k p (-q)
  have hf := conj_seifertWeightFunction (N := N) k p (-q)
  rw [neg_neg] at h hf
  rw [seifertTrivialContribution, ← rotatedContourIntegral_comp_neg]
  simp only [seifertTrivialContribution, map_mul, map_pow, map_div₀, map_natCast, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal, h, conj_rotatedContourIntegral, map_sum, map_prod,
    map_intCast, hf, map_sub, map_one]
  rw [mul_neg, neg_div, neg_pow (_ / _ : ℂ)]
  set X := rotatedContourIntegral _ _
  linear_combination -seifertSurgeryPrefactor N k p (-q) *
    (2 * π * Complex.I / ((k + N : ℕ) : ℂ)) ^ N * X * hN

end FurtherTheory

end
