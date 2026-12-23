/-
The commutation relation of the vertex operators.
-/
import Canon.Lemmas.Homfly.TorusKnot.PairSeries
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# The commutator of two vertex operators

With `E_m(a)` the vertex operator divided by `ς(a)`, the commutator of `E_m(a)` and `E_k(b)` is
`ς(k a - m b) E_(m+k)(a + b)`.

## Main results

* `Homfly.TorusKnot.varsigma_mul_commutator`: the relation without denominators.
-/

noncomputable section

namespace Homfly.TorusKnot

open SymmetricFunction
open scoped Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The operator at an integer index, as a sum over the powers of the shift. -/
theorem vertexOp_apply (a : R) (m : ℤ) (G : MvPolynomial ℕ (LaurentSeries R)) :
    vertexOp a m G = (shift a G).sum fun j c => vertexCoeffInt a (m + j) * c := rfl

/-- The coefficient at a natural index. -/
theorem vertexCoeffInt_natCast (a : R) (n : ℕ) : vertexCoeffInt a (n : ℤ) = vertexCoeff a n := by
  simp [vertexCoeffInt]

/-- The coefficient at a negative index is `0`. -/
theorem vertexCoeffInt_of_neg (a : R) {n : ℤ} (hn : n < 0) : vertexCoeffInt a n = 0 :=
  if_neg (not_le.2 hn)

/-- The sum over the powers of the shift, before the shift is applied. -/
def contract (a : R) (m : ℤ) :
    (MvPolynomial ℕ (LaurentSeries R))[X] →+ MvPolynomial ℕ (LaurentSeries R) where
  toFun P := P.sum fun j c => vertexCoeffInt a (m + j) * c
  map_zero' := by simp
  map_add' P Q := Polynomial.sum_add_index _ _ _ (fun _ => by simp) fun _ _ _ => mul_add _ _ _

/-- The shift of the vertex series carries the pair factor. -/
theorem shift_vertexCoeff (a b : R) (n : ℕ) :
    shift a (vertexCoeff b n) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        Polynomial.C (MvPolynomial.C (pairCoeff a b x.1) * vertexCoeff b x.2) *
          Polynomial.X ^ x.1 := by
  have hs : shift a (vertexCoeff b n) = completeOfPowerSum (fun k =>
      shift a (MvPolynomial.C (varsigma ((k : R) * b)) * MvPolynomial.X (k - 1))) n :=
    ringHom_completeOfPowerSum (K := MvPolynomial ℕ (LaurentSeries R))
      (L := (MvPolynomial ℕ (LaurentSeries R))[X]) (shift a) _ n
  rw [hs, completeOfPowerSum_congr (p' := fun k => Polynomial.X ^ k *
      Polynomial.C (MvPolynomial.C (varsigma ((k : R) * a) * varsigma ((k : R) * b))) +
      Polynomial.C (MvPolynomial.C (varsigma ((k : R) * b)) * MvPolynomial.X (k - 1)))]
  · rw [completeOfPowerSum_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [completeOfPowerSum_scale]
    have h1 : completeOfPowerSum (fun k : ℕ => Polynomial.C (MvPolynomial.C (σ := ℕ)
        (varsigma ((k : R) * a) * varsigma ((k : R) * b)))) x.1 =
        Polynomial.C (MvPolynomial.C (pairCoeff a b x.1)) :=
      (ringHom_completeOfPowerSum (K := LaurentSeries R)
        (L := (MvPolynomial ℕ (LaurentSeries R))[X]) (Polynomial.C.comp MvPolynomial.C) _ _).symm
    have h2 : completeOfPowerSum (fun k : ℕ => Polynomial.C (MvPolynomial.C
        (varsigma ((k : R) * b)) * MvPolynomial.X (k - 1))) x.2 =
        Polynomial.C (vertexCoeff b x.2) :=
      (ringHom_completeOfPowerSum (K := MvPolynomial ℕ (LaurentSeries R))
        (L := (MvPolynomial ℕ (LaurentSeries R))[X]) Polynomial.C _ _).symm
    rw [h1, h2, map_mul]
    ring
  · intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [shift, map_mul, Nat.add_sub_cancel, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      MvPolynomial.eval₂Hom_X', Nat.cast_add, Nat.cast_one]
    ring

/-- A functional on polynomials in two variables given by values on monomials. -/
def pairing (F : ℕ → ℕ → MvPolynomial ℕ (LaurentSeries R)) :
    (MvPolynomial ℕ (LaurentSeries R))[X][X] →+ MvPolynomial ℕ (LaurentSeries R) where
  toFun P := P.sum fun j c => c.sum fun i x => F i j * x
  map_zero' := by simp
  map_add' P Q := by
    refine Polynomial.sum_add_index P Q (fun j c => c.sum fun i x => F i j * x)
      (fun _ => by simp) fun j c d => ?_
    exact Polynomial.sum_add_index c d _ (fun _ => by simp) fun i x y => mul_add _ _ _

omit [Algebra ℚ R] in
/-- The value of the functional on a monomial. -/
theorem pairing_monomial (F : ℕ → ℕ → MvPolynomial ℕ (LaurentSeries R)) (i j : ℕ)
    (x : MvPolynomial ℕ (LaurentSeries R)) :
    pairing F (Polynomial.monomial j (Polynomial.monomial i x)) = F i j * x := by
  show (Polynomial.monomial j (Polynomial.monomial i x)).sum
    (fun j c => c.sum fun i x => F i j * x) = _
  rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp)]

/-- Additive maps out of polynomials in two variables agree when they agree on monomials. -/
theorem addHom_ext_monomial {A B : Type*} [CommRing A] [AddCommMonoid B] {f g : A[X][X] →+ B}
    (h : ∀ i j x, f (Polynomial.monomial j (Polynomial.monomial i x)) =
      g (Polynomial.monomial j (Polynomial.monomial i x))) (P : A[X][X]) : f P = g P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial j c =>
    induction c using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | monomial i x => exact h i j x

/-- The substitution of two shifts, the inner variable being that of `a`. -/
def shiftPair (a b : R) :
    MvPolynomial ℕ (LaurentSeries R) →+* (MvPolynomial ℕ (LaurentSeries R))[X][X] :=
  (Polynomial.mapRingHom (shift a)).comp (shift b)

/-- The values of the composite of two operators on monomials. -/
def compValue (a b : R) (A B : ℤ) : MvPolynomial ℕ (LaurentSeries R) :=
  ∑ h ∈ Finset.range (B + 1).toNat,
    MvPolynomial.C (pairCoeff a b h) * vertexCoeffInt a (A + h) * vertexCoeffInt b (B - h)

/-- The product of two operators. -/
theorem vertexOp_vertexOp (a b : R) (m k : ℤ) (G : MvPolynomial ℕ (LaurentSeries R)) :
    vertexOp a m (vertexOp b k G) =
      pairing (fun i j => compValue a b (m + i) (k + j)) (shiftPair a b G) := by
  rw [vertexOp_apply b, shiftPair, RingHom.comp_apply, Polynomial.coe_mapRingHom]
  induction shift b G using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.sum_add_index _ _ _ (fun _ => by simp) fun _ _ _ => mul_add _ _ _, map_add,
      Polynomial.map_add, map_add, hp, hq]
  | monomial j x =>
    rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.map_monomial, vertexOp_apply,
      map_mul]
    generalize shift a x = c
    induction c using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [mul_add, Polynomial.sum_add_index _ _ _ (fun _ => by simp) fun _ _ _ => mul_add _ _ _,
        map_add, map_add, hp, hq]
    | monomial i y =>
      rw [pairing_monomial]
      rcases lt_or_ge (k + (j : ℤ)) 0 with hn | hn
      · rw [vertexCoeffInt_of_neg b hn, map_zero, zero_mul, Polynomial.sum_zero_index, compValue,
          Int.toNat_of_nonpos (by omega), Finset.sum_range_zero, zero_mul]
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hn
      rw [hn, vertexCoeffInt_natCast, shift_vertexCoeff, Finset.sum_mul, compValue]
      rw [show ((n : ℤ) + 1).toNat = n + 1 by omega,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun p q =>
          Polynomial.C (MvPolynomial.C (pairCoeff a b p) * vertexCoeff b q) * Polynomial.X ^ p *
            Polynomial.monomial i y, Finset.sum_mul]
      change contract a m _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.mem_range] at hh
      show Polynomial.sum _ _ = _
      rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.monomial_mul_monomial,
        Polynomial.sum_monomial_index _ _ (by simp),
        show (n : ℤ) - h = ((n - h : ℕ) : ℤ) by omega, vertexCoeffInt_natCast,
        show m + ((h + i : ℕ) : ℤ) = m + i + h by push_cast; ring]
      ring

/-- Exchanging the two variables exchanges the two shifts. -/
theorem swap_shiftPair (a b : R) (G : MvPolynomial ℕ (LaurentSeries R)) :
    Polynomial.Bivariate.swap (shiftPair b a G) = shiftPair a b G := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [shiftPair, shift, Polynomial.Bivariate.swap_C_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp]
    congr 1
    simp [shiftPair, shift, Polynomial.Bivariate.swap_C_C, Polynomial.Bivariate.swap_X,
      Polynomial.Bivariate.swap_Y]
    ring

omit [Algebra ℚ R] in
/-- The functional and the exchange of the two variables. -/
theorem pairing_swap (F : ℕ → ℕ → MvPolynomial ℕ (LaurentSeries R))
    (P : (MvPolynomial ℕ (LaurentSeries R))[X][X]) :
    pairing F (Polynomial.Bivariate.swap P) = pairing (fun i j => F j i) P :=
  addHom_ext_monomial (f := (pairing F).comp
    (Polynomial.Bivariate.swap (R := MvPolynomial ℕ (LaurentSeries R))).toRingHom.toAddMonoidHom)
    (g := pairing fun i j => F j i) (fun i j x => by
      show pairing F (Polynomial.Bivariate.swap _) = _
      rw [pairing_monomial,
        show Polynomial.Bivariate.swap (Polynomial.monomial j (Polynomial.monomial i x)) =
          Polynomial.monomial i (Polynomial.monomial j x) by
            rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
              ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
            simp [Polynomial.Bivariate.swap_C_C, Polynomial.Bivariate.swap_X,
              Polynomial.Bivariate.swap_Y]
            ring,
        pairing_monomial]) P

/-- The exponential law: with weights `q^(±(n b - j a)/2)` the product of two vertex series is the
vertex series of the sum. -/
theorem vertexCoeff_add {a b : R} {u v : LaurentSeries R}
    (huv : ∀ k : ℕ, u ^ k * varsigma ((k : R) * a) + v ^ k * varsigma ((k : R) * b) =
      varsigma ((k : R) * (a + b))) (n : ℕ) :
    vertexCoeff (a + b) n = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      MvPolynomial.C (u ^ x.1 * v ^ x.2) * (vertexCoeff a x.1 * vertexCoeff b x.2) := by
  rw [vertexCoeff, completeOfPowerSum_congr (p' := fun k =>
    MvPolynomial.C u ^ k * (MvPolynomial.C (varsigma ((k : R) * a)) * MvPolynomial.X (k - 1)) +
      MvPolynomial.C v ^ k * (MvPolynomial.C (varsigma ((k : R) * b)) * MvPolynomial.X (k - 1)))
    (fun k _ => by rw [← huv k, map_add, map_mul, map_mul, map_pow, map_pow]; ring),
    completeOfPowerSum_add]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [completeOfPowerSum_scale, completeOfPowerSum_scale, map_mul, map_pow, map_pow, vertexCoeff,
    vertexCoeff]
  ring

/-- The first pair of weights for the exponential law. -/
theorem weights_add (a b : R) (k : ℕ) :
    halfPow b ^ k * varsigma ((k : R) * a) + halfPow (-a) ^ k * varsigma ((k : R) * b) =
      varsigma ((k : R) * (a + b)) := by
  rw [halfPow_pow, halfPow_pow, varsigma_eq_halfPow, varsigma_eq_halfPow, varsigma_eq_halfPow, mul_neg, mul_add, neg_add,
    halfPow_add, halfPow_add]
  ring

/-- The second pair of weights for the exponential law. -/
theorem weights_add_neg (a b : R) (k : ℕ) :
    halfPow (-b) ^ k * varsigma ((k : R) * a) + halfPow a ^ k * varsigma ((k : R) * b) =
      varsigma ((k : R) * (a + b)) := by
  rw [halfPow_pow, halfPow_pow, varsigma_eq_halfPow, varsigma_eq_halfPow, varsigma_eq_halfPow, mul_neg, mul_add, neg_add,
    halfPow_add, halfPow_add]
  ring

/-- The value `compValue` as a sum over the index of the first series. -/
theorem compValue_eq_sum (a b : R) {A B : ℤ} {S : ℕ} (hS : A + B = S) :
    compValue a b A B = ∑ n ∈ Finset.range (S + 1),
      (if A ≤ (n : ℤ) then MvPolynomial.C (pairCoeff a b ((n : ℤ) - A).toNat) else 0) *
        (vertexCoeff a n * vertexCoeff b (S - n)) := by
  rw [compValue]
  refine Finset.sum_bij_ne_zero (fun h _ _ => (A + h).toNat) ?_ ?_ ?_ ?_
  · intro h hh hne
    rw [Finset.mem_range] at hh ⊢
    omega
  · intro h₁ hh₁ hne₁ h₂ hh₂ hne₂ heq
    have p₁ : ¬ A + (h₁ : ℤ) < 0 := fun hc => hne₁ (by rw [vertexCoeffInt_of_neg a hc]; simp)
    have p₂ : ¬ A + (h₂ : ℤ) < 0 := fun hc => hne₂ (by rw [vertexCoeffInt_of_neg a hc]; simp)
    omega
  · intro n hn hne
    rw [Finset.mem_range] at hn
    have hA : A ≤ (n : ℤ) := by
      by_contra hc
      simp [hc] at hne
    rw [if_pos hA, ← vertexCoeffInt_natCast, ← vertexCoeffInt_natCast,
      show ((S - n : ℕ) : ℤ) = B - ((n : ℤ) - A).toNat by omega,
      show (n : ℤ) = A + ((n : ℤ) - A).toNat by omega, ← mul_assoc] at hne
    refine ⟨((n : ℤ) - A).toNat, by rw [Finset.mem_range]; omega, ?_, by omega⟩
    convert hne using 6 <;> omega
  · intro h hh hne
    rw [Finset.mem_range] at hh
    have p : ¬ A + (h : ℤ) < 0 := fun hc => hne (by rw [vertexCoeffInt_of_neg a hc]; simp)
    have e : ((A + h).toNat : ℤ) = A + h := by omega
    rw [if_pos (by omega), ← vertexCoeffInt_natCast, ← vertexCoeffInt_natCast, e,
      show ((S - (A + h).toNat : ℕ) : ℤ) = B - h by omega,
      show ((A + (h : ℤ)) - A).toNat = h by omega, mul_assoc]

/-- The commutator on monomials. -/
theorem varsigma_mul_compValue_sub (a b : R) (A B : ℤ) :
    MvPolynomial.C (varsigma (a + b)) * (compValue a b A B - compValue b a B A) =
      MvPolynomial.C (varsigma a * varsigma b * varsigma ((B : R) * a - (A : R) * b)) *
        vertexCoeffInt (a + b) (A + B) := by
  rcases lt_or_ge (A + B) 0 with hS | hS
  · have h0 : ∀ (c d : R) (X Y : ℤ), X + Y < 0 → compValue c d X Y = 0 := fun c d X Y hXY => by
      refine Finset.sum_eq_zero fun h hh => ?_
      rw [Finset.mem_range] at hh
      rw [vertexCoeffInt_of_neg c (by omega), mul_zero, zero_mul]
    rw [h0 a b A B hS, h0 b a B A (by omega), vertexCoeffInt_of_neg _ hS]
    simp
  obtain ⟨S, hS⟩ := Int.eq_ofNat_of_zero_le hS
  have hB : B = S - A := by omega
  rw [hS, vertexCoeffInt_natCast, compValue_eq_sum a b hS,
    compValue_eq_sum b a (S := S) (by omega), mul_sub,
    ← Finset.sum_range_reflect (n := S + 1) (f := fun n =>
      (if B ≤ (n : ℤ) then MvPolynomial.C (pairCoeff b a ((n : ℤ) - B).toNat) else 0) *
        (vertexCoeff b n * vertexCoeff a (S - n))), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, map_mul, varsigma_eq_halfPow ((B : R) * a - (A : R) * b), map_sub, mul_sub,
    sub_mul]
  nth_rw 1 [vertexCoeff_add (weights_add a b) S]
  rw [vertexCoeff_add (weights_add_neg a b) S, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [show S + 1 - 1 - n = S - n by omega, show S - (S - n) = n by omega]
  have key : varsigma a * varsigma b * varsigma ((((n : ℤ) - A : ℤ) : R) * (a + b)) =
      varsigma a * varsigma b * (halfPow ((B : R) * a - (A : R) * b) *
        (halfPow b ^ n * halfPow (-a) ^ (S - n)) -
        halfPow (-((B : R) * a - (A : R) * b)) * (halfPow (-b) ^ n * halfPow a ^ (S - n))) := by
    rw [varsigma_eq_halfPow ((((n : ℤ) - A : ℤ) : R) * (a + b)), halfPow_pow, halfPow_pow, halfPow_pow,
      halfPow_pow, ← halfPow_add, ← halfPow_add, ← halfPow_add, ← halfPow_add, hB,
      Nat.cast_sub (by omega : n ≤ S)]
    push_cast
    ring_nf
  have lhs : varsigma (a + b) * ((if A ≤ (n : ℤ) then pairCoeff a b ((n : ℤ) - A).toNat else 0) -
      (if B ≤ ((S - n : ℕ) : ℤ) then pairCoeff b a (((S - n : ℕ) : ℤ) - B).toNat else 0)) =
      varsigma a * varsigma b * varsigma ((((n : ℤ) - A : ℤ) : R) * (a + b)) := by
    rcases lt_trichotomy A (n : ℤ) with h | h | h
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, (n : ℤ) - A = d := ⟨((n : ℤ) - A).toNat, by omega⟩
      rw [if_pos h.le, if_neg (by omega), sub_zero, hd, Int.toNat_natCast, Int.cast_natCast,
        varsigma_mul_pairCoeff a b (by omega)]
    · rw [if_pos h.le, if_pos (by omega), h, sub_self,
        show ((S - n : ℕ) : ℤ) - B = 0 by omega]
      simp
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, A - (n : ℤ) = d := ⟨(A - (n : ℤ)).toNat, by omega⟩
      rw [if_neg (by omega), if_pos (by omega), show ((S - n : ℕ) : ℤ) - B = d by omega,
        Int.toNat_natCast, pairCoeff_comm b a, show (n : ℤ) - A = -(d : ℤ) by omega,
        Int.cast_neg, Int.cast_natCast, neg_mul, varsigma_neg, zero_sub, mul_neg,
        varsigma_mul_pairCoeff a b (by omega)]
      ring
  have := congrArg (MvPolynomial.C (σ := ℕ)) (lhs.trans key)
  simp only [map_mul, map_sub, apply_ite (MvPolynomial.C (σ := ℕ) (R := LaurentSeries R)),
    map_zero] at this ⊢
  linear_combination (vertexCoeff a n * vertexCoeff b (S - n)) * this

/-- The substitution of one variable for both, with weights. -/
def merge (u v : LaurentSeries R) :
    (MvPolynomial ℕ (LaurentSeries R))[X][X] →+* (MvPolynomial ℕ (LaurentSeries R))[X] :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom Polynomial.C
    (Polynomial.C (MvPolynomial.C u) * Polynomial.X))
    (Polynomial.C (MvPolynomial.C v) * Polynomial.X)

/-- Merging two shifts gives the shift of the sum. -/
theorem merge_shiftPair (a b : R) (G : MvPolynomial ℕ (LaurentSeries R)) {u v : LaurentSeries R}
    (huv : ∀ k : ℕ, u ^ k * varsigma ((k : R) * a) + v ^ k * varsigma ((k : R) * b) =
      varsigma ((k : R) * (a + b))) :
    merge u v (shiftPair a b G) = shift (a + b) G := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [shiftPair, shift, merge]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp]
    congr 1
    simp only [shiftPair, shift, merge, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
      Polynomial.coe_mapRingHom,
      Polynomial.map_C, Polynomial.map_X, MvPolynomial.eval₂Hom_C, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_C,
      ← huv (j + 1), map_add, map_mul, map_pow, mul_pow]
    ring

/-- The functional on products of weights and a vertex series is an operator of the sum. -/
theorem pairing_weights (s : R) (n : ℤ) (u v : LaurentSeries R)
    (P : (MvPolynomial ℕ (LaurentSeries R))[X][X]) :
    pairing (fun i j => MvPolynomial.C (u ^ i * v ^ j) * vertexCoeffInt s (n + (i + j : ℕ))) P =
      contract s n (merge u v P) :=
  addHom_ext_monomial (g := (contract s n).comp (merge u v).toAddMonoidHom) (fun i j x => by
    rw [pairing_monomial]
    show _ = contract s n (merge u v _)
    rw [merge, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, mul_pow, mul_pow,
      show Polynomial.C x * (Polynomial.C (MvPolynomial.C u) ^ i * Polynomial.X ^ i) *
          (Polynomial.C (MvPolynomial.C v) ^ j * Polynomial.X ^ j) =
        Polynomial.monomial (i + j) (MvPolynomial.C (u ^ i * v ^ j) * x) by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_add]
          simp only [map_mul, map_pow]
          ring]
    show _ = Polynomial.sum _ _
    rw [Polynomial.sum_monomial_index _ _ (by simp)]
    ring) P

omit [Algebra ℚ R] in
/-- The functional is linear in the values on monomials. -/
theorem pairing_sub_smul (c d e : MvPolynomial ℕ (LaurentSeries R))
    (F G H K : ℕ → ℕ → MvPolynomial ℕ (LaurentSeries R))
    (h : ∀ i j, c * (F i j - G i j) = d * H i j - e * K i j)
    (P : (MvPolynomial ℕ (LaurentSeries R))[X][X]) :
    c * (pairing F P - pairing G P) = d * pairing H P - e * pairing K P :=
  addHom_ext_monomial (f := (AddMonoidHom.mulLeft c).comp (pairing F - pairing G))
    (g := (AddMonoidHom.mulLeft d).comp (pairing H) - (AddMonoidHom.mulLeft e).comp (pairing K))
    (fun i j x => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.sub_apply,
        AddMonoidHom.coe_mulLeft, pairing_monomial]
      linear_combination x * h i j) P

/-- The commutator of two vertex operators. -/
theorem varsigma_mul_commutator (a b : R) (m k : ℤ) (G : MvPolynomial ℕ (LaurentSeries R)) :
    MvPolynomial.C (varsigma (a + b)) *
        (vertexOp a m (vertexOp b k G) - vertexOp b k (vertexOp a m G)) =
      MvPolynomial.C (varsigma a * varsigma b * varsigma ((k : R) * a - (m : R) * b)) *
        vertexOp (a + b) (m + k) G := by
  rw [vertexOp_vertexOp, vertexOp_vertexOp, ← swap_shiftPair b a G, pairing_swap]
  set w := (k : R) * a - (m : R) * b with hw
  have hF : ∀ i j : ℕ, MvPolynomial.C (varsigma (a + b)) *
      (compValue a b (m + i) (k + j) - compValue b a (k + j) (m + i)) =
      MvPolynomial.C (varsigma a * varsigma b * halfPow w) *
        (MvPolynomial.C (halfPow (-b) ^ i * halfPow a ^ j) *
          vertexCoeffInt (a + b) (m + k + (i + j : ℕ))) -
      MvPolynomial.C (varsigma a * varsigma b * halfPow (-w)) *
        (MvPolynomial.C (halfPow b ^ i * halfPow (-a) ^ j) *
          vertexCoeffInt (a + b) (m + k + (i + j : ℕ))) := fun i j => by
    rw [varsigma_mul_compValue_sub,
      show (((k + j : ℤ)) : R) * a - ((m + i : ℤ) : R) * b = w + ((j : R) * a + (i : R) * -b) by
        rw [hw]; push_cast; ring, varsigma_eq_halfPow (w + ((j : R) * a + (i : R) * -b)),
      show -(w + ((j : R) * a + (i : R) * -b)) = -w + ((j : R) * -a + (i : R) * b) by ring,
      halfPow_add, halfPow_add, halfPow_add, halfPow_add, ← halfPow_pow, ← halfPow_pow,
      ← halfPow_pow, ← halfPow_pow,
      show m + (i : ℤ) + (k + j) = m + k + (i + j : ℕ) by push_cast; ring]
    simp only [map_mul, map_sub]
    ring
  rw [pairing_sub_smul _ _ _ _ _ _ _ hF, pairing_weights, pairing_weights,
    merge_shiftPair a b G (weights_add_neg a b), merge_shiftPair a b G (weights_add a b),
    varsigma_eq_halfPow w, ← sub_mul, ← map_sub, ← mul_sub]
  rfl

end Homfly.TorusKnot
