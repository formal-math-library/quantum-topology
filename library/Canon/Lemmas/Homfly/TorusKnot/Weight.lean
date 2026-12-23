/-
The powers of the coupling in the cumulants of framed products.
-/
import Canon.Lemmas.Homfly.TorusKnot.QSeries
import Canon.Lemmas.Homfly.TorusKnot.ShiftParts
import Mathlib.Data.Finsupp.Weight

/-!
# Weights

A series has powers from `d` if only `ħ^d, ħ^(d+2), …` occur in it, and a symmetric function has
weight `d` if the coefficient of a monomial with `r` factors has powers from `d + r`.  A vertex
series has weight `0`, and the shift changes a function of weight `d` by terms of weight `d + 2`.
So the cumulant of `n + 1` operators has weight `n - 1`, and after the evaluation only the powers
`2 g - 2 + (n + 1)` of the coupling occur.

## Main definitions

* `Homfly.TorusKnot.HasPowersFrom d c`: only the powers `d + 2 k` occur in the series `c`.
* `Homfly.TorusKnot.HasWeight d G`: the symmetric function `G` has weight `d`.

## Main results

* `Homfly.TorusKnot.hasWeight_cumulant`: the weight of a cumulant.
* `Homfly.TorusKnot.hasWeight_coeff_shiftPart`: the weight of the connected parts of shifts.
* `Homfly.TorusKnot.exists_genus_of_coeff_evalStar_cumulant_ne_zero`: the powers after evaluation.
-/

noncomputable section

namespace Homfly.TorusKnot

open SymmetricFunction Finset

variable {R : Type*} [CommRing R] {d e : ℤ}

/-- Only the powers `d + 2 k` with natural `k` occur in the series. -/
def HasPowersFrom (d : ℤ) (c : LaurentSeries R) : Prop :=
  ∀ n, c.coeff n ≠ 0 → ∃ k : ℕ, n = d + 2 * k

namespace HasPowersFrom

/-- The series `0` has all powers required. -/
theorem zero : HasPowersFrom d (0 : LaurentSeries R) := fun _ h => absurd rfl h

/-- Powers from `d` are closed under sums. -/
theorem add {c c' : LaurentSeries R} (hc : HasPowersFrom d c) (hc' : HasPowersFrom d c') :
    HasPowersFrom d (c + c') := fun n hn => by
  by_cases h : c.coeff n = 0
  · exact hc' n (by simpa [h] using hn)
  · exact hc n h

/-- Powers from `d` are closed under negation. -/
theorem neg {c : LaurentSeries R} (hc : HasPowersFrom d c) : HasPowersFrom d (-c) :=
  fun n hn => hc n (by simpa using hn)

/-- Powers from `d` are closed under finite sums. -/
theorem sum {ι : Type*} {s : Finset ι} {f : ι → LaurentSeries R}
    (h : ∀ i ∈ s, HasPowersFrom d (f i)) : HasPowersFrom d (∑ i ∈ s, f i) :=
  Finset.sum_induction f (HasPowersFrom d) (fun _ _ => add) zero h

/-- A constant series has powers from `0`. -/
theorem C (r : R) : HasPowersFrom 0 (HahnSeries.C r) := fun n hn => by
  refine ⟨0, ?_⟩
  by_contra h
  exact hn (by simpa [HahnSeries.C_apply] using HahnSeries.coeff_single_of_ne (by simpa using h))

/-- The series `1` has powers from `0`. -/
theorem one : HasPowersFrom 0 (1 : LaurentSeries R) := by
  simpa using C (1 : R)

/-- The lowest powers add in a product. -/
theorem mul {c c' : LaurentSeries R} (hc : HasPowersFrom d c) (hc' : HasPowersFrom e c') :
    HasPowersFrom (d + e) (c * c') := fun n hn => by
  rw [HahnSeries.coeff_mul] at hn
  obtain ⟨ij, hij, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨k, hk⟩ := hc ij.1 (left_ne_zero_of_mul h)
  obtain ⟨k', hk'⟩ := hc' ij.2 (right_ne_zero_of_mul h)
  have := (Finset.mem_antidiagonal.1 hij).2.2
  exact ⟨k + k', by push_cast; omega⟩

/-- The lowest powers multiply in a power. -/
theorem pow {c : LaurentSeries R} (hc : HasPowersFrom d c) (r : ℕ) :
    HasPowersFrom (r * d) (c ^ r) := by
  induction r with
  | zero => simpa using one
  | succ r ih =>
    rw [pow_succ, show ((r + 1 : ℕ) : ℤ) * d = r * d + d by push_cast; ring]
    exact ih.mul hc

/-- A series of power series in which only even powers occur. -/
theorem ofPowerSeries {φ : PowerSeries R} (h : ∀ n, Odd n → PowerSeries.coeff n φ = 0) :
    HasPowersFrom 0 (HahnSeries.ofPowerSeries ℤ R φ) := fun n hn => by
  rcases lt_or_ge n 0 with hneg | hn0
  · refine absurd ?_ hn
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    simp at hj
    omega
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
    rw [HahnSeries.ofPowerSeries_apply_coeff] at hn
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.1 fun ho => hn (h j ho)
    exact ⟨k, by push_cast; ring⟩

/-- A monomial has powers from its exponent. -/
theorem single (m : ℤ) (r : R) : HasPowersFrom m (HahnSeries.single m r) := fun n hn => by
  refine ⟨0, ?_⟩
  by_contra h
  exact hn (HahnSeries.coeff_single_of_ne (by simpa using h))

/-- The powers in `ς`. -/
theorem varsigma [Algebra ℚ R] (a : R) : HasPowersFrom 1 (varsigma a) := by
  rw [varsigma_eq, map_mul, HahnSeries.ofPowerSeries_X]
  simpa using (single 1 (1 : R)).mul (ofPowerSeries fun n hn => coeff_sinhSeries_of_odd a hn)

end HasPowersFrom

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- The inverse of `ς` has powers from `-1`. -/
theorem hasPowersFrom_inv_varsigma (a : F) : HasPowersFrom (-1) (varsigma a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [varsigma_zero, inv_zero]
    exact .zero
  · have h0 : PowerSeries.constantCoeff (sinhSeries a) ≠ 0 := by
      rwa [constantCoeff_sinhSeries]
    have heven : ∀ n, Odd n → PowerSeries.coeff n (sinhSeries a)⁻¹ = 0 := fun n hn => by
      have hinv : PowerSeries.rescale (-1 : F) (sinhSeries a)⁻¹ = (sinhSeries a)⁻¹ := by
        refine (PowerSeries.eq_inv_iff_mul_eq_one h0).2 ?_
        have h := congrArg (PowerSeries.rescale (-1 : F)) (PowerSeries.inv_mul_cancel _ h0)
        rwa [map_mul, map_one, rescale_neg_one_sinhSeries] at h
      have h := congrArg (PowerSeries.coeff n) hinv
      rw [PowerSeries.coeff_rescale, hn.neg_one_pow, neg_one_mul] at h
      have : CharZero F := algebraRat.charZero F
      exact CharZero.neg_eq_self_iff.1 h
    have h := (HasPowersFrom.single (-1) (1 : F)).mul (HasPowersFrom.ofPowerSeries heven)
    rw [add_zero] at h
    convert h using 1
    refine inv_eq_of_mul_eq_one_right ?_
    rw [varsigma_eq, map_mul, HahnSeries.ofPowerSeries_X]
    calc HahnSeries.single (1 : ℤ) (1 : F) * HahnSeries.ofPowerSeries ℤ F (sinhSeries a) *
          (HahnSeries.single (-1) 1 * HahnSeries.ofPowerSeries ℤ F (sinhSeries a)⁻¹) =
        (HahnSeries.single (1 : ℤ) (1 : F) * HahnSeries.single (-1) 1) *
          HahnSeries.ofPowerSeries ℤ F (sinhSeries a * (sinhSeries a)⁻¹) := by
          rw [map_mul]; ring
      _ = 1 := by
          rw [HahnSeries.single_mul_single, PowerSeries.mul_inv_cancel _ h0, map_one]
          simp

/-- The coefficient of a monomial with `r` factors has powers from `d + r`. -/
def HasWeight (d : ℤ) (G : MvPolynomial ℕ (LaurentSeries R)) : Prop :=
  ∀ ν : ℕ →₀ ℕ, HasPowersFrom (d + Finsupp.degree ν) (MvPolynomial.coeff ν G)

namespace HasWeight

variable {G H : MvPolynomial ℕ (LaurentSeries R)}

/-- The function `0` has every weight. -/
theorem zero : HasWeight d (0 : MvPolynomial ℕ (LaurentSeries R)) := fun ν => by
  rw [MvPolynomial.coeff_zero]
  exact .zero

/-- A weight is kept by sums. -/
theorem add (hG : HasWeight d G) (hH : HasWeight d H) : HasWeight d (G + H) := fun ν => by
  rw [MvPolynomial.coeff_add]
  exact (hG ν).add (hH ν)

/-- A weight is kept by negation. -/
theorem neg (hG : HasWeight d G) : HasWeight d (-G) := fun ν => by
  rw [MvPolynomial.coeff_neg]
  exact (hG ν).neg

/-- A weight is kept by finite sums. -/
theorem sum {ι : Type*} {s : Finset ι} {f : ι → MvPolynomial ℕ (LaurentSeries R)}
    (h : ∀ i ∈ s, HasWeight d (f i)) : HasWeight d (∑ i ∈ s, f i) :=
  Finset.sum_induction f (HasWeight d) (fun _ _ => add) zero h

/-- A weight may be lowered by `2`. -/
theorem add_two (hG : HasWeight (d + 2) G) : HasWeight d G := fun ν n hn => by
  obtain ⟨k, hk⟩ := hG ν n hn
  exact ⟨k + 1, by push_cast; omega⟩

/-- Weights add in a product. -/
theorem mul (hG : HasWeight d G) (hH : HasWeight e H) : HasWeight (d + e) (G * H) := fun ν => by
  classical
  rw [MvPolynomial.coeff_mul]
  refine HasPowersFrom.sum fun x hx => ?_
  have h := (hG x.1).mul (hH x.2)
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx, map_add, Nat.cast_add]
  convert h using 1
  ring

/-- A constant with powers from `d` has weight `d`. -/
theorem C {c : LaurentSeries R} (hc : HasPowersFrom d c) : HasWeight d (MvPolynomial.C c) :=
  fun ν => by
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    simpa using hc
  · exact .zero

/-- The function `1` has weight `0`. -/
theorem one : HasWeight 0 (1 : MvPolynomial ℕ (LaurentSeries R)) :=
  C (c := 1) .one

/-- A power sum has weight `-1`. -/
theorem X (j : ℕ) : HasWeight (-1) (MvPolynomial.X j : MvPolynomial ℕ (LaurentSeries R)) :=
  fun ν => by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs with h
  · subst h
    simpa [Finsupp.degree_single] using HasPowersFrom.one
  · exact .zero

/-- A weight is kept by rational multiples. -/
theorem smul_rat [Algebra ℚ R] (q : ℚ) (hG : HasWeight d G) : HasWeight d (q • G) := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_apply,
    show algebraMap ℚ (LaurentSeries R) q = HahnSeries.C (algebraMap ℚ R q) from
      RingHom.congr_fun (Subsingleton.elim _
        ((HahnSeries.C : R →+* LaurentSeries R).comp (algebraMap ℚ R))) q]
  have h := (C (HasPowersFrom.C (algebraMap ℚ R q))).mul hG
  rwa [zero_add] at h

end HasWeight

/-- A vertex series has weight `0`. -/
theorem hasWeight_vertexCoeff [Algebra ℚ R] (a : R) (n : ℕ) : HasWeight 0 (vertexCoeff a n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [vertexCoeff, completeOfPowerSum]
      exact .one
    | succ n =>
      rw [vertexCoeff, completeOfPowerSum]
      refine HasWeight.smul_rat _ (HasWeight.sum fun i _ => ?_)
      simpa [vertexCoeff] using
        ((HasWeight.C (HasPowersFrom.varsigma ((((i : ℕ) + 1 : ℕ) : R) * a))).mul
          (HasWeight.X (i : ℕ))).mul (ih (n - i) (by omega))

/-- A vertex series of integer index has weight `0`. -/
theorem hasWeight_vertexCoeffInt [Algebra ℚ R] (a : R) (n : ℤ) :
    HasWeight 0 (vertexCoeffInt a n) := by
  rw [vertexCoeffInt]
  split_ifs
  · exact hasWeight_vertexCoeff a _
  · exact .zero

/-- The constant term of weight `d` and all others of weight `d + 2`. -/
def HasShiftWeight (d : ℤ) (P : Polynomial (MvPolynomial ℕ (LaurentSeries R))) : Prop :=
  HasWeight d (P.coeff 0) ∧ ∀ j, 0 < j → HasWeight (d + 2) (P.coeff j)

/-- Shift weights add in a product. -/
theorem HasShiftWeight.mul {P Q : Polynomial (MvPolynomial ℕ (LaurentSeries R))}
    (hP : HasShiftWeight d P) (hQ : HasShiftWeight e Q) : HasShiftWeight (d + e) (P * Q) := by
  refine ⟨by rw [Polynomial.mul_coeff_zero]; exact hP.1.mul hQ.1, fun j hj => ?_⟩
  rw [Polynomial.coeff_mul]
  refine HasWeight.sum fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  rcases Nat.eq_zero_or_pos x.1 with h1 | h1
  · rw [h1, show d + e + 2 = d + (e + 2) by ring]
    exact hP.1.mul (hQ.2 _ (by omega))
  · rcases Nat.eq_zero_or_pos x.2 with h2 | h2
    · rw [h2, show d + e + 2 = d + 2 + e by ring]
      exact (hP.2 _ h1).mul hQ.1
    · refine HasWeight.add_two ?_
      rw [show d + e + 2 + 2 = d + 2 + (e + 2) by ring]
      exact (hP.2 _ h1).mul (hQ.2 _ h2)

/-- A constant of weight `d` has shift weight `d`. -/
theorem HasShiftWeight.C {G : MvPolynomial ℕ (LaurentSeries R)} (hG : HasWeight d G) :
    HasShiftWeight d (Polynomial.C G) :=
  ⟨by simpa using hG, fun j hj => by simpa [Polynomial.coeff_C, hj.ne'] using HasWeight.zero⟩

/-- Shift weights multiply in a power. -/
theorem HasShiftWeight.pow {P : Polynomial (MvPolynomial ℕ (LaurentSeries R))}
    (hP : HasShiftWeight d P) (r : ℕ) : HasShiftWeight (r * d) (P ^ r) := by
  induction r with
  | zero => simpa using HasShiftWeight.C (HasWeight.one (R := R))
  | succ r ih =>
    rw [pow_succ, show ((r + 1 : ℕ) : ℤ) * d = r * d + d by push_cast; ring]
    exact ih.mul hP

/-- The shift keeps a weight in the constant term and raises it by `2` elsewhere. -/
theorem hasShiftWeight_shift [Algebra ℚ R] (a : R) {G : MvPolynomial ℕ (LaurentSeries R)}
    (hG : HasWeight d G) :
    HasShiftWeight d (shift a G) := by
  classical
  have hX : ∀ j : ℕ, HasShiftWeight (-1) (shift a (MvPolynomial.X j)) := fun j => by
    simp only [shift, MvPolynomial.eval₂Hom_X']
    refine ⟨?_, fun i hi => ?_⟩
    · simpa using HasWeight.X j
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C, if_neg hi.ne',
        zero_add]
      split_ifs
      · simpa using HasWeight.C (HasPowersFrom.varsigma (((j + 1 : ℕ) : R) * a))
      · exact .zero
  have hmon : ∀ ν : ℕ →₀ ℕ, HasShiftWeight (-((Finsupp.degree ν : ℕ) : ℤ))
      (shift a (MvPolynomial.monomial ν 1)) := fun ν => by
    induction ν using Finsupp.induction with
    | zero =>
      simpa using HasShiftWeight.C (HasWeight.one (R := R))
    | single_add j r ν _ _ ih =>
      rw [MvPolynomial.monomial_single_add, map_mul, map_pow, map_add, Finsupp.degree_single]
      have h := ((hX j).pow r).mul ih
      rwa [show (r : ℤ) * -1 + -((Finsupp.degree ν : ℕ) : ℤ) = -((r + Finsupp.degree ν : ℕ) : ℤ) by
        push_cast; ring] at h
  have h1 : ∀ ν : ℕ →₀ ℕ, HasShiftWeight d
      (shift a (MvPolynomial.monomial ν (MvPolynomial.coeff ν G))) := fun ν => by
    rw [← mul_one (MvPolynomial.coeff ν G), ← MvPolynomial.C_mul_monomial, map_mul,
      show shift a (MvPolynomial.C (MvPolynomial.coeff ν G)) =
        Polynomial.C (MvPolynomial.C (MvPolynomial.coeff ν G)) by simp [shift]]
    simpa using (HasShiftWeight.C (HasWeight.C (hG ν))).mul (hmon ν)
  rw [G.as_sum, map_sum]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [Polynomial.finsetSum_coeff]
    exact HasWeight.sum fun ν _ => (h1 ν).1
  · rw [Polynomial.finsetSum_coeff]
    exact HasWeight.sum fun ν _ => (h1 ν).2 j hj

/-- The constant term of a shift is the function itself. -/
theorem coeff_zero_shift [Algebra ℚ R] (a : R) (G : MvPolynomial ℕ (LaurentSeries R)) :
    (shift a G).coeff 0 = G := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [shift]
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p j hp => rw [map_mul, Polynomial.mul_coeff_zero, hp]; simp [shift]

/-- What a shift adds to a function of weight `d` has weight `d + 2`. -/
theorem hasWeight_coeff_shift_sub [Algebra ℚ R] (a : R) {G : MvPolynomial ℕ (LaurentSeries R)}
    (hG : HasWeight d G) (j : ℕ) :
    HasWeight (d + 2) ((shift a G - Polynomial.C G).coeff j) := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_C]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [if_pos rfl, coeff_zero_shift, sub_self]
    exact .zero
  · rw [if_neg hj.ne', sub_zero]
    exact (hasShiftWeight_shift a hG).2 j hj

/-- A contraction keeps the weight. -/
theorem hasWeight_contract [Algebra ℚ R] (a : R) (m : ℤ)
    {P : Polynomial (MvPolynomial ℕ (LaurentSeries R))}
    (hP : ∀ j, HasWeight d (P.coeff j)) : HasWeight d (contract a m P) := by
  show HasWeight d (P.sum fun j c => vertexCoeffInt a (m + j) * c)
  rw [Polynomial.sum_def]
  exact HasWeight.sum fun j _ => by simpa using (hasWeight_vertexCoeffInt a (m + j)).mul (hP j)

variable (f : F)

/-- The connected part of the shift of `n` operators has weight `n`. -/
theorem hasWeight_coeff_shiftPart (a : F) (K : List ℤ) (j : ℕ) :
    HasWeight (K.length : ℤ) ((shiftPart a (framedProduct f) K).coeff j) := by
  induction hn : K.length using Nat.strong_induction_on generalizing a K j with
  | _ n ih =>
    subst hn
    cases K with
    | nil =>
      rw [shiftPart_nil _ (framedProduct_nil f), Polynomial.coeff_one]
      split_ifs
      · simpa using HasWeight.one (R := F)
      · exact .zero
    | cons x K =>
      rw [shiftPart_cons _ (framedProduct_nil f), splitSum]
      refine List.sum_induction
        (p := fun P : Polynomial (MvPolynomial ℕ (LaurentSeries F)) =>
          ∀ j, HasWeight ((x :: K).length : ℤ) (P.coeff j))
        (fun P Q hP hQ i => by rw [Polynomial.coeff_add]; exact (hP i).add (hQ i))
        (fun i => by rw [Polynomial.coeff_zero]; exact .zero) ?_ j
      simp only [List.mem_map]
      rintro _ ⟨⟨U, W⟩, hS, rfl⟩ j
      have hlen : U.length + W.length = K.length := length_of_mem_splits hS
      rw [Polynomial.coeff_mul]
      refine HasWeight.sum fun i _ => ?_
      have hc : HasWeight ((U.length : ℤ) - 1) (cumulant (framedProduct f) x U) := by
        rw [cumulant_framedProduct, show (U.length : ℤ) - 1 = -1 + U.length by ring]
        exact (HasWeight.C (hasPowersFrom_inv_varsigma _)).mul (hasWeight_contract _ _ fun k =>
          ih _ (by simp only [List.length_cons]; omega) _ U k rfl)
      have h := (hasWeight_coeff_shift_sub a hc i.1).mul
        (ih _ (by simp only [List.length_cons]; omega) a W i.2 rfl)
      convert h using 1
      simp only [List.length_cons]
      omega

/-- The cumulant of `n + 1` operators has weight `n - 1`. -/
theorem hasWeight_cumulant (m : ℤ) (K : List ℤ) :
    HasWeight ((K.length : ℤ) - 1) (cumulant (framedProduct f) m K) := by
  rw [cumulant_framedProduct, show (K.length : ℤ) - 1 = -1 + K.length by ring]
  exact (HasWeight.C (hasPowersFrom_inv_varsigma _)).mul
    (hasWeight_contract _ _ fun j => hasWeight_coeff_shiftPart f _ K j)

/-- The evaluation takes weight `d` to powers from `d`. -/
theorem hasPowersFrom_evalScaled (l : ℂˣ) (lam : ℂ) {G : MvPolynomial ℕ (LaurentSeries ℂ)}
    (hG : HasWeight d G) : HasPowersFrom d (evalScaled l lam G) := by
  rw [evalScaled, MvPolynomial.eval_eq]
  refine HasPowersFrom.sum fun ν _ => ?_
  have hprod : ∀ s : Finset ℕ, HasPowersFrom (-((∑ i ∈ s, ν i : ℕ) : ℤ))
      (∏ i ∈ s, (HahnSeries.C (((l⁻¹ : ℂˣ) : ℂ) ^ (i + 1) * (lam ^ (i + 1) - 1)) /
        varsigma ((i + 1 : ℕ) : ℂ)) ^ ν i) := fun s => by
    induction s using Finset.induction with
    | empty => simpa using HasPowersFrom.one
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have h := (((HasPowersFrom.C (((l⁻¹ : ℂˣ) : ℂ) ^ (i + 1) * (lam ^ (i + 1) - 1))).mul
        (hasPowersFrom_inv_varsigma ((i + 1 : ℕ) : ℂ))).pow
        (ν i)).mul ih
      rw [div_eq_mul_inv]
      convert h using 1
      push_cast
      ring
  have h := (hG ν).mul (hprod ν.support)
  rwa [Finsupp.degree_apply, add_neg_cancel_right] at h

/-- An evaluated cumulant of `n + 1` operators has only the powers `2 g - 2 + (n + 1)`. -/
theorem exists_genus_of_coeff_evalStar_cumulant_ne_zero (l : ℂˣ) (f : ℂ) (m : ℤ) (K : List ℤ)
    {n : ℤ} (h : (evalStar l (cumulant (framedProduct f) m K)).coeff n ≠ 0) :
    ∃ g : ℕ, n = 2 * (g : ℤ) - 2 + (K.length + 1) := by
  rw [evalStar_eq_evalScaled] at h
  obtain ⟨g, hg⟩ := hasPowersFrom_evalScaled l _ (hasWeight_cumulant f m K) n h
  exact ⟨g, by omega⟩

end Homfly.TorusKnot

end
