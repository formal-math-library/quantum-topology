/-
The Q-deformed A-polynomial of the sum of the figure-eight knot.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.FigureEightRecurrence
import Canon.Lemmas.Homfly.SymmetricColoured.Interpolation
import Canon.Lemmas.Homfly.SymmetricColoured.SkewDivision
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilAPolynomial
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Q-deformed A-polynomial of the figure-eight sum

The operator of order three is primitive over `ℤ[a^±1, q^±1]`.  At `q = 1` it is
`(a² x² - 1)²` times a primitive cubic in `y`, irreducible as it is so modulo `11` at
`(a, x) = (2, 4)`; so the order is least, and the cubic is the square-free part of the
A-polynomial without the factors free of `y`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.isQDeformedAPolynomial_figureEightSeq`,
  `Homfly.SymColour.eq_of_isQDeformedAPolynomial_figureEightSeq`: existence and uniqueness;
* `Homfly.SymColour.figureEightA_reduces`, `Homfly.SymColour.associated_figureEightCubic`: the
  reduced polynomial.
-/

noncomputable section

open Polynomial QHolonomic
open scoped LaurentPolynomial

-- the iterated Laurent and polynomial rings need one more step of pending instance search
set_option maxSynthPendingDepth 4

namespace Homfly.SymColour

section Operator

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The operator of order three of the figure-eight knot. -/
def figureEightOp (a q : R) : R[X][X] :=
  ∑ i ∈ Finset.range 4, C (figureEightCoeff (C a) (C q) X i) * Polynomial.X ^ i

/-- The operator under a ring homomorphism. -/
theorem map_figureEightOp (φ : R →+* S) (a q : R) :
    (figureEightOp a q).map (mapRingHom φ) = figureEightOp (φ a) (φ q) := by
  rw [figureEightOp, figureEightOp, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, map_figureEightCoeff, coe_mapRingHom,
    map_C, map_C, map_X]

/-- The coefficients of the operator. -/
theorem coeff_figureEightOp (a q : R) {i : ℕ} (hi : i < 4) :
    (figureEightOp a q).coeff i = figureEightCoeff (C a) (C q) X i := by
  simp [figureEightOp, finsetSum_coeff, coeff_C_mul, coeff_X_pow, hi]

/-- The operator has order at most three. -/
theorem natDegree_figureEightOp_le (a q : R) : (figureEightOp a q).natDegree ≤ 3 :=
  natDegree_sum_le_of_forall_le _ _ fun _ hi =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

/-- The cubic of the figure-eight knot. -/
def figureEightCubicAt (a : R) : R[X][X] :=
  C (C a ^ 2 * X ^ 2 * (C a ^ 2 * X - 1)) +
    C (-C a * (C a ^ 4 * X ^ 5 - 2 * C a ^ 4 * X ^ 4 + 2 * X - 1)) * X +
    C (C a ^ 6 * X ^ 5 - 2 * C a ^ 4 * X ^ 4 + 2 * C a ^ 2 * X - 1) * X ^ 2 +
    C (-C a ^ 3 * X ^ 2 * (X - 1)) * X ^ 3

/-- The operator at `q = 1`. -/
theorem figureEightOp_one (a : R) :
    figureEightOp a 1 = C ((C a ^ 2 * X ^ 2 - 1) ^ 2) * figureEightCubicAt a := by
  simp only [figureEightOp, figureEightCubicAt, Finset.sum_range_succ, Finset.sum_range_zero,
    figureEightCoeff, map_one, map_mul, map_neg, map_sub, map_add, map_pow, map_ofNat, one_pow,
    one_mul, mul_one, pow_zero, pow_one]
  ring

/-- The coefficients of the cubic. -/
theorem coeff_figureEightCubicAt (a : R) :
    (figureEightCubicAt a).coeff 0 = C a ^ 2 * X ^ 2 * (C a ^ 2 * X - 1) ∧
      (figureEightCubicAt a).coeff 1 =
        -C a * (C a ^ 4 * X ^ 5 - 2 * C a ^ 4 * X ^ 4 + 2 * X - 1) ∧
      (figureEightCubicAt a).coeff 3 = -C a ^ 3 * X ^ 2 * (X - 1) := by
  simp only [figureEightCubicAt, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

/-- The order of the cubic is three. -/
theorem natDegree_figureEightCubicAt [IsDomain R] {a : R} (ha : a ≠ 0) :
    (figureEightCubicAt a).natDegree = 3 := by
  have h : -C a ^ 3 * X ^ 2 * (X - 1) ≠ (0 : R[X]) :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (C_ne_zero.2 ha)))
      (pow_ne_zero _ X_ne_zero)) (X_sub_C_ne_zero 1)
  unfold figureEightCubicAt
  compute_degree!
  exact ⟨ha, X_sub_C_ne_zero 1⟩

/-- The cubic at a point. -/
theorem map_eval₂_figureEightCubicAt (φ : R →+* S) (a : R) (x : S) :
    (figureEightCubicAt a).map (eval₂RingHom φ x) =
      C (φ a ^ 2 * x ^ 2 * (φ a ^ 2 * x - 1)) +
        C (-φ a * (φ a ^ 4 * x ^ 5 - 2 * φ a ^ 4 * x ^ 4 + 2 * x - 1)) * X +
        C (φ a ^ 6 * x ^ 5 - 2 * φ a ^ 4 * x ^ 4 + 2 * φ a ^ 2 * x - 1) * X ^ 2 +
        C (-φ a ^ 3 * x ^ 2 * (x - 1)) * X ^ 3 := by
  simp [figureEightCubicAt, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

end Operator

/-- The units `a` and `2` modulo `11`. -/
theorem isUnit_two_zmod : IsUnit (2 : ZMod 11) := by
  decide

/-- The cubic at `(a, x) = (2, 4)` modulo `11` has no roots. -/
theorem cubic_mod_eleven_ne_zero (z : ZMod 11) : 3 + 3 * z + 10 * z ^ 2 + 1 * z ^ 3 ≠ 0 := by
  revert z
  decide

/-- The coefficients of the cubic at `(a, x) = (2, 4)` modulo `11`. -/
theorem cubic_mod_eleven_coeff :
    (2 : ZMod 11) ^ 2 * 4 ^ 2 * (2 ^ 2 * 4 - 1) = 3 ∧
      (-2 * (2 ^ 4 * 4 ^ 5 - 2 * 2 ^ 4 * 4 ^ 4 + 2 * 4 - 1) : ZMod 11) = 3 ∧
      (2 : ZMod 11) ^ 6 * 4 ^ 5 - 2 * 2 ^ 4 * 4 ^ 4 + 2 * 2 ^ 2 * 4 - 1 = 10 ∧
      -(2 : ZMod 11) ^ 3 * 4 ^ 2 * (4 - 1) = 1 := by
  decide

/-- The cubic at `(a, x) = (2, 4)` modulo `11` is irreducible. -/
theorem irreducible_cubic_mod_eleven :
    Irreducible (C 3 + C 3 * X + C 10 * X ^ 2 + C 1 * X ^ 3 : (ZMod 11)[X]) := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hd : (C 3 + C 3 * X + C 10 * X ^ 2 + C 1 * X ^ 3 : (ZMod 11)[X]).natDegree = 3 := by
    compute_degree!
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro y hy
  have h := (mem_roots'.1 hy).2
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X] at h
  exact cubic_mod_eleven_ne_zero y h

/-- The polynomials in `x` over `ℤ[a^±1]` form a unique factorisation domain. -/
theorem uniqueFactorizationMonoid_laurentOne : UniqueFactorizationMonoid ℤ[T;T⁻¹] :=
  UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (Polynomial.X : ℤ[X])) _

/-- The cubic of the figure-eight knot over `ℤ[a^±1]`. -/
def figureEightCubic : ℤ[T;T⁻¹][X][X] :=
  figureEightCubicAt (LaurentPolynomial.T 1)

/-- The cubic is primitive. -/
theorem isPrimitive_figureEightCubic :
    Polynomial.IsPrimitive (R := ℤ[T;T⁻¹][X]) figureEightCubic := by
  intro r hr
  set a : ℤ[T;T⁻¹] := LaurentPolynomial.T 1 with ha
  have ha' : IsUnit a := LaurentPolynomial.isUnit_T 1
  obtain ⟨e0, e1, e3⟩ := coeff_figureEightCubicAt a
  have h0 := (C_dvd_iff_dvd_coeff _ _).1 hr 0
  have h1 := (C_dvd_iff_dvd_coeff _ _).1 hr 1
  have h3 := (C_dvd_iff_dvd_coeff _ _).1 hr 3
  rw [figureEightCubic, ← ha] at h0 h1 h3
  rw [e0] at h0
  rw [e1] at h1
  rw [e3] at h3
  have hlead : IsUnit (C a ^ 2 * X ^ 2 * (C a ^ 2 * X - 1)).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_X_pow, leadingCoeff_pow, leadingCoeff_C,
      mul_one, show C a ^ 2 * X - 1 = C (a ^ 2) * X + C (-1) by simp; ring,
      leadingCoeff_linear (ha'.pow 2).ne_zero]
    exact (ha'.pow 2).mul (ha'.pow 2)
  obtain ⟨s, hs⟩ := h0
  have hr' : IsUnit r.leadingCoeff := by
    rw [hs, leadingCoeff_mul] at hlead
    exact isUnit_of_mul_isUnit_left hlead
  -- the specialisation at `a = 2`
  let φ : ℤ[T;T⁻¹] →+* ℚ :=
    LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)
  have hφ : φ a = 2 := by simp [φ, ha]
  have d0 : r.map φ ∣ 4 * X ^ 2 * (4 * (X : ℚ[X]) - 1) := by
    refine (Polynomial.map_dvd φ ⟨s, hs⟩).trans (dvd_of_eq ?_)
    simp [hφ, map_ofNat]
    norm_num
  have d1 : r.map φ ∣ -2 * (16 * (X : ℚ[X]) ^ 5 - 32 * X ^ 4 + 2 * X - 1) := by
    refine (Polynomial.map_dvd φ h1).trans (dvd_of_eq ?_)
    simp [hφ, map_ofNat]
    norm_num
  have d3 : r.map φ ∣ -8 * X ^ 2 * ((X : ℚ[X]) - 1) := by
    refine (Polynomial.map_dvd φ h3).trans (dvd_of_eq ?_)
    simp [hφ, map_ofNat]
    norm_num
  have dx : r.map φ ∣ 24 * (X : ℚ[X]) ^ 2 := by
    refine (dvd_add (d0.mul_left 2) (d3.mul_left 4)).trans (dvd_of_eq ?_)
    ring
  have hu : IsUnit (r.map φ) := by
    refine isUnit_of_dvd_unit ((dvd_add (d1.mul_left (12 * (2 * X + 1)))
      (dx.mul_left ((2 * X + 1) * (16 * X ^ 3 - 32 * X ^ 2) + 4))).trans
        (dvd_of_eq (b := C (24 : ℚ)) ?_)) (isUnit_C.2 (isUnit_iff_ne_zero.2 (by norm_num)))
    rw [map_ofNat]
    ring
  have hdeg : r.natDegree = 0 := by
    rw [← natDegree_map_of_leadingCoeff_ne_zero φ (hr'.map φ).ne_zero]
    exact natDegree_eq_zero_of_isUnit hu
  rw [eq_C_of_natDegree_eq_zero hdeg]
  refine isUnit_C.2 ?_
  rwa [leadingCoeff, hdeg] at hr'

/-- The cubic has order three. -/
theorem natDegree_figureEightCubic : figureEightCubic.natDegree = 3 :=
  natDegree_figureEightCubicAt (LaurentPolynomial.isUnit_T 1).ne_zero

/-- **The cubic of the figure-eight knot is irreducible.** -/
theorem irreducible_figureEightCubic : Irreducible figureEightCubic := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let ev : ℤ[T;T⁻¹][X] →+* ZMod 11 :=
    eval₂RingHom (LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 11)) isUnit_two_zmod.unit) 4
  have hev : figureEightCubic.map ev =
      C 3 + C 3 * X + C 10 * X ^ 2 + C 1 * X ^ 3 := by
    rw [figureEightCubic, map_eval₂_figureEightCubicAt, LaurentPolynomial.eval₂_T, zpow_one,
      IsUnit.unit_spec]
    obtain ⟨h0, h1, h2, h3⟩ := cubic_mod_eleven_coeff
    rw [h0, h1, h2, h3]
  have hdeg : (figureEightCubic.map ev).natDegree = 3 := by
    rw [hev]
    compute_degree!
  have hirr : Irreducible (figureEightCubic.map ev) := hev ▸ irreducible_cubic_mod_eleven
  refine ⟨fun h => ?_, fun g h e => ?_⟩
  · have := natDegree_eq_zero_of_isUnit h
    rw [natDegree_figureEightCubic] at this
    omega
  · have hne : figureEightCubic ≠ 0 := fun h0 => by simp [h0] at hdeg
    have hgh := natDegree_mul (left_ne_zero_of_mul (e ▸ hne)) (right_ne_zero_of_mul (e ▸ hne))
    rw [← e, natDegree_figureEightCubic] at hgh
    have he : figureEightCubic.map ev = g.map ev * h.map ev := by rw [e, Polynomial.map_mul]
    have hm := natDegree_mul (left_ne_zero_of_mul (he ▸ hirr.ne_zero))
      (right_ne_zero_of_mul (he ▸ hirr.ne_zero))
    rw [← he, hdeg] at hm
    have h1 : (g.map ev).natDegree ≤ g.natDegree := natDegree_map_le
    have h2 : (h.map ev).natDegree ≤ h.natDegree := natDegree_map_le
    have hC : ∀ u : ℤ[T;T⁻¹][X][X], u ∣ figureEightCubic → u.natDegree = 0 → IsUnit u :=
      fun u hu h0 => by
        rw [eq_C_of_natDegree_eq_zero h0] at hu ⊢
        exact isUnit_C.2 (isPrimitive_figureEightCubic _ hu)
    rcases hirr.isUnit_or_isUnit he with hu | hu
    · exact Or.inl (hC g ⟨h, e⟩ (by have := natDegree_eq_zero_of_isUnit hu; omega))
    · exact Or.inr (hC h ⟨g, e.trans (mul_comm _ _)⟩
        (by have := natDegree_eq_zero_of_isUnit hu; omega))

/-- The cubic is prime. -/
theorem prime_figureEightCubic : Prime figureEightCubic :=
  have := uniqueFactorizationMonoid_laurentOne
  irreducible_figureEightCubic.prime

/-- The operator of the figure-eight knot over `ℤ[a^±1, q^±1]`. -/
def figureEightOperator : ℤ[T;T⁻¹][T;T⁻¹][X][X] :=
  figureEightOp (LaurentPolynomial.C (LaurentPolynomial.T 1)) (LaurentPolynomial.T 1)

/-- The polynomial of the figure-eight knot, the operator at `q = 1`. -/
def figureEightA : ℤ[T;T⁻¹][X][X] :=
  C ((C (LaurentPolynomial.T 1) ^ 2 * X ^ 2 - 1) ^ 2) * figureEightCubic

/-- The operator at `q = 1`. -/
theorem map_one_figureEightOperator :
    figureEightOperator.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1)) =
      figureEightA := by
  rw [figureEightOperator, map_figureEightOp, figureEightA, figureEightCubic]
  simpa using figureEightOp_one (LaurentPolynomial.T 1 : ℤ[T;T⁻¹])

/-- The order of the operator is three. -/
theorem natDegree_figureEightOperator : figureEightOperator.natDegree = 3 := by
  refine le_antisymm (natDegree_figureEightOp_le _ _) (le_trans ?_ (natDegree_map_le
    (f := mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1))))
  rw [map_one_figureEightOperator, figureEightA, natDegree_C_mul, natDegree_figureEightCubic]
  intro h
  have := congrArg (fun p : ℤ[T;T⁻¹][X] => p.coeff 0) h
  simp [sq] at this

/-- **The operator of the figure-eight knot is primitive.** -/
theorem isPrimitive_figureEightOperator :
    Polynomial.IsPrimitive (R := ℤ[T;T⁻¹][T;T⁻¹][X]) figureEightOperator := by
  intro r hr
  set a : ℤ[T;T⁻¹][T;T⁻¹] := LaurentPolynomial.C (LaurentPolynomial.T 1) with ha
  set q : ℤ[T;T⁻¹][T;T⁻¹] := LaurentPolynomial.T 1 with hq
  have ha' : IsUnit a := (LaurentPolynomial.isUnit_T 1).map LaurentPolynomial.C
  have hq' : IsUnit q := LaurentPolynomial.isUnit_T 1
  have hc : ∀ i < 4, r ∣ figureEightCoeff (C a) (C q) X i := fun i hi =>
    coeff_figureEightOp a q hi ▸ (C_dvd_iff_dvd_coeff _ _).1 hr i
  have hlead : IsUnit (figureEightCoeff (C a) (C q) X 0).leadingCoeff := by
    have e : figureEightCoeff (C a) (C q) X 0 = C (a ^ 2 * q ^ 5) * X ^ 2 *
        (C (a ^ 2) * X + C (-1)) * (C (a ^ 2 * q ^ 8) * X ^ 2 + C 0 * X + C (-1)) *
        (C (a ^ 2 * q ^ 10) * X ^ 2 + C 0 * X + C (-1)) := by
      rw [figureEightCoeff]
      simp only [map_pow, map_mul, map_neg, map_one, map_zero]
      ring
    rw [e, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_X_pow, leadingCoeff_linear (ha'.pow 2).ne_zero,
      leadingCoeff_quadratic ((ha'.pow 2).mul (hq'.pow 8)).ne_zero,
      leadingCoeff_quadratic ((ha'.pow 2).mul (hq'.pow 10)).ne_zero]
    exact (((((ha'.pow 2).mul (hq'.pow 5)).mul isUnit_one).mul (ha'.pow 2)).mul
      ((ha'.pow 2).mul (hq'.pow 8))).mul ((ha'.pow 2).mul (hq'.pow 10))
  obtain ⟨s, hs⟩ := hc 0 (by norm_num)
  have hr' : IsUnit r.leadingCoeff := by
    rw [hs, leadingCoeff_mul] at hlead
    exact isUnit_of_mul_isUnit_left hlead
  -- the specialisation at `(1, 2)`
  let φ : ℤ[T;T⁻¹][T;T⁻¹] →+* ℚ :=
    LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) 1)
      (Units.mk0 2 two_ne_zero)
  have hφa : φ a = 1 := by simp [φ, ha]
  have hφq : φ q = 2 := by simp [φ, hq]
  have hd : ∀ i < 4, r.map φ ∣ figureEightCoeff (1 : ℚ[X]) 2 X i := fun i hi => by
    refine (map_dvd (mapRingHom φ) (hc i hi)).trans (dvd_of_eq ?_)
    rw [map_figureEightCoeff]
    simp [hφa, hφq, map_ofNat]
  have h0 := hd 0 (by norm_num)
  have h1 := hd 1 (by norm_num)
  have h3 := hd 3 (by norm_num)
  have dx : r.map φ ∣ 61689600 * (X : ℚ[X]) ^ 2 := by
    refine (dvd_add (h0.mul_left (-2798880 - 2848 * X + 55931392 * X ^ 2 + 10752 * X ^ 3 -
        178946048 * X ^ 4))
      (h3.mul_left (-108885 - 6619136 * X + 29010176 * X ^ 2 + 1409286144 * X ^ 3 -
        1431568384 * X ^ 4))).trans (dvd_of_eq ?_)
    simp only [figureEightCoeff]
    ring
  have hu : IsUnit (r.map φ) := by
    refine isUnit_of_dvd_unit ((dvd_add (h1.mul_left (61689600 * (1 + 32 * X)))
      (dx.mul_left (1024 - (1 + 32 * X) * (-1220 + 36160 * X + 205632 * X ^ 2 - 3535872 * X ^ 3 -
        5079040 * X ^ 4 + 64225280 * X ^ 5 + 33554432 * X ^ 6 - 268435456 * X ^ 7)))).trans
        (dvd_of_eq (b := C (61689600 : ℚ)) ?_)) (isUnit_C.2 (isUnit_iff_ne_zero.2 (by norm_num)))
    rw [map_ofNat]
    simp only [figureEightCoeff]
    ring
  have hdeg : r.natDegree = 0 := by
    rw [← natDegree_map_of_leadingCoeff_ne_zero φ (hr'.map φ).ne_zero]
    exact natDegree_eq_zero_of_isUnit hu
  rw [eq_C_of_natDegree_eq_zero hdeg]
  refine isUnit_C.2 ?_
  rwa [leadingCoeff, hdeg] at hr'

/-- The rational functions are the fractions of `ℤ[a^±1, q^±1]`. -/
theorem isFractionRing_laurentToAQField :
    @IsFractionRing ℤ[T;T⁻¹][T;T⁻¹] _ AQField _ laurentToAQField.toAlgebra := by
  let := laurentToAQField.toAlgebra
  have hinj := laurentToAQField_injective
  have : FaithfulSMul ℤ[T;T⁻¹][T;T⁻¹] AQField :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  refine IsFractionRing.of_field _ _ fun z => ?_
  have hpoly : ∀ p : MvPolynomial (Fin 2) ℚ, ∃ x y : ℤ[T;T⁻¹][T;T⁻¹], y ≠ 0 ∧
      algebraMap (MvPolynomial (Fin 2) ℚ) AQField p * laurentToAQField y = laurentToAQField x := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨((c.num : ℤ) : ℤ[T;T⁻¹][T;T⁻¹]), ((c.den : ℕ) : ℤ[T;T⁻¹][T;T⁻¹]), ?_, ?_⟩
      · intro h
        have h' := congrArg laurentToAQField h
        simp [c.den_ne_zero] at h'
      · rw [map_natCast, map_intCast, ← map_natCast (algebraMap (MvPolynomial (Fin 2) ℚ) AQField),
          ← map_intCast (algebraMap (MvPolynomial (Fin 2) ℚ) AQField), ← map_mul]
        congr 1
        rw [← map_natCast (MvPolynomial.C (σ := Fin 2) (R := ℚ)),
          ← map_intCast (MvPolynomial.C (σ := Fin 2) (R := ℚ)), ← map_mul,
          Rat.mul_den_eq_num]
    | add p p' hp hp' =>
      obtain ⟨x, y, hy, e⟩ := hp
      obtain ⟨x', y', hy', e'⟩ := hp'
      refine ⟨x * y' + x' * y, y * y', mul_ne_zero hy hy', ?_⟩
      rw [map_add, map_add, map_mul, map_mul, map_mul, ← e, ← e']
      ring
    | mul_X p i hp =>
      obtain ⟨x, y, hy, e⟩ := hp
      refine ⟨x * ![LaurentPolynomial.C (LaurentPolynomial.T 1), LaurentPolynomial.T 1] i, y, hy,
        ?_⟩
      have hi : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (MvPolynomial.X i) = laurentToAQField
          (![LaurentPolynomial.C (LaurentPolynomial.T 1), LaurentPolynomial.T 1] i) := by
        fin_cases i
        · exact laurentToAQField_a.symm
        · exact laurentToAQField_q.symm
      rw [map_mul, map_mul, ← e, ← hi]
      ring
  obtain ⟨p, d, hd, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) ℚ) z
  obtain ⟨x, y, hy, e⟩ := hpoly p
  obtain ⟨x', y', hy', e'⟩ := hpoly d
  refine ⟨x * y', y * x', ?_⟩
  have hy0 := (map_ne_zero_iff _ hinj).2 hy
  have hd0 := (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField)).2
    (nonZeroDivisors.ne_zero hd)
  have hy0' := (map_ne_zero_iff _ hinj).2 hy'
  rw [RingHom.algebraMap_toAlgebra, map_mul, map_mul, ← e, ← e']
  field_simp

/-- `q - 1` divides what vanishes at `q = 1`. -/
theorem sub_one_dvd_of_eval₂_one_eq_zero {R : Type*} [CommRing R] {r : R[T;T⁻¹]}
    (h : LaurentPolynomial.eval₂ (RingHom.id R) 1 r = 0) : LaurentPolynomial.T 1 - 1 ∣ r := by
  have key : ∀ s : R[T;T⁻¹], LaurentPolynomial.T 1 - 1 ∣
      s - LaurentPolynomial.C (LaurentPolynomial.eval₂ (RingHom.id R) 1 s) := by
    intro s
    induction s using LaurentPolynomial.induction_on' with
    | add s s' hs hs' =>
      rw [map_add, map_add, add_sub_add_comm]
      exact dvd_add hs hs'
    | C_mul_T n c =>
      rw [LaurentPolynomial.eval₂_C_mul_T, one_zpow, Units.val_one, mul_one, RingHom.id_apply,
        ← mul_sub_one]
      refine Dvd.dvd.mul_left ?_ _
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · rw [show LaurentPolynomial.T (R := R) (m : ℤ) = LaurentPolynomial.T 1 ^ m by simp]
        simpa using sub_dvd_pow_sub_pow (LaurentPolynomial.T 1 : R[T;T⁻¹]) 1 m
      · refine ((LaurentPolynomial.isUnit_T (R := R) (m : ℤ)).dvd_mul_left).1 ?_
        rw [mul_sub, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one,
          show LaurentPolynomial.T (R := R) (m : ℤ) = LaurentPolynomial.T 1 ^ m by simp]
        rw [dvd_sub_comm]
        simpa using sub_dvd_pow_sub_pow (LaurentPolynomial.T 1 : R[T;T⁻¹]) 1 m
  simpa [h] using key r

/-- The sum of the figure-eight knot has no zeros. -/
theorem figureEightSeq_ne_zero (n : ℕ) : figureEightSeq AQField.a AQField.q n ≠ 0 := by
  set u : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero with hu
  have hv : ∀ z : ℤ, z ≠ 0 → u ^ z ≠ 1 := fun z hz h => by
    obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_pow_eq_one.1
      (isOfFinOrder_iff_zpow_eq_one.2 ⟨z, hz, h⟩)
    have h1 := congrArg (fun w : (RatFunc ℚ)ˣ => (w : RatFunc ℚ)) he
    simp only [hu, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ← RatFunc.algebraMap_X,
      ← map_pow, ← map_one (algebraMap ℚ[X] (RatFunc ℚ))] at h1
    have h2 := congrArg natDegree (RatFunc.algebraMap_injective ℚ h1)
    rw [natDegree_X_pow, natDegree_one] at h2
    omega
  have hshift : ∀ c t : ℤ, Specialises (powHom u 1)
      (shiftBrc (AQField.a * AQField.q ^ c) AQField.q t) (shiftBrc (u * u ^ c) u t) := fun c t => by
    rw [shiftBrc_mul_zpow, shiftBrc_mul_zpow]
    have h1 := specialises_zpow_mul u 1 1 (c + t)
    have h2 := specialises_zpow_mul u 1 (-1) (-(c + t))
    refine (?_ : Specialises _ _ _).sub ?_
    · simpa [zpow_add] using h1
    · simpa [zpow_add, mul_comm, mul_left_comm] using h2
  have hprod : ∀ (c : ℤ) (m : ℕ), Specialises (powHom u 1)
      (shiftProd (AQField.a * AQField.q ^ c) AQField.q m)
      (shiftProd (u * u ^ c) u m) := fun c m => by
    rw [shiftProd_natCast, shiftProd_natCast]
    exact Specialises.prod _ fun t _ => hshift c t
  have hbrc : ∀ z : ℤ, Specialises (powHom u 1) (brc AQField.q z) (brc u z) := fun z => by
    refine (?_ : Specialises _ _ _).sub ?_
    · simpa using specialises_zpow_mul u 1 0 z
    · simpa using specialises_zpow_mul u 1 0 (-z)
  have hfact : ∀ m : ℕ, qFact u (m : ℤ) ≠ 0 := fun m => by
    rw [qFact_natCast_eq_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by
      simpa using brc_ne_zero u hv one_ne_zero (n := (i : ℤ) + 1) (by omega)
  have hinv : ∀ m : ℕ, Specialises (powHom u 1) (qFactInv AQField.q m) (qFactInv u m) := fun m => by
    rw [qFactInv_of_nonneg _ (Nat.cast_nonneg m), qFactInv_of_nonneg _ (Nat.cast_nonneg m)]
    refine Specialises.inv ?_ (hfact m)
    rw [qFact_natCast_eq_prod, qFact_natCast_eq_prod]
    exact Specialises.prod _ fun i _ => hbrc _
  have hval : figureEightSeq u u n = 1 := by
    rw [figureEightSeq, Finset.sum_eq_single 0]
    · rw [figureEightTerm, Nat.cast_zero, add_zero, sub_zero,
        qFactInv_of_nonneg _ le_rfl, qFactInv_of_nonneg _ (Nat.cast_nonneg n)]
      have e : shiftProd u u (n : ℤ) = qFact u (n : ℤ) := by
        rw [shiftProd_natCast, qFact_natCast_eq_prod]
        refine Finset.prod_congr rfl fun t _ => ?_
        simp [shiftBrc, brc, zpow_add, mul_comm]
      rw [e]
      field_simp [hfact n]
      simp [shiftProd, qFact]
    · intro s _ hs
      rw [figureEightTerm, shiftProd_natCast (u * u ^ (-1 : ℤ)),
        Finset.prod_eq_zero (Finset.mem_range.2 (Nat.pos_of_ne_zero hs)) (by simp [shiftBrc])]
      ring
    · simp
  refine Specialises.ne_zero (φ := powHom u 1) (y := figureEightSeq u u n) ?_
    (by rw [hval]; exact one_ne_zero)
  refine Specialises.sum _ fun s hs => ?_
  have hs' : s ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
  rw [figureEightTerm, figureEightTerm, ← Nat.cast_add, ← Nat.cast_sub hs']
  refine ((((?_ : Specialises _ _ _)).mul (hprod _ _)).mul (hinv _)).mul (hinv _)
  simpa using hprod 0 (n + s)

/-- The sum of the figure-eight knot has the recurrence of order three. -/
theorem isRecursion_figureEightSeq :
    IsRecursion ((AQField.q : AQField) ^ 2) (figureEightSeq AQField.a AQField.q)
      (figureEightOperator.map (mapRingHom laurentToAQField)) := by
  rw [figureEightOperator, map_figureEightOp, laurentToAQField_a, laurentToAQField_q]
  intro n
  have h := figureEightSeq_recurrence (a := AQField.a)
    (zpow_ne_one_of_independent independent_AQField) n
  rw [Polynomial.sum_over_range' _ (by simp) 4
    (Nat.lt_succ_iff.2 (natDegree_figureEightOp_le _ _))]
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) h
  rw [coeff_figureEightOp _ _ (Finset.mem_range.1 hi), ← coe_evalRingHom, map_figureEightCoeff,
    smul_eq_mul, pow_mul]
  simp

/-- **The recurrence has least order.** -/
theorem three_le_natDegree_of_isRecursion {β : AQField[X][X]} (hβ : β ≠ 0)
    (hrec : IsRecursion ((AQField.q : AQField) ^ 2) (figureEightSeq AQField.a AQField.q) β) :
    3 ≤ β.natDegree := by
  let := laurentToAQField.toAlgebra
  have := isFractionRing_laurentToAQField
  have := uniqueFactorizationMonoid_laurent
  set ψ := LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1
  have hinj : Function.Injective fun n : ℕ =>
      laurentToAQField ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹][T;T⁻¹]) ^ 2) ^ n := by
    intro m n h
    by_contra hne
    refine zpow_ne_one_of_independent independent_AQField (2 * (m : ℤ) - 2 * n) (by omega) ?_
    have h1 : AQField.q ^ (2 * m) = AQField.q ^ (2 * n) := Units.ext (by
      simpa only [map_pow, laurentToAQField_q, ← pow_mul, Units.val_pow_eq_pow_val] using h)
    rw [zpow_sub, show 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; rfl,
      show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, zpow_natCast,
      h1, mul_inv_cancel]
  have hp : (LaurentPolynomial.T 1 - 1 : ℤ[T;T⁻¹][T;T⁻¹]) ≠ 0 := fun h => by
    have h' := congrArg laurentToAQField h
    rw [map_sub, laurentToAQField_q, map_one, map_zero, sub_eq_zero, Units.val_eq_one] at h'
    exact zpow_ne_one_of_independent independent_AQField 1 one_ne_zero (by simpa using h')
  have hat := map_one_figureEightOperator
  rw [figureEightA] at hat
  rw [← natDegree_figureEightOperator]
  exact natDegree_le_of_prime_at_one (ι := laurentToAQField) (ψ := ψ)
    (q := (LaurentPolynomial.T 1) ^ 2) (f := figureEightSeq AQField.a AQField.q) rfl hinj
    (by simp [ψ]) hp (by simp [ψ]) (fun r hr => sub_one_dvd_of_eval₂_one_eq_zero hr)
    (α := figureEightOperator)
    ⟨0, fun n _ => by rw [map_pow, laurentToAQField_q]; exact isRecursion_figureEightSeq n⟩
    (fun h => by
      have := congrArg (fun p : ℤ[T;T⁻¹][X] => p.coeff 0) h
      simp [sq] at this)
    prime_figureEightCubic (by rw [natDegree_figureEightCubic, natDegree_figureEightOperator]) hat
    (by simpa [figureEightSeq_ne_zero] using Set.infinite_univ) hβ
    (by rw [map_pow, laurentToAQField_q]; exact hrec)

/-- **The Q-deformed A-polynomial of the sum of the figure-eight knot.** -/
theorem isQDeformedAPolynomial_figureEightSeq :
    IsQDeformedAPolynomial (figureEightSeq AQField.a AQField.q) figureEightA :=
  ⟨figureEightOperator, isPrimitive_figureEightOperator, isRecursion_figureEightSeq,
    fun _ hβ hrec => natDegree_figureEightOperator.le.trans
      (three_le_natDegree_of_isRecursion hβ hrec),
    map_one_figureEightOperator.symm⟩

/-- **It is unique up to a unit.** -/
theorem eq_of_isQDeformedAPolynomial_figureEightSeq {A : ℤ[T;T⁻¹][X][X]}
    (hA : IsQDeformedAPolynomial (figureEightSeq AQField.a AQField.q) A) :
    ∃ r : ℤ[T;T⁻¹], IsUnit r ∧ A = C (C r) * figureEightA := by
  obtain ⟨γ', hγ', hrec', hmin', rfl⟩ := hA
  let := laurentToAQField.toAlgebra
  have := isFractionRing_laurentToAQField
  have := uniqueFactorizationMonoid_laurent
  have hne : ∀ γ : ℤ[T;T⁻¹][T;T⁻¹][X][X], γ.IsPrimitive → γ.map (mapRingHom laurentToAQField) ≠ 0 :=
    fun γ hγ => (Polynomial.map_ne_zero_iff (map_injective _ laurentToAQField_injective)).2
      hγ.ne_zero
  have h3 := three_le_natDegree_of_isRecursion (hne _ hγ') hrec'
  have hd := hmin' _ (hne _ isPrimitive_figureEightOperator) isRecursion_figureEightSeq
  have hinj : Function.Injective (mapRingHom laurentToAQField) :=
    map_injective _ laurentToAQField_injective
  have he := natDegree_map_eq_of_injective hinj figureEightOperator
  have he' := natDegree_map_eq_of_injective hinj γ'
  rw [natDegree_figureEightOperator] at he
  obtain ⟨u, v, hu, hv, huv⟩ := recursion_C_mul_eq isRecursion_figureEightSeq hrec'
    (hne _ isPrimitive_figureEightOperator) (hne _ hγ')
    (fun β hβ hrec => he.le.trans (three_le_natDegree_of_isRecursion hβ hrec))
    (by rw [he']; exact hd)
  obtain ⟨r, hr, rfl⟩ := exists_isUnit_mul_eq (F := AQField) isPrimitive_figureEightOperator hγ'
    hu hv huv
  refine ⟨LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1 r, hr.map _, ?_⟩
  rw [Polynomial.map_mul, map_C, map_one_figureEightOperator, coe_mapRingHom, map_C]

/-- **The cubic is the reduction of the A-polynomial.** -/
theorem figureEightA_reduces {A : ℤ[T;T⁻¹][X][X]}
    (hA : IsQDeformedAPolynomial (figureEightSeq AQField.a AQField.q) A) :
    Squarefree figureEightCubic ∧ ∀ p : ℤ[T;T⁻¹][X][X], Irreducible p →
      (p ∣ figureEightCubic ↔ p ∣ A ∧ 0 < p.natDegree ∧ ∃ j, 0 < (p.coeff j).natDegree) := by
  obtain ⟨r, hr, rfl⟩ := eq_of_isQDeformedAPolynomial_figureEightSeq hA
  have := uniqueFactorizationMonoid_laurentOne
  refine ⟨irreducible_figureEightCubic.squarefree, fun p hp => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨w, hw⟩ := hp.associated_of_dvd irreducible_figureEightCubic h
    obtain ⟨z, hz, hzw⟩ := Polynomial.isUnit_iff.1 w⁻¹.isUnit
    obtain ⟨z', hz', rfl⟩ := Polynomial.isUnit_iff.1 hz
    have e : p = figureEightCubic * C (C z') := by
      rw [hzw, ← hw, mul_assoc, Units.mul_inv, mul_one]
    have hz0 : z' ≠ 0 := hz'.ne_zero
    refine ⟨h.trans (dvd_mul_of_dvd_right (dvd_mul_left _ _) _), ?_, 3, ?_⟩
    · rw [e, natDegree_mul_C (C_ne_zero.2 hz0), natDegree_figureEightCubic]
      norm_num
    · rw [e, coeff_mul_C, natDegree_mul_C hz0, figureEightCubic, (coeff_figureEightCubicAt _).2.2]
      have hc : (C (LaurentPolynomial.T 1 : ℤ[T;T⁻¹])) ^ 3 ≠ 0 :=
        pow_ne_zero _ (C_ne_zero.2 (LaurentPolynomial.isUnit_T 1).ne_zero)
      rw [← C_1, natDegree_mul (mul_ne_zero (neg_ne_zero.2 hc) (pow_ne_zero _ X_ne_zero))
        (X_sub_C_ne_zero 1), natDegree_X_sub_C]
      omega
  · obtain ⟨h, hdeg, -⟩ := h
    rw [figureEightA, ← mul_assoc, ← map_mul] at h
    refine (hp.prime.dvd_or_dvd h).resolve_left fun hc => ?_
    have hne : C (r : ℤ[T;T⁻¹]) * (C (LaurentPolynomial.T 1) ^ 2 * X ^ 2 - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (C_ne_zero.2 hr.ne_zero) fun h0 => by
        have := congrArg (fun p : ℤ[T;T⁻¹][X] => p.coeff 0) h0
        simp [sq] at this
    have := natDegree_le_of_dvd hc (C_ne_zero.2 hne)
    rw [natDegree_C] at this
    omega

/-- **Every reduction is the cubic up to a unit.** -/
theorem associated_figureEightCubic {A₀ A : ℤ[T;T⁻¹][X][X]}
    (hA₀ : IsQDeformedAPolynomial (figureEightSeq AQField.a AQField.q) A₀) (hsq : Squarefree A)
    (h : ∀ p : ℤ[T;T⁻¹][X][X], Irreducible p →
      (p ∣ A ↔ p ∣ A₀ ∧ 0 < p.natDegree ∧ ∃ j, 0 < (p.coeff j).natDegree)) :
    Associated figureEightCubic A := by
  have := uniqueFactorizationMonoid_laurentOne
  obtain ⟨-, hred⟩ := figureEightA_reduces hA₀
  obtain ⟨B, rfl⟩ := (h _ irreducible_figureEightCubic).2
    ((hred _ irreducible_figureEightCubic).1 dvd_rfl)
  refine associated_mul_unit_right _ _ (by_contra fun hB => ?_)
  obtain ⟨p, hp, hpB⟩ := WfDvdMonoid.exists_irreducible_factor hB (right_ne_zero_of_mul hsq.ne_zero)
  have hass := hp.associated_of_dvd irreducible_figureEightCubic
    ((hred p hp).2 ((h p hp).1 (dvd_mul_of_dvd_right hpB _)))
  exact irreducible_figureEightCubic.not_isUnit
    (hsq _ (mul_dvd_mul_left _ (hass.symm.dvd.trans hpB)))

end Homfly.SymColour
