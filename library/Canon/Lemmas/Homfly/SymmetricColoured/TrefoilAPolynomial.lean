/-
The Q-deformed A-polynomial of the trefoil.
-/
import Canon.Homfly.QDeformedAPolynomial
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilMinimal
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The Q-deformed A-polynomial of the trefoil

Over `ℤ[a^±1, q^±1]` the operator of order two of the trefoil is primitive: the leading coefficient
of its constant term is a unit, and at `(a, q) = (1, 2)` its first and last coefficients are
coprime.  As it has least order, every other primitive operator of least order is a unit multiple
of it, so the Q-deformed A-polynomial is its value at `q = 1` up to a unit.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.isQDeformedAPolynomial_trefoilSeq`: the polynomial of the trefoil;
* `Homfly.SymColour.eq_of_isQDeformedAPolynomial_trefoilSeq`: it is unique up to a unit.
-/

noncomputable section

open Polynomial QHolonomic
open scoped LaurentPolynomial

namespace Homfly.SymColour

/-- The Laurent polynomials in two variables over `ℤ` form a unique factorisation domain. -/
theorem uniqueFactorizationMonoid_laurent :
    UniqueFactorizationMonoid ℤ[T;T⁻¹][T;T⁻¹] := by
  have : UniqueFactorizationMonoid ℤ[T;T⁻¹] :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (Polynomial.X : ℤ[X])) _
  exact UniqueFactorizationMonoid.of_isLocalization
    (Submonoid.powers (Polynomial.X : (ℤ[T;T⁻¹])[X])) _

/-- The evaluation of a Laurent polynomial as a sum over its coefficients. -/
theorem eval₂_eq_coeff_sum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Sˣ)
    (p : R[T;T⁻¹]) :
    LaurentPolynomial.eval₂ f x p = p.coeff.sum fun j r => f r * ((x ^ j : Sˣ) : S) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    exact (Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [map_add, add_mul]).symm
  | C_mul_T n r =>
    rw [LaurentPolynomial.eval₂_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    exact (Finsupp.sum_single_index
      (h := fun (j : ℤ) (c : R) => f c * ((x ^ j : Sˣ) : S)) (by simp)).symm

/-- The map of `ℤ[a^±1, q^±1]` into `ℚ(a, q)` is injective. -/
theorem laurentToAQField_injective : Function.Injective laurentToAQField := by
  classical
  rw [injective_iff_map_eq_zero]
  intro f hf
  set t := f.coeff.support with ht
  set s := t.biUnion fun j => (f.coeff j).coeff.support with hs
  have h := linearIndependent_iff'.1 QuiverSeries.linearIndependent_monomial (s ×ˢ t)
    (fun p => (((f.coeff p.2).coeff p.1 : ℤ) : ℚ)) ?_
  · refine AddMonoidAlgebra.ext (Finsupp.ext fun j =>
      AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_))
    by_cases hj : j ∈ t
    · by_cases hi : i ∈ s
      · simpa using h (i, j) (Finset.mem_product.2 ⟨hi, hj⟩)
      · have h1 : i ∉ (f.coeff j).coeff.support := fun h1 =>
          hi (Finset.mem_biUnion.2 ⟨j, hj, h1⟩)
        simpa using h1
    · simp [Finsupp.notMem_support_iff.1 hj]
  · rw [Finset.sum_product_right, ← hf, laurentToAQField, eval₂_eq_coeff_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [QuiverSeries.eval₂_eq_sum, Finsupp.sum_of_support_subset _ (s := s) ?_ _ (by simp),
      Finset.sum_mul]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [QuiverSeries.intCast_smul, Units.val_mul, mul_assoc]
    · exact fun i hi => Finset.mem_biUnion.2 ⟨j, hj, hi⟩

/-- The image of `a`. -/
theorem laurentToAQField_a :
    laurentToAQField (LaurentPolynomial.C (LaurentPolynomial.T 1)) = AQField.a := by
  simp [laurentToAQField]

/-- The image of `q`. -/
theorem laurentToAQField_q : laurentToAQField (LaurentPolynomial.T 1) = AQField.q := by
  simp [laurentToAQField]

/-- The operator of the trefoil over `ℤ[a^±1, q^±1]`. -/
def trefoilOperator : ℤ[T;T⁻¹][T;T⁻¹][X][X] :=
  trefoilOp (LaurentPolynomial.C (LaurentPolynomial.T 1)) (LaurentPolynomial.T 1)

/-- The polynomial of the trefoil, the operator at `q = 1`. -/
def trefoilA : ℤ[T;T⁻¹][X][X] :=
  trefoilOp (LaurentPolynomial.T 1) 1

/-- The operator in `ℚ(a, q)`. -/
theorem map_trefoilOperator :
    trefoilOperator.map (mapRingHom laurentToAQField) =
      trefoilOp (AQField.a : AQField) AQField.q := by
  rw [trefoilOperator, map_trefoilOp, laurentToAQField_a, laurentToAQField_q]

/-- The operator at `q = 1`. -/
theorem map_one_trefoilOperator :
    trefoilOperator.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1)) =
      trefoilA := by
  rw [trefoilOperator, trefoilA, map_trefoilOp]
  simp

/-- The coefficients of an operator of order two. -/
theorem coeff_trefoilOp {R : Type*} [CommRing R] (a q : R) :
    (trefoilOp a q).coeff 0 = C a * trefoilC₀ (C a) (C q) X ∧
      (trefoilOp a q).coeff 2 = C a * trefoilC₂ (C a) (C q) X := by
  simp [trefoilOp, coeff_C, coeff_X, -map_mul]

/-- The operator has order at most two. -/
theorem natDegree_trefoilOp_le {R : Type*} [CommRing R] (a q : R) :
    (trefoilOp a q).natDegree ≤ 2 := by
  unfold trefoilOp
  compute_degree

/-- The operator over `ℤ[a^±1, q^±1]` has order at most two. -/
theorem natDegree_trefoilOperator_le : trefoilOperator.natDegree ≤ 2 :=
  natDegree_trefoilOp_le _ _

/-- **The operator of the trefoil is primitive.** -/
theorem isPrimitive_trefoilOperator :
    Polynomial.IsPrimitive (R := ℤ[T;T⁻¹][T;T⁻¹][X]) trefoilOperator := by
  intro r hr
  set a : ℤ[T;T⁻¹][T;T⁻¹] := LaurentPolynomial.C (LaurentPolynomial.T 1) with ha
  set q : ℤ[T;T⁻¹][T;T⁻¹] := LaurentPolynomial.T 1 with hq
  have ha' : IsUnit a := (LaurentPolynomial.isUnit_T 1).map LaurentPolynomial.C
  have hq' : IsUnit q := LaurentPolynomial.isUnit_T 1
  have h0 := (C_dvd_iff_dvd_coeff _ _).1 hr 0
  have h2 := (C_dvd_iff_dvd_coeff _ _).1 hr 2
  rw [trefoilOperator, (coeff_trefoilOp _ _).1, ← ha, ← hq] at h0
  rw [trefoilOperator, (coeff_trefoilOp _ _).2, ← ha, ← hq] at h2
  -- the leading coefficient of the constant term is a unit
  have e : C a * trefoilC₀ (C a) (C q) X = C a * ((C (a ^ 2) * X + C (-1)) *
      (C (a ^ 2 * q ^ 6) * X ^ 2 + C 0 * X + C (-1))) := by
    rw [trefoilC₀]
    simp only [map_pow, map_mul, map_neg, map_one, map_zero]
    ring
  have hlead : IsUnit (C a * trefoilC₀ (C a) (C q) X).leadingCoeff := by
    rw [e, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_linear (ha'.pow 2).ne_zero,
      leadingCoeff_quadratic ((ha'.pow 2).mul (hq'.pow 6)).ne_zero]
    exact ha'.mul ((ha'.pow 2).mul ((ha'.pow 2).mul (hq'.pow 6)))
  obtain ⟨s, hs⟩ := h0
  have hr' : IsUnit r.leadingCoeff := by
    rw [hs, leadingCoeff_mul] at hlead
    exact isUnit_of_mul_isUnit_left hlead
  -- the specialisation at `(1, 2)`
  let φ : ℤ[T;T⁻¹][T;T⁻¹] →+* ℚ :=
    LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) 1)
      (Units.mk0 2 two_ne_zero)
  have hφa : φ a = 1 := by simp [φ, ha]
  have hφq : φ q = 2 := by simp [φ, hq]
  have d0 : r.map φ ∣ ((X : ℚ[X]) - 1) * (64 * X ^ 2 - 1) := by
    refine (Polynomial.map_dvd φ ⟨s, hs⟩).trans (dvd_of_eq ?_)
    simp [trefoilC₀, hφa, hφq, map_ofNat]
    norm_num
  have d2 : r.map φ ∣ -64 * (X : ℚ[X]) ^ 3 * (16 * X - 1) * (4 * X ^ 2 - 1) := by
    refine (Polynomial.map_dvd φ h2).trans (dvd_of_eq ?_)
    simp [trefoilC₂, hφa, hφq, map_ofNat]
    norm_num
  have hu : IsUnit (r.map φ) := by
    refine isUnit_of_dvd_unit ((dvd_add
      (d0.mul_left (8640 + 8640 * X + 561600 * X ^ 2 + 3956992 * X ^ 3 - 2396928 * X ^ 4 -
        15978496 * X ^ 5))
      (d2.mul_left (53053 + 196608 * X - 249664 * X ^ 2))).trans
        (dvd_of_eq (b := C (8640 : ℚ)) ?_)) (isUnit_C.2 (isUnit_iff_ne_zero.2 (by norm_num)))
    rw [map_ofNat]
    ring
  have hdeg : r.natDegree = 0 := by
    rw [← natDegree_map_of_leadingCoeff_ne_zero φ (hr'.map φ).ne_zero]
    exact natDegree_eq_zero_of_isUnit hu
  rw [eq_C_of_natDegree_eq_zero hdeg]
  refine isUnit_C.2 ?_
  rwa [leadingCoeff, hdeg] at hr'

/-- The sequence of the trefoil has the recurrence of order two in `ℚ(a, q)`. -/
theorem isRecursion_trefoilSeq :
    IsRecursion ((AQField.q : AQField) ^ 2) (trefoilSeq AQField.a AQField.q)
      (trefoilOperator.map (mapRingHom laurentToAQField)) := by
  rw [map_trefoilOperator]
  exact isRecursion_trefoilOp two_ne_zero (zpow_ne_one_of_independent independent_AQField)

/-- **The Q-deformed A-polynomial of the trefoil.** -/
theorem isQDeformedAPolynomial_trefoilSeq :
    IsQDeformedAPolynomial (trefoilSeq AQField.a AQField.q) trefoilA := by
  refine ⟨trefoilOperator, isPrimitive_trefoilOperator, isRecursion_trefoilSeq, fun β hβ hrec => ?_,
    map_one_trefoilOperator.symm⟩
  by_contra h
  have := natDegree_trefoilOperator_le
  exact hβ (trefoil_first_order (by omega) hrec)

/-- Proportional primitive polynomials differ by a unit. -/
theorem exists_unit_of_C_mul_eq {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {γ γ' : R[X][X]} (hγ : γ.IsPrimitive) (hγ' : γ'.IsPrimitive) {u v : R[X]} (hu : u ≠ 0)
    (h : C u * γ' = C v * γ) : ∃ r : R, IsUnit r ∧ γ' = C (C r) * γ := by
  let : StrongNormalizationMonoid R[X] := UniqueFactorizationMonoid.strongNormalizationMonoid
  let : StrongNormalizedGCDMonoid R[X] :=
    UniqueFactorizationMonoid.toStrongNormalizedGCDMonoid R[X]
  have hc := congrArg (Polynomial.content (R := R[X])) h
  rw [Polynomial.content_C_mul, Polynomial.content_C_mul, hγ.content_eq_one, hγ'.content_eq_one,
    mul_one, mul_one,
    normalize_eq_normalize_iff] at hc
  obtain ⟨w, hw⟩ := associated_of_dvd_dvd hc.1 hc.2
  obtain ⟨r, hr, hrw⟩ := Polynomial.isUnit_iff.1 w.isUnit
  refine ⟨r, hr, mul_left_cancel₀ (C_ne_zero.2 hu) ?_⟩
  rw [h, ← mul_assoc, ← map_mul, hrw, hw]

set_option maxSynthPendingDepth 3 in
/-- **The Q-deformed A-polynomial of the trefoil is unique up to a unit.** -/
theorem eq_of_isQDeformedAPolynomial_trefoilSeq {A : ℤ[T;T⁻¹][X][X]}
    (hA : IsQDeformedAPolynomial (trefoilSeq AQField.a AQField.q) A) :
    ∃ r : ℤ[T;T⁻¹], IsUnit r ∧ A = C (C r) * trefoilA := by
  obtain ⟨γ', hγ', hrec', hmin', rfl⟩ := hA
  set ι := mapRingHom laurentToAQField with hι
  have hinj : Function.Injective ι := map_injective _ laurentToAQField_injective
  have hne : trefoilOperator.map ι ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).2 isPrimitive_trefoilOperator.ne_zero
  have hdeg' : γ'.natDegree ≤ 2 :=
    (hmin' _ hne isRecursion_trefoilSeq).trans
      (natDegree_map_le.trans natDegree_trefoilOperator_le)
  set c := trefoilOperator.coeff 2
  set c' := γ'.coeff 2
  have hzero : C c * γ' - C c' * trefoilOperator = 0 := by
    refine (Polynomial.map_eq_zero_iff hinj).1 (trefoil_first_order ?_ ?_)
    · refine natDegree_map_le.trans ((natDegree_le_iff_coeff_eq_zero).2 fun N hN => ?_)
      rw [coeff_sub, coeff_C_mul, coeff_C_mul]
      rcases (show N = 2 ∨ 2 < N by omega) with rfl | hN'
      · ring
      · rw [coeff_eq_zero_of_natDegree_lt (hdeg'.trans_lt hN'),
          coeff_eq_zero_of_natDegree_lt (natDegree_trefoilOperator_le.trans_lt hN')]
        ring
    · refine isRecursion_iff.2 fun n => ?_
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, opValue_sub,
        opValue_C_mul, opValue_C_mul, isRecursion_iff.1 hrec' n,
        isRecursion_iff.1 isRecursion_trefoilSeq n, mul_zero, mul_zero, sub_zero]
  have hc : c ≠ 0 := by
    intro h0
    refine hne (trefoil_first_order ?_ isRecursion_trefoilSeq)
    refine natDegree_map_le.trans ((natDegree_le_iff_coeff_eq_zero).2 fun N hN => ?_)
    rcases (show N = 2 ∨ 2 < N by omega) with rfl | hN'
    · exact h0
    · exact coeff_eq_zero_of_natDegree_lt (natDegree_trefoilOperator_le.trans_lt hN')
  have := uniqueFactorizationMonoid_laurent
  obtain ⟨r, hr, rfl⟩ := exists_unit_of_C_mul_eq isPrimitive_trefoilOperator hγ' hc
    (sub_eq_zero.1 hzero)
  refine ⟨LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1 r, hr.map _, ?_⟩
  rw [Polynomial.map_mul, map_C, map_one_trefoilOperator, coe_mapRingHom, map_C]

end Homfly.SymColour

end
