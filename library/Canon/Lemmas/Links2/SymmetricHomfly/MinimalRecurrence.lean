import Canon.Lemmas.Links2.SymmetricHomfly.Recurrence
import Canon.Lemmas.Links2.SymmetricHomfly.SquareVariable
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# The minimal recurrence of a sequence

A sequence in `ℚ(a, q)` that has a recurrence has a minimal one, which is unique up to its sign. A
recurrence of least order is minimal when no polynomial without the variable `L` divides it, apart
from `1` and `-1`.

## Main results

* `Published2.SymmetricHomfly.exists_isMinimalRecurrence`,
  `Published2.SymmetricHomfly.IsMinimalRecurrence.eq_or_eq_neg`: existence and uniqueness.
* `Published2.SymmetricHomfly.exists_isRecurrence`: every recursion with coefficients in `ℚ(a, q)`
  has a multiple with integer coefficients.
* `Published2.SymmetricHomfly.isMinimalRecurrence_of_isUnit`,
  `Published2.SymmetricHomfly.isMinimalRecurrence_of_isPrimitive`: criteria.
-/

open Polynomial QHolonomic
open scoped LaurentPolynomial

-- the iterated Laurent and polynomial rings need one more step of pending instance search
set_option maxSynthPendingDepth 4

namespace Published2.SymmetricHomfly

open Homfly Homfly.SymColour

variable {f : ℕ → AQField} {P P' : MvPolynomial (Fin 4) ℤ}

/-- A minimal recurrence is not zero. -/
theorem IsMinimalRecurrence.ne_zero (h : IsMinimalRecurrence f P) : P ≠ 0 := by
  rintro rfl
  exact not_isUnit_zero (h.isUnit_of_dvd 0 (dvd_zero _))

/-! ### Uniqueness -/

/-- The minimal recurrence is determined up to its sign. -/
theorem IsMinimalRecurrence.eq_or_eq_neg (h : IsMinimalRecurrence f P)
    (h' : IsMinimalRecurrence f P') : P' = P ∨ P' = -P := by
  have hd : P'.degreeOf 0 = P.degreeOf 0 :=
    le_antisymm (h'.degreeOf_le _ h.ne_zero h.isRecurrence)
      (h.degreeOf_le _ h'.ne_zero h'.isRecurrence)
  obtain ⟨m, m', Q, hm, rfl, rfl⟩ :=
    exists_isRelPrime h.ne_zero h.isRecurrence h'.isRecurrence h.degreeOf_le hd
  have hQ : Q ≠ 0 := right_ne_zero_of_mul h.ne_zero
  have hrec : IsRecurrence f Q := by
    refine isRecursion_iff.2 fun n => ?_
    by_contra hn
    have key {r : MvPolynomial (Fin 3) ℤ}
        (hr : IsRecurrence f (MvPolynomial.rename Fin.succ r * Q)) :
        MvPolynomial.X 0 - MvPolynomial.X 2 ^ n ∣ r := by
      refine dvd_of_eval₂_eq_zero ?_
      have h1 := isRecursion_iff.1 hr n
      rw [opValue_rename_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_right hn
    have h1 := (hm (key h.isRecurrence) (key h'.isRecurrence)).map
      (MvPolynomial.eval fun _ => (1 : ℤ))
    simp at h1
  have key {r : MvPolynomial (Fin 3) ℤ}
      (hr : IsMinimalRecurrence f (MvPolynomial.rename Fin.succ r * Q)) :
      MvPolynomial.rename Fin.succ r = 1 ∨ MvPolynomial.rename (R := ℤ) Fin.succ r = -1 := by
    have h1 := hr.totalDegree_le Q hQ hrec (degreeOf_rename_mul hr.ne_zero).symm
    rw [MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul hr.ne_zero) hQ] at h1
    obtain ⟨d, hd⟩ : ∃ d : ℤ, MvPolynomial.rename Fin.succ r = MvPolynomial.C d :=
      ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (by omega)⟩
    rcases Int.isUnit_iff.1 (hr.isUnit_of_dvd d ⟨Q, by rw [hd]⟩) with rfl | rfl
    · left; rw [hd, map_one]
    · right; rw [hd, map_neg, map_one]
  rcases key h with h1 | h1 <;> rcases key h' with h2 | h2 <;> rw [h1, h2] <;> simp

/-- The polynomial with the other sign is minimal too. -/
theorem IsMinimalRecurrence.neg (h : IsMinimalRecurrence f P) : IsMinimalRecurrence f (-P) where
  isRecurrence := isRecursion_iff.2 fun n => by
    have h1 := opValue_rename_mul (f := f) (-1) P n
    rwa [isRecursion_iff.1 h.isRecurrence, mul_zero, map_neg, map_one, neg_one_mul] at h1
  degreeOf_le := by
    simpa [MvPolynomial.degreeOf_neg] using h.degreeOf_le
  totalDegree_le := by
    simpa [MvPolynomial.degreeOf_neg] using h.totalDegree_le
  isUnit_of_dvd d hd := h.isUnit_of_dvd d (by simpa using hd)

/-! ### Existence -/

/-- A sequence with a recurrence has a minimal one. -/
theorem exists_isMinimalRecurrence (h0 : P ≠ 0) (hrec : IsRecurrence f P) :
    ∃ Q, IsMinimalRecurrence f Q := by
  let T : Set (MvPolynomial (Fin 4) ℤ) := {Q | Q ≠ 0 ∧ IsRecurrence f Q}
  let F (Q : MvPolynomial (Fin 4) ℤ) : ℕ ×ₗ ℕ ×ₗ ℕ :=
    toLex (Q.degreeOf 0, toLex (Q.totalDegree, ∑ m ∈ Q.support, (Q.coeff m).natAbs))
  have hT : T.Nonempty := ⟨P, h0, hrec⟩
  have hQ := Function.argminOn_mem F T hT
  have hle := fun {Q'} (h : Q' ∈ T) => Function.argminOn_le F T h
  set Q := Function.argminOn F T hT
  have key {Q'} (h : Q' ∈ T) := Prod.Lex.toLex_le_toLex'.1 (hle h)
  refine ⟨Q, hQ.2, fun Q' h h' => (key ⟨h, h'⟩).1, fun Q' h h' hd =>
    (Prod.Lex.toLex_le_toLex'.1 ((key ⟨h, h'⟩).2 hd.symm)).1, fun d ⟨R, hR⟩ => ?_⟩
  have hd0 : (MvPolynomial.C d : MvPolynomial (Fin 4) ℤ) ≠ 0 := left_ne_zero_of_mul (hR ▸ hQ.1)
  have hR0 : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hQ.1)
  have hd : d ≠ 0 := MvPolynomial.C_ne_zero.1 hd0
  have hRT : R ∈ T := by
    refine ⟨hR0, isRecursion_iff.2 fun n => ?_⟩
    have h1 := isRecursion_iff.1 hQ.2 n
    rw [hR, ← MvPolynomial.rename_C Fin.succ, opValue_rename_mul, MvPolynomial.eval₂_C] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by simpa using hd)
  have h1 := (Prod.Lex.toLex_le_toLex'.1 ((key hRT).2 (by
    change Q.degreeOf 0 = R.degreeOf 0
    rw [hR, MvPolynomial.degreeOf_mul_eq hd0 hR0, MvPolynomial.degreeOf_C, zero_add]))).2 (by
      change Q.totalDegree = R.totalDegree
      rw [hR, MvPolynomial.totalDegree_mul_of_isDomain hd0 hR0, MvPolynomial.totalDegree_C,
        zero_add])
  change ∑ m ∈ Q.support, (Q.coeff m).natAbs ≤ ∑ m ∈ R.support, (R.coeff m).natAbs at h1
  have h2 : 0 < ∑ m ∈ R.support, (R.coeff m).natAbs := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 hR0
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨m, hm, Int.natAbs_pos.2 (MvPolynomial.mem_support_iff.1 hm)⟩
  have h3 : ∑ m ∈ Q.support, (Q.coeff m).natAbs =
      d.natAbs * ∑ m ∈ R.support, (R.coeff m).natAbs := by
    rw [hR, MvPolynomial.C_mul', MvPolynomial.support_smul_eq hd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by
      rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
  rw [h3] at h1
  have h4 : d.natAbs ≤ 1 := Nat.le_of_mul_le_mul_right (by rwa [one_mul]) h2
  have h5 := Int.natAbs_pos.2 hd
  exact Int.isUnit_iff_natAbs_eq.2 (by omega)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- A polynomial with rational coefficients has a multiple with integer coefficients. -/
theorem exists_mul_eq_map (p : MvPolynomial (Fin 2) ℚ) :
    ∃ s x : MvPolynomial (Fin 2) ℤ, s ≠ 0 ∧
      p * MvPolynomial.map (Int.castRingHom ℚ) s = MvPolynomial.map (Int.castRingHom ℚ) x := by
  obtain ⟨⟨x, s⟩, h⟩ :=
    IsLocalization.surj ((nonZeroDivisors ℤ).map (MvPolynomial.C (σ := Fin 2))) p
  refine ⟨s, x, ?_, h⟩
  obtain ⟨d, hd, e⟩ := s.2
  rw [← e]
  exact MvPolynomial.C_ne_zero.2 (nonZeroDivisors.ne_zero hd)

/-- The field `ℚ(a, q)` consists of the fractions of `ℤ[a, q]`. -/
theorem isFractionRing_int :
    @IsFractionRing (MvPolynomial (Fin 2) ℤ) _ AQField _ (MvPolynomial.eval₂Hom
      (Int.castRingHom AQField) ![(AQField.a : AQField), (AQField.q : AQField)]).toAlgebra := by
  let := (MvPolynomial.eval₂Hom
      (Int.castRingHom AQField) ![(AQField.a : AQField), (AQField.q : AQField)]).toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin 2) ℤ) AQField :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 eval₂_injective
  have h (x : MvPolynomial (Fin 2) ℤ) : algebraMap (MvPolynomial (Fin 2) ℤ) AQField x =
      algebraMap (MvPolynomial (Fin 2) ℚ) AQField (MvPolynomial.map (Int.castRingHom ℚ) x) :=
    RingHom.congr_fun eval₂Hom_eq x
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨p, d, hd, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) ℚ) z
  obtain ⟨s, x, hs, hx⟩ := exists_mul_eq_map p
  obtain ⟨t, y, ht, hy⟩ := exists_mul_eq_map d
  refine ⟨x * t, y * s, ?_⟩
  have key {u : MvPolynomial (Fin 2) ℤ} (hu : u ≠ 0) :
      algebraMap (MvPolynomial (Fin 2) ℚ) AQField (MvPolynomial.map (Int.castRingHom ℚ) u) ≠ 0 := by
    rw [← h]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ AQField)).2 hu
  have hs0 := key hs
  have ht0 := key ht
  have hd0 := (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField)).2
    (nonZeroDivisors.ne_zero hd)
  rw [h, h, map_mul (MvPolynomial.map _), map_mul (MvPolynomial.map _), map_mul (algebraMap _ _),
    map_mul (algebraMap _ _), ← hx, ← hy, map_mul (algebraMap _ _), map_mul (algebraMap _ _)]
  field_simp

/-- A recursion of order at least zero in `ℚ(a, q)` has a multiple that is a recurrence with integer
coefficients. -/
theorem exists_isRecurrence {f : ℕ → AQField} {β : AQField[X][X]} (hβ : β ≠ 0)
    (h : IsRecursion (AQField.q : AQField) f β) : ∃ P, P ≠ 0 ∧ IsRecurrence f P := by
  let := (MvPolynomial.eval₂Hom
      (Int.castRingHom AQField) ![(AQField.a : AQField), (AQField.q : AQField)]).toAlgebra
  have := isFractionRing_int
  obtain ⟨d, γ, hd, hγ⟩ := exists_opMap_eq_C_mul (R := MvPolynomial (Fin 2) ℤ) β
  have hd0 : algebraMap (MvPolynomial (Fin 2) ℤ) AQField d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ AQField)).2 hd
  set P := (MvPolynomial.finSuccEquiv ℤ 3).symm
    (γ.map (MvPolynomial.finSuccEquiv ℤ 2).symm.toRingEquiv.toRingHom)
  have e : recurrenceOperator (AQField.a : AQField) AQField.q P =
      C (C (algebraMap (MvPolynomial (Fin 2) ℤ) AQField d)) * β := by
    rw [recurrenceOperator_eq_map, AlgEquiv.apply_symm_apply, Polynomial.map_map, ← hγ]
    refine congrArg (fun φ => γ.map φ) (RingHom.ext fun p => ?_)
    exact (coeffHom_eq_map _).trans (by
      rw [show (MvPolynomial.finSuccEquiv ℤ 2).symm.toRingEquiv.toRingHom p =
        (MvPolynomial.finSuccEquiv ℤ 2).symm p from rfl, AlgEquiv.apply_symm_apply]; rfl)
  refine ⟨P, fun hP => mul_ne_zero (C_ne_zero.2 (C_ne_zero.2 hd0)) hβ ?_,
    isRecursion_iff.2 fun n => by rw [e, opValue_C_mul, isRecursion_iff.1 h, mul_zero]⟩
  rw [← e, hP]
  exact MvPolynomial.eval₂_zero _ _

/-! ### Criteria -/

/-- A recurrence of least order is minimal when no polynomial without the variable `L` divides it,
apart from `1` and `-1`. -/
theorem isMinimalRecurrence_of_isUnit (h0 : P ≠ 0) (hrec : IsRecurrence f P)
    (hmin : ∀ Q, Q ≠ 0 → IsRecurrence f Q → P.degreeOf 0 ≤ Q.degreeOf 0)
    (hP : ∀ r : MvPolynomial (Fin 3) ℤ, MvPolynomial.rename Fin.succ r ∣ P → IsUnit r) :
    IsMinimalRecurrence f P where
  isRecurrence := hrec
  degreeOf_le := hmin
  totalDegree_le Q hQ hQ' hd := by
    obtain ⟨m, m', R, -, rfl, rfl⟩ := exists_isRelPrime h0 hrec hQ' hmin hd
    have hR := right_ne_zero_of_mul h0
    have hm := (hP m (dvd_mul_right _ _)).map (MvPolynomial.rename Fin.succ)
    rw [MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul h0) hR,
      MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul hQ) hR,
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.1 hm).2]
    omega
  isUnit_of_dvd d hd := by
    have h1 := hP (MvPolynomial.C d) (by rwa [MvPolynomial.rename_C])
    simpa using h1.map (MvPolynomial.constantCoeff (R := ℤ))

/-- A recurrence of a sequence with infinitely many terms that are not zero has positive order. -/
theorem IsRecurrence.one_le_degreeOf (hf : {n | f n ≠ 0}.Infinite) (hP : P ≠ 0)
    (h : IsRecurrence f P) : 1 ≤ P.degreeOf 0 := by
  by_contra h0
  rw [← natDegree_recurrenceOperator] at h0
  have e := eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.1 (not_le.1 h0))
  refine recurrenceOperator_ne_zero hP (e.trans (C_eq_zero.2 ?_))
  refine Polynomial.eq_zero_of_infinite_isRoot _ ((hf.image pow_q_injective.injOn).mono ?_)
  rintro _ ⟨n, hn, rfl⟩
  have h1 := isRecursion_iff.1 h n
  rw [e, opValue, sum_C_index (by simp), add_zero, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_right hn

/-- A recurrence of order one is minimal when its two coefficients have no common factor. -/
theorem isMinimalRecurrence_of_linear (hf : {n | f n ≠ 0}.Infinite)
    {c₀ c₁ : MvPolynomial (Fin 3) ℤ} (hP : MvPolynomial.finSuccEquiv ℤ 3 P = C c₀ + C c₁ * X)
    (hrec : ∀ n, (coeffHom c₀).eval ((AQField.q : AQField) ^ n) * f n +
      (coeffHom c₁).eval ((AQField.q : AQField) ^ n) * f (n + 1) = 0)
    (hu : IsRelPrime c₀ c₁) : IsMinimalRecurrence f P := by
  have h0 : (C c₀ + C c₁ * X : (MvPolynomial (Fin 3) ℤ)[X]).coeff 0 = c₀ := by simp
  have h1 : (C c₀ + C c₁ * X : (MvPolynomial (Fin 3) ℤ)[X]).coeff 1 = c₁ := by simp
  refine isMinimalRecurrence_of_isUnit (fun h => ?_) (isRecursion_iff.2 fun n => ?_)
    (fun Q hQ hQ' => le_trans ?_ (hQ'.one_le_degreeOf hf hQ)) fun r hr => ?_
  · rw [h, map_zero] at hP
    refine not_isUnit_zero (hu (d := 0) ?_ ?_)
    · rw [← h0, ← hP, coeff_zero]
    · rw [← h1, ← hP, coeff_zero]
  · rw [recurrenceOperator_eq_map, hP]
    simpa [opValue_linear] using hrec n
  · rw [← MvPolynomial.natDegree_finSuccEquiv, hP]
    compute_degree
  · rw [rename_dvd_iff, hP] at hr
    exact hu (h0 ▸ hr 0) (h1 ▸ hr 1)

/-- A polynomial that divides two different variables is a unit. -/
theorem isUnit_of_dvd_X {s : MvPolynomial (Fin 2) ℤ} (h0 : s ∣ MvPolynomial.X 0)
    (h1 : s ∣ MvPolynomial.X 1) : IsUnit s := by
  obtain ⟨t, ht⟩ := h0
  refine (MvPolynomial.X_prime.irreducible.isUnit_or_isUnit ht).resolve_right fun hu => ?_
  have h2 : MvPolynomial.X 0 ∣ s := by
    rw [ht]
    exact (IsUnit.mul_right_dvd hu).2 dvd_rfl
  simpa using MvPolynomial.X_dvd_X.1 (h2.trans h1)

/-- The value of a polynomial in `L`, `M`, `x`, `q` at `M = 0`. -/
noncomputable def atZero : MvPolynomial (Fin 4) ℤ →+* (MvPolynomial (Fin 2) ℤ)[X] :=
  MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial (Fin 2) ℤ)[X])
    ![X, 0, C (MvPolynomial.X 0), C (MvPolynomial.X 1)]

/-- A polynomial in `x` and `q` that divides `P` is a unit if for `M = 0` two coefficients of `P`
divide `x` and `q`. -/
theorem isUnit_of_rename_dvd {i j : ℕ} (hi : (atZero P).coeff i ∣ MvPolynomial.X 0)
    (hj : (atZero P).coeff j ∣ MvPolynomial.X 1) {r : MvPolynomial (Fin 3) ℤ}
    (hdeg : r.degreeOf 0 = 0) (hr : MvPolynomial.rename Fin.succ r ∣ P) : IsUnit r := by
  set ρ := MvPolynomial.finSuccEquiv ℤ 2 r with hρ
  have h1 : atZero (MvPolynomial.rename Fin.succ r) = C (ρ.coeff 0) := by
    rw [coeff_zero_eq_eval_zero, hρ]
    exact RingHom.congr_fun (f := atZero.comp (MvPolynomial.rename Fin.succ).toRingHom)
      (g := (C.comp (evalRingHom 0)).comp (MvPolynomial.finSuccEquiv ℤ 2).toRingEquiv.toRingHom)
      (MvPolynomial.ringHom_ext (fun r => by simp [atZero]) fun i => by
        fin_cases i <;> simp [atZero, MvPolynomial.finSuccEquiv_X_zero, finSuccEquiv_X_one,
          finSuccEquiv_X_two]) r
  have h2 (l : ℕ) : ρ.coeff 0 ∣ (atZero P).coeff l :=
    (C_dvd_iff_dvd_coeff _ _).1 (h1 ▸ map_dvd atZero hr) l
  have h3 : ρ.natDegree = 0 := by rw [hρ, MvPolynomial.natDegree_finSuccEquiv, hdeg]
  rw [← MulEquiv.isUnit_map (MvPolynomial.finSuccEquiv ℤ 2), ← hρ, eq_C_of_natDegree_eq_zero h3]
  exact isUnit_C.2 (isUnit_of_dvd_X ((h2 i).trans hi) ((h2 j).trans hj))

/-- A polynomial without the variable `L` that divides `P` does not contain `M` if the operator of
`P` is primitive over the Laurent polynomials. -/
theorem degreeOf_eq_zero_of_isPrimitive
    (hP : (recurrenceOperator (LaurentPolynomial.C (LaurentPolynomial.T 1) : ℤ[T;T⁻¹][T;T⁻¹])
      (LaurentPolynomial.T 1) P).IsPrimitive)
    {r : MvPolynomial (Fin 3) ℤ} (hr : MvPolynomial.rename Fin.succ r ∣ P) : r.degreeOf 0 = 0 := by
  have h1 : IsUnit (MvPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹][T;T⁻¹][X])
      ![X, C (LaurentPolynomial.C (LaurentPolynomial.T 1)), C (LaurentPolynomial.T 1)] r) := by
    refine hP _ ?_
    obtain ⟨Q, rfl⟩ := hr
    rw [recurrenceOperator_mul, recurrenceOperator_rename]
    exact dvd_mul_right _ _
  have h2 : coeffHom r = (MvPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹][T;T⁻¹][X])
      ![X, C (LaurentPolynomial.C (LaurentPolynomial.T 1)), C (LaurentPolynomial.T 1)] r).map
        laurentToAQField := by
    rw [← coe_mapRingHom, MvPolynomial.eval₂_comp_left]
    refine congrArg₂ (fun φ v => MvPolynomial.eval₂ φ v r) (Subsingleton.elim _ _) ?_
    funext i
    fin_cases i <;> simp [laurentToAQField_a, laurentToAQField_q]
  rw [← natDegree_coeffHom, h2]
  exact natDegree_eq_zero_of_isUnit (h1.map (mapRingHom laurentToAQField))

/-- A recurrence in `q ^ (2 n)` of a sequence with infinitely many terms that are not zero is
minimal when its value at `q = 1` is a coefficient times a primitive polynomial of the same order
with an irreducible specialisation. -/
theorem isMinimalRecurrence_of_isPrimitive (hf : {n | f n ≠ 0}.Infinite)
    {α : ℤ[T;T⁻¹][T;T⁻¹][X][X]} (hα : α.IsPrimitive)
    (hP : recurrenceOperator (LaurentPolynomial.C (LaurentPolynomial.T 1) : ℤ[T;T⁻¹][T;T⁻¹])
      (LaurentPolynomial.T 1) P = α.map (expand ℤ[T;T⁻¹][T;T⁻¹] 2 : _ →+* ℤ[T;T⁻¹][T;T⁻¹][X]))
    (hrec : IsRecursion ((AQField.q : AQField) ^ 2) f (α.map (mapRingHom laurentToAQField)))
    {k : ℤ[T;T⁻¹][X]} {g : ℤ[T;T⁻¹][X][X]} (hk : k ≠ 0) (hg : g.IsPrimitive)
    (hdeg : g.natDegree = α.natDegree)
    (hat : α.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1)) = C k * g)
    {F : Type*} [Field F] (φ : ℤ[T;T⁻¹] →+* F) (m : F)
    (hd : (g.map (eval₂RingHom φ (m ^ 2))).natDegree = g.natDegree)
    (hirr : Irreducible (g.map (eval₂RingHom φ (m ^ 2)))) {i j : ℕ}
    (hi : (atZero P).coeff i ∣ MvPolynomial.X 0) (hj : (atZero P).coeff j ∣ MvPolynomial.X 1) :
    IsMinimalRecurrence f P := by
  have := uniqueFactorizationMonoid_laurent
  have e : recurrenceOperator (AQField.a : AQField) AQField.q P =
      (α.map (mapRingHom laurentToAQField)).map (expand AQField 2 : AQField[X] →+* AQField[X]) := by
    rw [← laurentToAQField_a, ← laurentToAQField_q, ← map_recurrenceOperator, hP, map_map_expand]
  have hd' : P.degreeOf 0 = α.natDegree := by
    rw [← natDegree_recurrenceOperator, e, natDegree_map_expand,
      natDegree_map_eq_of_injective (map_injective _ laurentToAQField_injective)]
  have h0 : P ≠ 0 := by
    rintro rfl
    exact (isPrimitive_map_expand hα).ne_zero (hP.symm.trans (MvPolynomial.eval₂_zero _ _))
  refine isMinimalRecurrence_of_isUnit h0 (isRecursion_iff.2 fun n => ?_) (fun Q hQ hQ' => ?_)
    fun r hr => ?_
  · rw [e, opValue_map_expand]
    exact isRecursion_iff.1 hrec n
  · rw [hd', ← natDegree_recurrenceOperator]
    exact natDegree_le_of_isRecursion hf hrec hk hg hdeg hat φ m hd hirr
      (recurrenceOperator_ne_zero hQ) hQ'
  · exact isUnit_of_rename_dvd hi hj
      (degreeOf_eq_zero_of_isPrimitive (hP ▸ isPrimitive_map_expand hα) hr) hr

end Published2.SymmetricHomfly
