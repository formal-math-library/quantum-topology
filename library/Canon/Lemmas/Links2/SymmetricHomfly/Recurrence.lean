import Canon.Lemmas.Homfly.SymmetricColoured.RecursionAlgebra
import Canon.Published2.SymmetricHomfly.MinimalRecurrence
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Recurrences as polynomials in four variables

A polynomial `P(L, M, x, q)` with integer coefficients is an operator on the sequences in `ℚ(a, q)`.
The polynomials without the variable `L` are the coefficients of these operators.

## Main results

* `Published2.SymmetricHomfly.recurrenceOperator_injective`,
  `Published2.SymmetricHomfly.natDegree_recurrenceOperator`: the operator determines the polynomial,
  and its order is the degree in `L`.
* `Published2.SymmetricHomfly.exists_isRelPrime`: two recurrences of least order are multiples of
  one polynomial, by coefficients that are relatively prime.
-/

open Polynomial

namespace Published2.SymmetricHomfly

open Homfly Homfly.SymColour

section Operator

variable {R S : Type*} [CommRing R] [CommRing S] (a q : R)

/-- The operator under a ring homomorphism. -/
theorem map_recurrenceOperator (φ : R →+* S) (P : MvPolynomial (Fin 4) ℤ) :
    (recurrenceOperator a q P).map (mapRingHom φ) = recurrenceOperator (φ a) (φ q) P := by
  rw [recurrenceOperator, recurrenceOperator, ← coe_mapRingHom, MvPolynomial.eval₂_comp_left]
  congr 1
  · exact Subsingleton.elim _ _
  · funext i
    fin_cases i <;> simp

/-- The polynomials without the variable `L` are coefficients. -/
theorem recurrenceOperator_rename (r : MvPolynomial (Fin 3) ℤ) :
    recurrenceOperator a q (MvPolynomial.rename Fin.succ r) =
      C (MvPolynomial.eval₂ (Int.castRingHom _) ![X, C a, C q] r) := by
  rw [recurrenceOperator, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_comp_left]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The operator of a product, the coefficients being written on the left. -/
theorem recurrenceOperator_mul (P Q : MvPolynomial (Fin 4) ℤ) :
    recurrenceOperator a q (P * Q) = recurrenceOperator a q P * recurrenceOperator a q Q :=
  MvPolynomial.eval₂_mul _ _

/-- The operator of a difference. -/
theorem recurrenceOperator_sub (P Q : MvPolynomial (Fin 4) ℤ) :
    recurrenceOperator a q (P - Q) = recurrenceOperator a q P - recurrenceOperator a q Q :=
  MvPolynomial.eval₂_sub _ _ _

end Operator

/-- The polynomials without the first variable are coefficients. -/
theorem finSuccEquiv_rename_succ {n : ℕ} (r : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.finSuccEquiv ℤ n (MvPolynomial.rename Fin.succ r) = C r := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.rename_C, MvPolynomial.finSuccEquiv_apply, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_C, RingHom.comp_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_succ, map_mul]

/-- A polynomial without the variable `L` divides `P` when it divides the coefficients. -/
theorem rename_dvd_iff {n : ℕ} {r : MvPolynomial (Fin n) ℤ} {P : MvPolynomial (Fin (n + 1)) ℤ} :
    MvPolynomial.rename Fin.succ r ∣ P ↔ ∀ i, r ∣ (MvPolynomial.finSuccEquiv ℤ n P).coeff i := by
  rw [← C_dvd_iff_dvd_coeff, ← finSuccEquiv_rename_succ]
  exact (map_dvd_iff (MvPolynomial.finSuccEquiv ℤ n)).symm

/-- The variable of number `1` is a coefficient. -/
theorem finSuccEquiv_X_one (n : ℕ) :
    MvPolynomial.finSuccEquiv ℤ (n + 1) (MvPolynomial.X 1) = C (MvPolynomial.X 0) :=
  MvPolynomial.finSuccEquiv_X_succ (j := 0)

/-- The variable of number `2` is a coefficient. -/
theorem finSuccEquiv_X_two (n : ℕ) :
    MvPolynomial.finSuccEquiv ℤ (n + 2) (MvPolynomial.X 2) = C (MvPolynomial.X 1) :=
  MvPolynomial.finSuccEquiv_X_succ (j := 1)

/-- The variable of number `3` is a coefficient. -/
theorem finSuccEquiv_X_three (n : ℕ) :
    MvPolynomial.finSuccEquiv ℤ (n + 3) (MvPolynomial.X 3) = C (MvPolynomial.X 2) :=
  MvPolynomial.finSuccEquiv_X_succ (j := 2)

/-- The inclusion of `ℤ[a, q]` into `ℚ(a, q)`. -/
theorem eval₂Hom_eq : MvPolynomial.eval₂Hom (Int.castRingHom AQField)
    ![(AQField.a : AQField), (AQField.q : AQField)] =
      (algebraMap (MvPolynomial (Fin 2) ℚ) AQField).comp (MvPolynomial.map (Int.castRingHom ℚ)) :=
  MvPolynomial.ringHom_ext (fun r => by simp) fun i => by
    fin_cases i <;> simp [AQField.a, AQField.q, AQField.var]

/-- The variables of `ℚ(a, q)` are independent over the integers. -/
theorem eval₂_injective : Function.Injective (MvPolynomial.eval₂ (Int.castRingHom AQField)
    ![(AQField.a : AQField), (AQField.q : AQField)]) := by
  rw [← MvPolynomial.coe_eval₂Hom, eval₂Hom_eq, RingHom.coe_comp]
  exact (IsFractionRing.injective _ _).comp
    (MvPolynomial.map_injective _ (Int.cast_injective (α := ℚ)))

/-- The coefficients of the operators: `M` is the variable, `x` and `q` are `a` and `q`. -/
noncomputable def coeffHom : MvPolynomial (Fin 3) ℤ →+* AQField[X] :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) ![X, C (AQField.a : AQField), C (AQField.q : AQField)]

/-- A coefficient as a polynomial in `M`. -/
theorem coeffHom_eq_map (r : MvPolynomial (Fin 3) ℤ) :
    coeffHom r = (MvPolynomial.finSuccEquiv ℤ 2 r).map (MvPolynomial.eval₂Hom
      (Int.castRingHom AQField) ![(AQField.a : AQField), (AQField.q : AQField)]) := by
  have h : coeffHom = (mapRingHom (MvPolynomial.eval₂Hom (Int.castRingHom AQField)
      ![(AQField.a : AQField), (AQField.q : AQField)])).comp
        (MvPolynomial.finSuccEquiv ℤ 2).toRingEquiv.toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [coeffHom]) fun i => by
      fin_cases i <;> simp [coeffHom, MvPolynomial.finSuccEquiv_X_zero, finSuccEquiv_X_one,
        finSuccEquiv_X_two]
  rw [h]
  rfl

/-- Different coefficients are different polynomials in `M`. -/
theorem coeffHom_injective : Function.Injective coeffHom := fun r s h =>
  (MvPolynomial.finSuccEquiv ℤ 2).injective (map_injective _ eval₂_injective
    (by rw [← coeffHom_eq_map, ← coeffHom_eq_map, h]))

/-- The degree in the variable `M`. -/
theorem natDegree_coeffHom (r : MvPolynomial (Fin 3) ℤ) :
    (coeffHom r).natDegree = r.degreeOf 0 := by
  rw [coeffHom_eq_map, natDegree_map_eq_of_injective eval₂_injective,
    MvPolynomial.natDegree_finSuccEquiv]

/-- The operator in terms of the coefficients of the powers of `L`. -/
theorem recurrenceOperator_eq_map (P : MvPolynomial (Fin 4) ℤ) :
    recurrenceOperator (AQField.a : AQField) AQField.q P =
      (MvPolynomial.finSuccEquiv ℤ 3 P).map coeffHom := by
  have h : MvPolynomial.eval₂Hom (Int.castRingHom AQField[X][X])
      ![X, C X, C (C (AQField.a : AQField)), C (C (AQField.q : AQField))] =
        (mapRingHom coeffHom).comp (MvPolynomial.finSuccEquiv ℤ 3).toRingEquiv.toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp) fun i => by
      fin_cases i <;> simp [coeffHom, MvPolynomial.finSuccEquiv_X_zero, finSuccEquiv_X_one,
        finSuccEquiv_X_two, finSuccEquiv_X_three]
  rw [recurrenceOperator, ← MvPolynomial.coe_eval₂Hom, h]
  rfl

/-- The operators of different polynomials are different. -/
theorem recurrenceOperator_injective :
    Function.Injective (recurrenceOperator (AQField.a : AQField) AQField.q) := fun P Q h =>
  (MvPolynomial.finSuccEquiv ℤ 3).injective (map_injective _ coeffHom_injective
    (by rw [← recurrenceOperator_eq_map, ← recurrenceOperator_eq_map, h]))

/-- The order of the operator is the degree in the variable `L`. -/
theorem natDegree_recurrenceOperator (P : MvPolynomial (Fin 4) ℤ) :
    (recurrenceOperator (AQField.a : AQField) AQField.q P).natDegree = P.degreeOf 0 := by
  rw [recurrenceOperator_eq_map, natDegree_map_eq_of_injective coeffHom_injective,
    MvPolynomial.natDegree_finSuccEquiv]

/-- The operator of a polynomial that is not zero is not zero. -/
theorem recurrenceOperator_ne_zero {P : MvPolynomial (Fin 4) ℤ} (hP : P ≠ 0) :
    recurrenceOperator (AQField.a : AQField) AQField.q P ≠ 0 := fun h =>
  hP (recurrenceOperator_injective (h.trans (MvPolynomial.eval₂_zero _ _).symm))

variable {f : ℕ → AQField}

/-- A polynomial without the variable `L` on the left of a recurrence. -/
theorem opValue_rename_mul (r : MvPolynomial (Fin 3) ℤ) (P : MvPolynomial (Fin 4) ℤ) (n : ℕ) :
    opValue (AQField.q : AQField) f n (recurrenceOperator (AQField.a : AQField) AQField.q
      (MvPolynomial.rename Fin.succ r * P)) =
      MvPolynomial.eval₂ (Int.castRingHom AQField)
        ![(AQField.q : AQField) ^ n, (AQField.a : AQField), (AQField.q : AQField)] r *
        opValue (AQField.q : AQField) f n
          (recurrenceOperator (AQField.a : AQField) AQField.q P) := by
  rw [recurrenceOperator_mul, recurrenceOperator_rename, opValue_C_mul, ← coe_evalRingHom,
    MvPolynomial.eval₂_comp_left]
  congr 2
  · exact Subsingleton.elim _ _
  · funext i
    fin_cases i <;> simp

/-- Two recurrences of least order are multiples of one polynomial, by coefficients without common
factors. -/
theorem exists_isRelPrime {P P' : MvPolynomial (Fin 4) ℤ} (hP : P ≠ 0) (h : IsRecurrence f P)
    (h' : IsRecurrence f P')
    (hmin : ∀ Q, Q ≠ 0 → IsRecurrence f Q → P.degreeOf 0 ≤ Q.degreeOf 0)
    (hd : P'.degreeOf 0 = P.degreeOf 0) :
    ∃ (m m' : MvPolynomial (Fin 3) ℤ) (Q : MvPolynomial (Fin 4) ℤ), IsRelPrime m m' ∧
      MvPolynomial.rename Fin.succ m * Q = P ∧ MvPolynomial.rename Fin.succ m' * Q = P' := by
  set Φ := MvPolynomial.finSuccEquiv ℤ 3
  have hΦ (r : MvPolynomial (Fin 3) ℤ) : Φ (MvPolynomial.rename Fin.succ r) = C r :=
    finSuccEquiv_rename_succ r
  have hΦ' (Q : MvPolynomial (Fin 4) ℤ) : (Φ Q).natDegree = Q.degreeOf 0 :=
    MvPolynomial.natDegree_finSuccEquiv Q
  have hl : (Φ P).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ Φ.injective).2 hP)
  obtain ⟨m', m, g, hm, hg', hg⟩ := UniqueFactorizationMonoid.exists_reduced_factors'
    (Φ P').leadingCoeff (Φ P).leadingCoeff hl
  have hg0 : g ≠ 0 := left_ne_zero_of_mul (hg ▸ hl)
  -- the combination of smaller order
  have h0 : C (Φ P').leadingCoeff * Φ P = C (Φ P).leadingCoeff * Φ P' := by
    set Q := MvPolynomial.rename Fin.succ (Φ P').leadingCoeff * P -
      MvPolynomial.rename Fin.succ (Φ P).leadingCoeff * P' with hQ
    have e : Φ Q = C (Φ P').leadingCoeff * Φ P - C (Φ P).leadingCoeff * Φ P' := by
      rw [hQ, map_sub, map_mul, map_mul, hΦ, hΦ]
    by_contra hne
    have hQ0 : Q ≠ 0 := fun h => hne (sub_eq_zero.1 (by rw [← e, h, map_zero]))
    have h1 := hmin Q hQ0 (isRecursion_iff.2 fun n => by
      rw [hQ, recurrenceOperator_sub, opValue_sub, opValue_rename_mul, opValue_rename_mul,
        isRecursion_iff.1 h, isRecursion_iff.1 h', mul_zero, mul_zero, sub_zero])
    refine hQ0 ((map_eq_zero_iff _ Φ.injective).1 (leadingCoeff_eq_zero.1 ?_))
    have h2 : (Φ Q).natDegree = (Φ P).natDegree := by
      refine le_antisymm ?_ (by rwa [hΦ', hΦ'])
      rw [e]
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _)
        ((natDegree_C_mul_le _ _).trans ?_))
      rw [hΦ', hΦ', hd]
    have h3 : (Φ P').natDegree = (Φ P).natDegree := by rw [hΦ', hΦ', hd]
    rw [leadingCoeff, h2, e, coeff_sub, coeff_C_mul, coeff_C_mul, ← leadingCoeff, ← h3,
      ← leadingCoeff, mul_comm, sub_self]
  -- the common factor
  have h1 : C m' * Φ P = C m * Φ P' := by
    refine mul_left_cancel₀ (C_ne_zero.2 hg0) ?_
    rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, hg, hg', h0]
  have h2 : C m ∣ Φ P := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
    refine hm.symm.dvd_of_dvd_mul_left ⟨(Φ P').coeff i, ?_⟩
    rw [← coeff_C_mul, h1, coeff_C_mul]
  obtain ⟨γ, hγ⟩ := h2
  refine ⟨m, m', Φ.symm γ, hm.symm, Φ.injective ?_, Φ.injective ?_⟩
  · rw [map_mul, hΦ, hγ, AlgEquiv.apply_symm_apply]
  · rw [map_mul, hΦ, AlgEquiv.apply_symm_apply]
    have hm0 : m ≠ 0 := fun h => hl (by rw [← hg, h, mul_zero])
    refine mul_left_cancel₀ (C_ne_zero.2 hm0) ?_
    rw [← h1, hγ]
    ring

/-- The multiplication by a polynomial without the variable `L` does not change the order. -/
theorem degreeOf_rename_mul {m : MvPolynomial (Fin 3) ℤ} {Q : MvPolynomial (Fin 4) ℤ}
    (h : MvPolynomial.rename Fin.succ m * Q ≠ 0) :
    (MvPolynomial.rename Fin.succ m * Q).degreeOf 0 = Q.degreeOf 0 := by
  rw [MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),
    ← MvPolynomial.natDegree_finSuccEquiv, finSuccEquiv_rename_succ, natDegree_C, zero_add]

/-- A polynomial that vanishes for `M = q ^ n` is divisible by `M - q ^ n`. -/
theorem dvd_of_eval₂_eq_zero {n : ℕ} {m : MvPolynomial (Fin 3) ℤ}
    (hm : MvPolynomial.eval₂ (Int.castRingHom AQField)
      ![(AQField.q : AQField) ^ n, (AQField.a : AQField), (AQField.q : AQField)] m = 0) :
    MvPolynomial.X 0 - MvPolynomial.X 2 ^ n ∣ m := by
  let σ : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.aeval ![MvPolynomial.X 1 ^ n, MvPolynomial.X 0, MvPolynomial.X 1]
  have h0 : σ m = 0 := eval₂_injective (by
    rw [MvPolynomial.eval₂_zero, ← hm, ← MvPolynomial.coe_eval₂Hom, ← RingHom.coe_coe σ,
      ← RingHom.comp_apply, ← MvPolynomial.coe_eval₂Hom]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => by simp [σ]) fun i => ?_
    fin_cases i <;> simp [σ])
  have key (p : MvPolynomial (Fin 3) ℤ) : MvPolynomial.X 0 - MvPolynomial.X 2 ^ n ∣
      p - MvPolynomial.rename Fin.succ (σ p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [σ]
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul, show ∀ a b x y : MvPolynomial (Fin 3) ℤ,
        a * x - b * y = (a - b) * x + b * (x - y) from fun a b x y => by ring]
      refine dvd_add (hp.mul_right _) (Dvd.dvd.mul_left ?_ _)
      fin_cases i <;> simp [σ]
  simpa [h0] using key m

end Published2.SymmetricHomfly
