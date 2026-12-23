import Canon.Homfly.QDeformedAPolynomial
import Canon.Homfly.SymmetricColoured
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilAPolynomial
import Canon.Lemmas.Homfly.SymmetricColoured.Unknot

/-!
# The Q-deformed A-polynomial of the unknot

The invariant of the unknot has the recursion `(q x - q⁻¹) y - (a x - a⁻¹)`; it has the least
order, and every primitive recursion of that order over `ℤ[a^±1, q^±1]` is a unit times it. So the
Q-deformed A-polynomials of the unknot are the units times `(x - 1) y - (a x - a⁻¹)`.
-/

noncomputable section

-- the iterated Laurent and polynomial rings need one more step of pending instance search
set_option maxSynthPendingDepth 4

open scoped LaurentPolynomial

namespace Homfly.SymColour

open Polynomial QHolonomic

/-- `q x - q⁻¹` over `ℤ[a^±1, q^±1]`. -/
def unknotLeadInt : ℤ[T;T⁻¹][T;T⁻¹][X] :=
  C (LaurentPolynomial.T 1) * X - C (LaurentPolynomial.T (-1))

/-- `a x - a⁻¹` over `ℤ[a^±1, q^±1]`. -/
def unknotConstInt : ℤ[T;T⁻¹][T;T⁻¹][X] :=
  C (LaurentPolynomial.C (LaurentPolynomial.T 1)) * X -
    C (LaurentPolynomial.C (LaurentPolynomial.T (-1)))

/-- The combination of the two coefficients that is a constant does not vanish. -/
theorem cross_ne_zero :
    (LaurentPolynomial.T 1 * LaurentPolynomial.C (LaurentPolynomial.T (-1)) -
      LaurentPolynomial.C (LaurentPolynomial.T 1) * LaurentPolynomial.T (-1) : ℤ[T;T⁻¹][T;T⁻¹]) ≠
        0 := by
  intro h
  have e := congrArg laurentToAQField h
  simp [laurentToAQField, sub_eq_zero] at e
  refine independent_AQField (-2) 2 (Or.inl (by norm_num)) (Units.ext ?_)
  push_cast
  field_simp at e ⊢
  simp [← e, sq] at *

/-- The recursion of the unknot over `ℤ[a^±1, q^±1]`. -/
def unknotRecursion : ℤ[T;T⁻¹][T;T⁻¹][X][X] := C unknotLeadInt * X - C unknotConstInt

/-- The Q-deformed A-polynomial of the unknot. -/
def unknotAPoly : ℤ[T;T⁻¹][X][X] :=
  C (X - 1) * X - C (C (LaurentPolynomial.T 1) * X - C (LaurentPolynomial.T (-1)))

/-- The recursion of the unknot at `q = 1`. -/
theorem map_unknotRecursion :
    unknotRecursion.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1)) =
      unknotAPoly := by
  simp [unknotRecursion, unknotAPoly, unknotLeadInt, unknotConstInt]

/-- The value of the unknot is the product of its recurrence. -/
theorem symmetricUnknotValue_eq (n : ℕ) :
    symmetricUnknotValue n = unknotValue AQField.a AQField.q n := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [brc, zpow_neg, ← Nat.cast_succ, zpow_natCast, shiftBrc_eq]
  simp [mul_comm]

/-- Applying an operator of order at most one. -/
theorem sum_smul_linear {K : Type*} [Field K] (c₀ c₁ : K[X]) (x : K) (f : ℕ → K) (n : ℕ) :
    ((C c₁ * X + C c₀).sum fun i c => c.eval x • f (n + i)) =
      c₀.eval x * f n + c₁.eval x * f (n + 1) := by
  rw [sum_add_index _ _ _ (by simp) (by simp [add_mul])]
  rw [C_mul_X_eq_monomial, sum_monomial_index _ _ (by simp), sum_C_index (by simp)]
  simp [add_comm]

/-- An operator of order at most one kills the value of the unknot exactly when its two
coefficients do. -/
theorem isRecursion_unknot_iff {c₀ c₁ : AQField[X]} :
    QHolonomic.IsRecursion ((AQField.q : AQField) ^ 2) symmetricUnknotValue (C c₁ * X + C c₀) ↔
      ∀ n : ℕ, c₀.eval ((AQField.q : AQField) ^ (2 * n)) * unknotValue AQField.a AQField.q n +
        c₁.eval ((AQField.q : AQField) ^ (2 * n)) * unknotValue AQField.a AQField.q (n + 1) = 0 := by
  simp only [QHolonomic.IsRecursion, sum_smul_linear, symmetricUnknotValue_eq, ← pow_mul]

/-- The image of the recursion in `ℚ(a, q)`. -/
theorem map_unknotRecursion_laurentToAQField :
    unknotRecursion.map (mapRingHom laurentToAQField) =
      C (unknotLead AQField.q) * X + C (-unknotConst AQField.a) := by
  simp [unknotRecursion, unknotLead, unknotConst, unknotLeadInt, unknotConstInt, laurentToAQField,
    sub_eq_add_neg]

/-- The recursion of the unknot kills its value. -/
theorem isRecursion_unknotRecursion :
    QHolonomic.IsRecursion ((AQField.q : AQField) ^ 2) symmetricUnknotValue
      (unknotRecursion.map (mapRingHom laurentToAQField)) := by
  rw [map_unknotRecursion_laurentToAQField, isRecursion_unknot_iff]
  intro n
  rw [eval_neg]
  linear_combination unknotValue_recurrence independent_AQField n

/-- The degree of the recursion of the unknot. -/
theorem natDegree_unknotRecursion : unknotRecursion.natDegree = 1 := by
  have h : unknotLeadInt ≠ 0 := by
    intro h
    have := congrArg (fun p => coeff p 1) h
    simp [unknotLeadInt] at this
    exact (LaurentPolynomial.isUnit_T 1).ne_zero this
  rw [unknotRecursion, natDegree_sub_C, natDegree_C_mul_X _ h]

/-- A constant that divides `(q x - q⁻¹) s` divides `s`. -/
theorem C_dvd_of_dvd_lead_mul {e : ℤ[T;T⁻¹][T;T⁻¹]} {s t : ℤ[T;T⁻¹][T;T⁻¹][X]}
    (h : C e * t = unknotLeadInt * s) : C e ∣ s := by
  rw [C_dvd_iff_dvd_coeff]
  have hu : IsUnit (LaurentPolynomial.T (1 : ℤ) : ℤ[T;T⁻¹][T;T⁻¹]) := LaurentPolynomial.isUnit_T 1
  have hz : ∀ k, e * t.coeff (k + 1) =
      LaurentPolynomial.T 1 * s.coeff k - LaurentPolynomial.T (-1) * s.coeff (k + 1) := by
    intro k
    have := congrArg (fun p => coeff p (k + 1)) h
    simpa [unknotLeadInt, sub_mul, coeff_C_mul, mul_assoc, coeff_X_mul] using this
  have key : ∀ d k, s.natDegree < k + d → e ∣ s.coeff k := by
    intro d
    induction d with
    | zero => intro k hk; rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact dvd_zero e
    | succ d ih =>
      intro k hk
      refine hu.dvd_mul_left.1 ?_
      rw [show LaurentPolynomial.T 1 * s.coeff k = e * t.coeff (k + 1) +
        LaurentPolynomial.T (-1) * s.coeff (k + 1) by rw [hz k]; ring]
      exact dvd_add (dvd_mul_right e _) ((ih (k + 1) (by omega)).mul_left _)
  exact fun k => key (s.natDegree + 1) k (by omega)

/-- The unknot has a Q-deformed A-polynomial. -/
theorem isQDeformedAPolynomial_unknot :
    IsQDeformedAPolynomial symmetricUnknotValue unknotAPoly := by
  refine ⟨unknotRecursion, ?_, isRecursion_unknotRecursion, fun β hβ hrec => ?_,
    map_unknotRecursion.symm⟩
  · intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h1 : r ∣ unknotLeadInt := by simpa [unknotRecursion] using hr 1
    have h0 : r ∣ unknotConstInt := by simpa [unknotRecursion] using hr 0
    have he : r ∣ C (LaurentPolynomial.T 1 * LaurentPolynomial.C (LaurentPolynomial.T (-1)) -
        LaurentPolynomial.C (LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) := by
      rw [show C (LaurentPolynomial.T 1 * LaurentPolynomial.C (LaurentPolynomial.T (-1)) -
          LaurentPolynomial.C (LaurentPolynomial.T 1) * LaurentPolynomial.T (-1)) =
        C (LaurentPolynomial.C (LaurentPolynomial.T 1)) * unknotLeadInt -
          C (LaurentPolynomial.T 1) * unknotConstInt by
        simp [unknotLeadInt, unknotConstInt, map_sub, map_mul]; ring]
      exact dvd_sub (h1.mul_left _) (h0.mul_left _)
    have hr0 : r.natDegree = 0 := by
      have := natDegree_le_of_dvd he (C_ne_zero.2 cross_ne_zero)
      rwa [natDegree_C, Nat.le_zero] at this
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hr0
    rw [C_dvd_iff_dvd_coeff] at h1
    exact isUnit_C.2 (isUnit_of_dvd_unit (by simpa [unknotLeadInt] using h1 1)
      (LaurentPolynomial.isUnit_T 1))
  · rw [natDegree_unknotRecursion]
    by_contra hlt
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (show β.natDegree = 0 by omega)
    refine hβ ?_
    have h := (isRecursion_unknot_iff (c₁ := 0) (c₀ := c)).1 (by simpa using hrec)
    rw [unknot_order_zero independent_AQField (p := c) fun n => by simpa using h n, map_zero]

/-- Every Q-deformed A-polynomial of the unknot is a unit times the standard one. -/
theorem exists_unit_eq_unknotAPoly {A : ℤ[T;T⁻¹][X][X]}
    (h : IsQDeformedAPolynomial symmetricUnknotValue A) :
    ∃ u : ℤ[T;T⁻¹][X], IsUnit u ∧ A = C u * unknotAPoly := by
  obtain ⟨γ, hprim, hrec, hmin, rfl⟩ := h
  have hinj : Function.Injective (mapRingHom (mapRingHom laurentToAQField)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ laurentToAQField_injective)
  have hne : unknotRecursion.map (mapRingHom laurentToAQField) ≠ 0 := fun h0 => by
    have : unknotRecursion = 0 := hinj (by simpa using h0)
    simpa [this] using natDegree_unknotRecursion
  have hdeg : γ.natDegree ≤ 1 := (hmin _ hne isRecursion_unknotRecursion).trans
    (natDegree_map_le.trans natDegree_unknotRecursion.le)
  obtain ⟨c₁, c₀, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
  rw [Polynomial.map_add, Polynomial.map_mul, map_C, map_C, map_X, isRecursion_unknot_iff] at hrec
  have hrel : c₀ * unknotLeadInt + c₁ * unknotConstInt = 0 := by
    refine Polynomial.map_injective _ laurentToAQField_injective ?_
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_zero]
    rw [← unknot_first_order independent_AQField hrec]
    simp [unknotLead, unknotConst, unknotLeadInt, unknotConstInt, laurentToAQField]
  set av : ℤ[T;T⁻¹][T;T⁻¹] := LaurentPolynomial.C (LaurentPolynomial.T 1)
  set qv : ℤ[T;T⁻¹][T;T⁻¹] := LaurentPolynomial.T 1
  set e := qv * LaurentPolynomial.C (LaurentPolynomial.T (-1)) - av * LaurentPolynomial.T (-1)
  have he : C e = C av * unknotLeadInt - C qv * unknotConstInt := by
    simp [e, av, qv, unknotLeadInt, unknotConstInt, map_sub, map_mul]
    ring
  have h1 : C e * c₁ = unknotLeadInt * (C av * c₁ + C qv * c₀) := by
    rw [he]
    linear_combination -(C qv) * hrel
  obtain ⟨u, hu⟩ := C_dvd_of_dvd_lead_mul h1
  have he0 : C e ≠ 0 := C_ne_zero.2 cross_ne_zero
  have hc₁ : c₁ = unknotLeadInt * u := mul_left_cancel₀ he0 (by rw [h1, hu]; ring)
  have hlead : unknotLeadInt ≠ 0 := by
    intro h0
    have := natDegree_unknotRecursion
    simp [unknotRecursion, h0] at this
  have hc₀ : c₀ = -(unknotConstInt * u) := mul_right_cancel₀ hlead (by
    linear_combination hrel - unknotConstInt * hc₁)
  have hγ : C c₁ * X + C c₀ = C u * unknotRecursion := by
    rw [hc₁, hc₀, unknotRecursion, map_neg, map_mul, map_mul]
    ring
  rw [hγ] at hprim ⊢
  refine ⟨_, (hprim u (dvd_mul_right _ _)).map
    (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1)), ?_⟩
  rw [Polynomial.map_mul, map_C, map_unknotRecursion]

end Homfly.SymColour

end
