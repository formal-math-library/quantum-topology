/-
The phase factor of the states of quantum mechanics.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.FurtherTheorems.BVBFVGluing.Mechanics
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-!
# The phase factor

The phase factor `exp (-(i/ħ) ∑ pᵢ qⁱ)` has the coefficient `(-(i/ħ)) ^ m / m!` at `p ^ m q ^ m`,
and no others.  These are the inverses of the weights in the pairing of states.

## Main results

* `FurtherTheorems.BVBFVGluing.coeff_phaseFactor`
* `FurtherTheorems.BVBFVGluing.pderiv_phaseFactor`
* `FurtherTheorems.BVBFVGluing.pairingWeight_mul_coeff_phaseFactor`
-/

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV

variable {κ : Type} [Fintype κ]

/-- The products of powers of the monomials `pᵢ qⁱ`. -/
theorem prod_X_mul_X_pow {R : Type*} [CommRing R] (k : κ →₀ ℕ) :
    ∏ i, (MvPowerSeries.X (Sum.inr i) * MvPowerSeries.X (Sum.inl i) :
      MvPowerSeries (κ ⊕ κ) R) ^ k i = MvPowerSeries.monomial (Finsupp.sumElim k k) 1 := by
  classical
  have hsum : ∑ i, (Finsupp.single (Sum.inr i) (k i) + Finsupp.single (Sum.inl i) (k i)) =
      Finsupp.sumElim k k := by
    ext (i | i) <;> simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  simp only [mul_pow, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, mul_one,
    MvPowerSeries.prod_monomial, Finset.prod_const_one, hsum]

/-- The coefficients of the powers of `∑ pᵢ qⁱ`. -/
theorem coeff_sum_X_mul_X_pow {R : Type*} [CommRing R] [DecidableEq κ] (d : ℕ) (a b : κ →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.sumElim a b) ((∑ i, (MvPowerSeries.X (Sum.inr i) *
      MvPowerSeries.X (Sum.inl i) : MvPowerSeries (κ ⊕ κ) R)) ^ d) =
      if a.degree = d ∧ a = b then (Nat.multinomial Finset.univ a : R) else 0 := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, map_sum]
  have hterm (k : κ → ℕ) : MvPowerSeries.coeff (Finsupp.sumElim a b)
      ((Nat.multinomial Finset.univ k : MvPowerSeries (κ ⊕ κ) R) *
        ∏ i, (MvPowerSeries.X (Sum.inr i) * MvPowerSeries.X (Sum.inl i)) ^ k i) =
      if k = a then if a = b then (Nat.multinomial Finset.univ a : R) else 0 else 0 := by
    have hk := prod_X_mul_X_pow (R := R) (Finsupp.equivFunOnFinite.symm k)
    rw [Finsupp.coe_equivFunOnFinite_symm] at hk
    rw [hk, ← nsmul_eq_mul, map_nsmul, MvPowerSeries.coeff_monomial]
    by_cases h : k = a
    · subst h
      rw [if_pos rfl, Finsupp.equivFunOnFinite_symm_coe]
      by_cases hab : a = b
      · rw [if_pos hab, hab, if_pos rfl, nsmul_one]
      · rw [if_neg hab, if_neg, nsmul_zero]
        exact fun h => hab (by ext i; exact (DFunLike.congr_fun h (Sum.inr i)).symm)
    · rw [if_neg h, if_neg, nsmul_zero]
      exact fun h' => h (by ext i; exact (DFunLike.congr_fun h' (Sum.inl i)).symm)
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite_eq']
  simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
    ← Finsupp.degree_eq_sum]
  rw [← ite_and]

theorem hasSubst_phase : PowerSeries.HasSubst (hbarMonomial (-Complex.I) (-1) •
    ∑ i, (MvPowerSeries.X (Sum.inr i) * MvPowerSeries.X (Sum.inl i) :
      MvPowerSeries (κ ⊕ κ) (LaurentPolynomial ℂ))) := by
  refine PowerSeries.HasSubst.of_constantCoeff_zero ?_
  simp

/-- The coefficients of `exp (-(i/ħ) ∑ pᵢ qⁱ)`. -/
theorem coeff_phaseFactor [DecidableEq κ] (a b : κ →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.sumElim a b) (phaseFactor κ) =
      if a = b then hbarMonomial ((-Complex.I) ^ a.degree / ∏ i, (a i).factorial)
        (-a.degree) else 0 := by
  rw [phaseFactor, PowerSeries.coeff_subst hasSubst_phase, finsum_eq_single _ a.degree]
  · rw [smul_pow, map_smul, coeff_sum_X_mul_X_pow, PowerSeries.coeff_exp]
    by_cases h : a = b
    · rw [if_pos ⟨rfl, h⟩, if_pos h]
      have hQ (x : ℚ) : algebraMap ℚ (LaurentPolynomial ℂ) x = LaurentPolynomial.C (x : ℂ) :=
        RingHom.congr_fun (Subsingleton.elim _
          ((LaurentPolynomial.C (R := ℂ)).comp (algebraMap ℚ ℂ))) x
      rw [hQ, hbarMonomial, mul_pow, LaurentPolynomial.T_pow, ← map_pow, smul_eq_mul, smul_eq_mul,
        mul_neg_one, hbarMonomial, ← map_natCast (LaurentPolynomial.C (R := ℂ)), mul_right_comm,
        ← map_mul, ← mul_assoc, ← map_mul]
      congr 2
      have hm := congrArg (Nat.cast (R := ℂ)) (Nat.multinomial_spec Finset.univ a)
      rw [← Finsupp.degree_eq_sum, Nat.cast_mul] at hm
      have h₁ : ((a.degree.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have h₂ : ((∏ i, (a i).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _)
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, eq_div_iff h₂, mul_assoc, mul_assoc,
        mul_comm ((Nat.multinomial _ _ : ℕ) : ℂ), hm]
      field_simp
    · rw [if_neg fun h' => h h'.2, if_neg h, smul_zero, smul_zero]
  · intro d hd
    rw [smul_pow, map_smul, coeff_sum_X_mul_X_pow, if_neg fun h => hd h.1.symm, smul_zero,
      smul_zero]

/-- A product over the exponents changes by one factor when one exponent grows by one. -/
theorem prod_add_single {M : Type*} [CommMonoid M] (u : ℕ → M) (c : M) (a : κ →₀ ℕ) (j : κ)
    (hu : u (a j + 1) = c * u (a j)) :
    ∏ i, u ((a + Finsupp.single j 1 : κ →₀ ℕ) i) = c * ∏ i, u (a i) := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => u (a i)) (Finset.mem_univ j), ← mul_assoc, ← hu,
    Finsupp.add_apply, Finsupp.single_eq_same]
  refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]

section Coefficients

variable {R : Type*} [CommRing R] {σ : Type*}

theorem coeff_add_single_mul_X (s : σ) (n : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    MvPowerSeries.coeff (n + Finsupp.single s 1) (f * MvPowerSeries.X s) =
      MvPowerSeries.coeff n f := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_add_mul_monomial, mul_one]

theorem coeff_mul_X_eq_zero {s : σ} {n : σ →₀ ℕ} (h : n s = 0) (f : MvPowerSeries σ R) :
    MvPowerSeries.coeff n (f * MvPowerSeries.X s) = 0 := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_mul_monomial, if_neg]
  intro hle
  have := hle s
  rw [Finsupp.single_eq_same, h] at this
  exact absurd this (by decide)

end Coefficients

omit [Fintype κ] in
theorem sumElim_add_single_inl (a b : κ →₀ ℕ) (j : κ) :
    Finsupp.sumElim a b + Finsupp.single (Sum.inl j) 1 =
      Finsupp.sumElim (a + Finsupp.single j 1) b := by
  classical
  ext (i | i) <;> simp [Finsupp.single_apply]

omit [Fintype κ] in
theorem sumElim_add_single_inr (a b : κ →₀ ℕ) (j : κ) :
    Finsupp.sumElim a b + Finsupp.single (Sum.inr j) 1 =
      Finsupp.sumElim a (b + Finsupp.single j 1) := by
  classical
  ext (i | i) <;> simp [Finsupp.single_apply]

omit [Fintype κ] in
theorem exists_eq_add_single {b : κ →₀ ℕ} {j : κ} (h : b j ≠ 0) :
    ∃ b', b = b' + Finsupp.single j 1 :=
  ⟨b - Finsupp.single j 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2
    (Nat.one_le_iff_ne_zero.2 h))).symm⟩

/-- The derivative of the phase factor by `qʲ`. -/
theorem pderiv_phaseFactor (j : κ) :
    hbarMonomial Complex.I 1 • MvPowerSeries.pderiv _ (Sum.inl j) (phaseFactor κ) =
      phaseFactor κ * MvPowerSeries.X (Sum.inr j) := by
  classical
  refine MvPowerSeries.ext fun n => ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective n
  change MvPowerSeries.coeff (Finsupp.sumElim a b) _ = MvPowerSeries.coeff (Finsupp.sumElim a b) _
  rw [map_smul, MvPowerSeries.coeff_pderiv, sumElim_add_single_inl, coeff_phaseFactor]
  by_cases hb : b j = 0
  · rw [coeff_mul_X_eq_zero (n := Finsupp.sumElim a b) (s := Sum.inr j) hb, if_neg, zero_mul,
      smul_zero]
    rintro rfl
    simp at hb
  · obtain ⟨b, rfl⟩ := exists_eq_add_single hb
    rw [← sumElim_add_single_inr, coeff_add_single_mul_X, coeff_phaseFactor]
    by_cases hab : a = b
    · rw [if_pos hab, if_pos (congrArg (· + _) hab)]
      have hcast : ((Finsupp.sumElim a (b + Finsupp.single j 1) (Sum.inl j) : ℕ) :
          LaurentPolynomial ℂ) + 1 = hbarMonomial (a j + 1) 0 := by
        simp [hbarMonomial]
      have ha : (a j : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
      have hP : ((∏ i, (a i).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _)
      rw [sumElim_add_single_inr, hcast, prod_add_single _ _ a j (Nat.factorial_succ (a j)),
        map_add, Finsupp.degree_single, smul_eq_mul, hbarMonomial_mul, hbarMonomial_mul]
      congr 1
      · rw [Nat.cast_mul, Nat.cast_add_one, pow_succ]
        field_simp
        linear_combination -Complex.I_sq
      · push_cast
        ring
    · rw [if_neg hab, if_neg fun h => hab (add_right_cancel h), zero_mul, smul_zero]

/-- The weight of a monomial in the pairing grows with an exponent. -/
theorem pairingWeight_add_single (m : κ →₀ ℕ) (j : κ) :
    hbarMonomial (∏ i, Complex.I ^ (m + Finsupp.single j 1 : κ →₀ ℕ) i *
        ((m + Finsupp.single j 1 : κ →₀ ℕ) i).factorial) (m + Finsupp.single j 1).degree =
      hbarMonomial (∏ i, Complex.I ^ m i * (m i).factorial) m.degree *
        (hbarMonomial Complex.I 1 * (m j + 1)) := by
  have hcast : (m j : LaurentPolynomial ℂ) + 1 = hbarMonomial (m j + 1) 0 := by
    simp [hbarMonomial]
  rw [prod_add_single (fun n => Complex.I ^ n * n.factorial) (Complex.I * (m j + 1)) m j, hcast,
    hbarMonomial_mul, hbarMonomial_mul, map_add, Finsupp.degree_single]
  · congr 1
    ring
  · rw [Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- The weight of a monomial in the pairing is inverse to the coefficient of the phase factor. -/
theorem pairingWeight_mul_coeff_phaseFactor [DecidableEq κ] (a m : κ →₀ ℕ) :
    hbarMonomial (∏ i, Complex.I ^ m i * (m i).factorial) m.degree *
      MvPowerSeries.coeff (Finsupp.sumElim a m) (phaseFactor κ) = if m = a then 1 else 0 := by
  rw [coeff_phaseFactor]
  by_cases h : a = m
  · have hP : ((∏ i, (m i).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _)
    rw [if_pos h, if_pos h.symm, h, hbarMonomial_mul, add_neg_cancel, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, ← Nat.cast_prod, mul_assoc,
      mul_div_cancel₀ _ hP, ← mul_pow]
    simp [hbarMonomial]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

end FurtherTheorems.BVBFVGluing

end
