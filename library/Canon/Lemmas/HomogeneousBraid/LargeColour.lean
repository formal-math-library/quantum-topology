/-
The large colour expansion of a homogeneous braid word in powers of `ħ`.
-/
import Canon.Lemmas.HomogeneousBraid.Assembly
import Canon.Lemmas.HomogeneousBraid.TwoVariable
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# From powers of `q - 1` to powers of `ħ`

The integral expansion of Rozansky, in powers of `q - 1`, becomes at `q = e ^ ħ` the large
colour expansion `∑ P j (x) / Δ (x) ^ (2 * j + 1) * ħ ^ j`, `x = e ^ (n ħ)`; here `q` is turned
to its inverse, so that the right-handed trefoil has `q⁻¹ + q⁻³ - q⁻⁴` at colour two.

* `HomogeneousBraid.expSubstSeries`: the substitution `X = e ^ ħ - 1` in series over `ℤ`.
* `HomogeneousBraid.expandColour`: the expansion at `x = e ^ θ`.
* `HomogeneousBraid.exists_largeColour_expansion`: the expansion, its symmetry and its
  expansions at `x = 0` for a homogeneous word.

Lemma-level file: no notion of the library is defined here.
-/

namespace HomogeneousBraid

open PowerSeries MelvinMorton

/-- The series `e ^ ħ - 1` may be substituted. -/
theorem hasSubst_exp_sub_one : HasSubst (exp ℚ - 1 : PowerSeries ℚ) :=
  HasSubst.of_constantCoeff_zero' (by simp)

/-- The substitution `X = e ^ ħ - 1` in a power series with integer coefficients. -/
noncomputable def expSubstSeries : PowerSeries ℤ →+* PowerSeries ℚ :=
  (substAlgHom hasSubst_exp_sub_one).toRingHom.comp (PowerSeries.map (Int.castRingHom ℚ))

/-- The series `(e ^ ħ - 1) ^ n` starts in degree `n`. -/
theorem coeff_exp_sub_one_pow_of_lt {j n : ℕ} (h : j < n) :
    coeff j ((exp ℚ - 1 : PowerSeries ℚ) ^ n) = 0 :=
  X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp)) n) j h

/-- The coefficients of the substitution. -/
theorem coeff_expSubstSeries (f : PowerSeries ℤ) (k : ℕ) :
    coeff k (expSubstSeries f) =
      ∑ n ∈ Finset.range (k + 1), ((coeff n f : ℤ) : ℚ) * coeff k ((exp ℚ - 1) ^ n) := by
  change coeff k (substAlgHom hasSubst_exp_sub_one (PowerSeries.map (Int.castRingHom ℚ) f)) = _
  rw [coe_substAlgHom, coeff_subst' hasSubst_exp_sub_one,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1))]
  · simp
  · intro n hn
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hn (by simp [coeff_exp_sub_one_pow_of_lt (show k < n by omega)])

/-- The substitution sends `X` to `e ^ ħ - 1`. -/
theorem expSubstSeries_X : expSubstSeries X = exp ℚ - 1 := by
  change substAlgHom hasSubst_exp_sub_one (PowerSeries.map (Int.castRingHom ℚ) X) = _
  rw [PowerSeries.map_X, coe_substAlgHom, subst_X hasSubst_exp_sub_one]

/-- The substitution in the sum of a series of series. -/
theorem coeff_expSubstSeries_diagonalHom (G : ℕ → PowerSeries ℤ) (k : ℕ) :
    coeff k (expSubstSeries (diagonalHom (PowerSeries.mk G))) =
      ∑ n ∈ Finset.range (k + 1), coeff k ((exp ℚ - 1) ^ n * expSubstSeries (G n)) := by
  obtain ⟨R, hR⟩ : (X : PowerSeries ℤ) ^ (k + 1) ∣
      diagonalHom (PowerSeries.mk G) - ∑ n ∈ Finset.range (k + 1), X ^ n * G n := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, coeff_diagonalHom, map_sum, sub_eq_zero,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff j (coeff i (PowerSeries.mk G)))]
    simp only [coeff_mk, coeff_X_pow_mul']
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have h : coeff k (expSubstSeries (X ^ (k + 1) * R)) = 0 := by
    rw [map_mul, map_pow, expSubstSeries_X]
    exact X_pow_dvd_iff.mp
      (Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp)) _) _) k (Nat.lt_succ_self k)
  rw [← hR, map_sub, map_sub, sub_eq_zero] at h
  rw [h, map_sum, map_sum]
  simp only [map_mul, map_pow, expSubstSeries_X]

/-- The substitution sends `1 + X` to `e ^ ħ`. -/
theorem map_expSubstSeries_onePlusX :
    Units.map (expSubstSeries : PowerSeries ℤ →* PowerSeries ℚ) onePlusX = expUnitB 1 := by
  apply Units.ext
  rw [Units.coe_map, MonoidHom.coe_coe, coe_onePlusX, map_add, map_one, expSubstSeries_X,
    coe_expUnit, rescale_one, RingHom.id_apply]
  ring

/-- The powers of `1 + X` under the substitution. -/
theorem expSubstSeries_onePlusX_zpow (n : ℤ) :
    expSubstSeries ((onePlusX ^ n : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      ((expUnitB n : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  have h := congrArg (fun u : (PowerSeries ℚ)ˣ => (u : PowerSeries ℚ))
    (map_zpow (Units.map (expSubstSeries : PowerSeries ℤ →* PowerSeries ℚ)) onePlusX n)
  simp only [Units.coe_map, MonoidHom.coe_coe, map_expSubstSeries_onePlusX] at h
  rw [h, expUnit_zpow, mul_one]

/-- The expansion at `x = e ^ θ` of a Laurent polynomial in `x`. -/
noncomputable def expandColour : LaurentPolynomial ℚ →+* PowerSeries ℚ :=
  LaurentPolynomial.eval₂ PowerSeries.C (expUnitB 1)

/-- The expansion of a monomial at `x = e ^ θ`. -/
theorem expandColour_C_mul_T (a : ℚ) (k : ℤ) :
    expandColour (LaurentPolynomial.C a * LaurentPolynomial.T k) =
      PowerSeries.C a * ((expUnitB k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  rw [expandColour, LaurentPolynomial.eval₂_C_mul_T, expUnit_zpow, mul_one]

/-- The expansion of a constant at `x = e ^ θ`. -/
theorem expandColour_C (a : ℚ) : expandColour (LaurentPolynomial.C a) = PowerSeries.C a :=
  LaurentPolynomial.eval₂_C _ _ a

/-- Rescaling fixes constants. -/
theorem rescale_constant (a r : ℚ) : rescale a (PowerSeries.C r) = PowerSeries.C r := by
  ext i
  rw [coeff_rescale, coeff_C]
  split_ifs with h <;> simp [h]

/-- Inverting `x` changes the sign of `θ`. -/
theorem rescale_neg_one_expandColour (p : LaurentPolynomial ℚ) :
    rescale (-1) (expandColour p) = expandColour (LaurentPolynomial.invert p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T k a =>
    rw [expandColour_C_mul_T, map_mul, map_mul (LaurentPolynomial.invert (R := ℚ)),
      LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, expandColour_C_mul_T, coe_expUnit,
      coe_expUnit, rescale_rescale]
    congr 1
    · exact rescale_constant _ _
    · congr 1
      push_cast
      ring_nf

/-- The expansion at `q = e ^ ħ` factors through that at `q = 1 + X`. -/
theorem expSubstSeries_expandAtOne (p : LaurentPolynomial ℤ) :
    expSubstSeries (expandAtOne p) = LaurentPolynomial.expSubstB p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T k a =>
    rw [LaurentPolynomial.expSubstB, LaurentPolynomial.expExpansion_C_mul_T_eq, mul_one,
      map_mul, map_mul, expandAtOne_T_eq, expSubstSeries_onePlusX_zpow,
      eq_intCast (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) a, map_intCast, map_intCast]

/-- The expansion at `t = q ^ N`, at `q = e ^ ħ`. -/
theorem expSubstSeries_expandAtPow (N : ℤ) (p : LaurentPolynomial ℤ) :
    expSubstSeries (expandAtPow N p) =
      rescale (N : ℚ) (expandColour (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p)) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T k a =>
    simp only [map_mul, LaurentPolynomial.mapRingHom_intCast_T]
    rw [expandAtPow_C, expandAtPow_T, expSubstSeries_onePlusX_zpow,
      ← one_mul (LaurentPolynomial.T k : LaurentPolynomial ℚ), ← map_one LaurentPolynomial.C,
      expandColour_C_mul_T, map_one, one_mul, coe_expUnit, coe_expUnit, rescale_rescale,
      eq_intCast (PowerSeries.C : ℤ →+* PowerSeries ℤ) a,
      eq_intCast (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) a]
    simp only [map_intCast]
    push_cast
    rw [mul_comm (N : ℚ)]

/-- The coefficient of `ħ ^ j` in `(e ^ ħ - 1) ^ n`. -/
noncomputable def expSubOneCoeff (j n : ℕ) : ℚ := coeff j ((exp ℚ - 1 : PowerSeries ℚ) ^ n)

/-- **The large colour expansion of a homogeneous word.**  With `q` the inverse of the fourth
power of the variable of `ColoredJones.normalized`, there are symmetric Laurent polynomials
`P j`, `P 0 = 1`, and a series `W` in `θ` and `ħ` with `W j * Δ (e ^ θ) ^ (2 * j + 1) = P j (e ^ θ)`
that takes at `θ = n ħ` the coloured Jones polynomial at `q = e ^ ħ`; and there are integer
Laurent polynomials `g i` in `q`, zero for small `i`, whose expansions at `q = e ^ ħ` are the
expansions at `x = 0` of `P j / Δ ^ (2 * j + 1)`. -/
theorem exists_largeColour_expansion {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (hw : (Braid.strandPerm w).IsCycleOn Set.univ) (sgn : Fin m → Bool)
    (hsgn : ∀ x ∈ w, x.2 = sgn x.1) (huse : ∀ i : Fin m, ∃ b, (i, b) ∈ w) (ε : ℤˣ)
    (hnum : HasCommonNumerators (invertedOfSigns sgn)
      (w.reverse.map ColoredJones.toCrossing) 0 ε) :
    ∃ (P : ℕ → LaurentPolynomial ℚ) (W : PowerSeries (PowerSeries ℚ))
      (g : ℤ → LaurentPolynomial ℤ) (b : ℤ),
      P 0 = 1 ∧ (∀ j, LaurentPolynomial.invert (P j) = P j) ∧
      (∀ j, coeff j W * expandColour (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
        (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)))) ^ (2 * j + 1) =
          expandColour (P j)) ∧
      (∀ j, rescale (-1) (coeff j W) = coeff j W) ∧
      (∀ N : ℕ, 1 ≤ N →
        rescale (-1 / 4 : ℚ) (LaurentPolynomial.expSubstB (ColoredJones.normalized N (m + 1) w)) =
          evalColour N W) ∧
      (∀ i, i < b → g i = 0) ∧
      ∀ j, ∃ S : LaurentSeries ℚ,
        (∀ i, S.coeff i = coeff j (LaurentPolynomial.expSubstB (g i))) ∧
        S * expandAtZero (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
            (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)))) ^ (2 * j + 1) =
          expandAtZero (P j) := by
  obtain ⟨R, d, dinv, g, b, hdinv, hd, hF, hg0, hS⟩ :=
    exists_laurentPolynomial_expansion w hw sgn hsgn huse ε hnum
  set φ : LaurentPolynomial ℤ →+* LaurentPolynomial ℚ :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) with hφ
  set Δ := Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) with hΔ
  set Rh : ℕ → LaurentPolynomial ℤ := fun n => Polynomial.aeval
    (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) (R n) with hRh
  have hinvert : ∀ p : LaurentPolynomial ℤ,
      LaurentPolynomial.invert (φ p) = φ (LaurentPolynomial.invert p) := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T k a =>
      simp only [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, hφ,
        LaurentPolynomial.mapRingHom_intCast_T]
      rw [eq_intCast (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) a]
      simp
  have hsymR : ∀ n, LaurentPolynomial.invert (φ (Rh n)) = φ (Rh n) := fun n => by
    rw [hinvert, hRh, LaurentPolynomial.invert_aeval_T_add_T_neg_sub_two]
  have hsymΔ : LaurentPolynomial.invert (φ Δ) = φ Δ := by
    rw [hinvert, ← hd, LaurentPolynomial.invert_aeval_T_add_T_neg_sub_two]
  -- the inverse of the Alexander polynomial at `x = e ^ θ`
  set V := expSubstSeries (dinv.subst (alphaSq 1)) with hV
  have hΔV : ∀ N : ℕ, rescale (N : ℚ) (expandColour (φ Δ)) *
      expSubstSeries (dinv.subst (alphaSq N)) = 1 := by
    intro N
    have h := congrArg expSubstSeries (expandAtPow_aeval_mul_subst N d dinv hdinv)
    rw [map_mul, map_one, expSubstSeries_expandAtPow, hd, Int.cast_natCast] at h
    exact h
  have hV1 : expandColour (φ Δ) * V = 1 := by
    have h := hΔV 1
    rwa [Nat.cast_one, rescale_one, RingHom.id_apply] at h
  have hVN : ∀ N : ℕ, expSubstSeries (dinv.subst (alphaSq N)) = rescale (N : ℚ) V := by
    intro N
    refine (left_inv_eq_right_inv ?_ (hΔV N)).symm
    rw [← map_mul, mul_comm, hV1, map_one]
  -- numerators and series
  set G : ℕ → PowerSeries ℚ := fun n => expandColour (φ (Rh n)) * V ^ (2 * n + 1) with hG
  set P : ℕ → LaurentPolynomial ℚ := fun j => ∑ n ∈ Finset.range (j + 1),
    LaurentPolynomial.C ((-1) ^ j * expSubOneCoeff j n) * φ Δ ^ (2 * (j - n)) * φ (Rh n) with hP
  set W : PowerSeries (PowerSeries ℚ) := PowerSeries.mk fun j => ∑ n ∈ Finset.range (j + 1),
    PowerSeries.C ((-1) ^ j * expSubOneCoeff j n) * G n with hW
  have hGeven : ∀ n, rescale (-1) (G n) = G n := by
    intro n
    have hV' : rescale (-1) V = V := by
      refine left_inv_eq_right_inv ?_ hV1
      rw [← hsymΔ, ← rescale_neg_one_expandColour, ← map_mul, mul_comm, hV1, map_one]
    rw [hG]
    simp only [map_mul, map_pow, hV', rescale_neg_one_expandColour, hsymR]
  have hWeven : ∀ j, rescale (-1) (coeff j W) = coeff j W := by
    intro j
    simp only [hW, coeff_mk, map_sum, map_mul, hGeven, rescale_constant]
  -- the coloured Jones polynomials
  obtain ⟨J, hJ, hJF⟩ := hF
  have hJones : ∀ N : ℕ, 1 ≤ N →
      rescale (-1 / 4 : ℚ) (LaurentPolynomial.expSubstB (ColoredJones.normalized N (m + 1) w)) =
        evalColour N W := by
    intro N hN
    rw [← hJ N hN, LaurentPolynomial.rescale_expSubst,
      LaurentPolynomial.expExpansion_mapDomain_mul,
      show ((4 : ℤ) : ℚ) * (-1 / 4) = -1 by norm_num, ← LaurentPolynomial.rescale_expSubst,
      ← expSubstSeries_expandAtOne, ← hJF N hN, specialize_ratSeries]
    have hterm : ∀ n, expSubstSeries (expandAtPow (N : ℤ) (Polynomial.aeval
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) (R n)) *
        dinv.subst (alphaSq N) ^ (2 * n + 1)) = rescale (N : ℚ) (G n) := by
      intro n
      rw [map_mul, map_pow, hVN, expSubstSeries_expandAtPow, Int.cast_natCast, hG, map_mul,
        map_pow]
    ext k
    rw [coeff_rescale, coeff_expSubstSeries_diagonalHom, coeff_evalColour, Finset.mul_sum]
    simp only [hterm, hW, coeff_mk, map_sum, coeff_C_mul, Finset.mul_sum]
    simp only [coeff_mul, coeff_rescale, Finset.mul_sum]
    have hmem : ∀ x y, x ∈ Finset.range (k + 1) ∧ y ∈ Finset.range (x + 1) ↔
        x ∈ Finset.Icc y k ∧ y ∈ Finset.range (k + 1) := fun x y => by
      simp only [Finset.mem_range, Finset.mem_Icc]
      omega
    rw [Finset.sum_comm' hmem]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine (Finset.sum_subset (s₁ := Finset.Icc n k) (fun a ha => ?_) fun a ha ha' => ?_).symm.trans
      (Finset.sum_congr rfl fun a ha => ?_)
    · simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢
      omega
    · simp only [Finset.mem_Icc, Finset.mem_range] at ha ha'
      rw [coeff_exp_sub_one_pow_of_lt (by omega : a < n)]
      ring
    · simp only [Finset.mem_Icc] at ha
      have hev := congrArg (coeff (k - a)) (hGeven n)
      rw [coeff_rescale] at hev
      have hk : (-1 : ℚ) ^ k = (-1) ^ a * (-1) ^ (k - a) := by
        rw [← pow_add]
        congr 1
        omega
      simp only [expSubOneCoeff]
      linear_combination (N : ℚ) ^ (k - a) * coeff a ((exp ℚ - 1 : PowerSeries ℚ) ^ n) *
        coeff (k - a) (G n) * hk +
        (N : ℚ) ^ (k - a) * coeff a ((exp ℚ - 1 : PowerSeries ℚ) ^ n) * (-1) ^ a * hev
  refine ⟨P, W, fun i => LaurentPolynomial.invert (g i), b, ?_, fun j => ?_, fun j => ?_, hWeven,
    hJones, fun i hi => by simp [hg0 i hi], fun j => ?_⟩
  · obtain ⟨P', d', dinv', hP0, -, hd', hF'⟩ :=
      exists_isIntegralExpansion_ratSeries (Nat.succ_pos m) w hw
    have h1 : ratSeries R dinv = ratSeries P' dinv' :=
      (show IsIntegralExpansion (m + 1) w (ratSeries R dinv) from ⟨J, hJ, hJF⟩).unique hF'
    have h2 := congrArg (coeff 0) h1
    rw [coeff_ratSeries, coeff_ratSeries, hP0] at h2
    have h3 : d' = d :=
      LaurentPolynomial.aeval_T_add_T_neg_sub_two_injective (hd'.trans hd.symm)
    have h4 := coeff_zero_mul_eq_one_of_isCycleOn (Nat.succ_pos m) w hw
      (show IsIntegralExpansion (m + 1) w (ratSeries R dinv) from ⟨J, hJ, hJF⟩) hd
    rw [coeff_ratSeries, mul_zero, zero_add, pow_one, mul_assoc, mul_comm dinv, hdinv,
      mul_one] at h4
    have h5 : R 0 = 1 := Polynomial.coe_injective ℤ (by rw [h4, Polynomial.coe_one])
    simp [hP, expSubOneCoeff, hRh, h5]
  · simp only [hP, map_sum, map_mul, map_pow, LaurentPolynomial.invert_C, hsymR, hsymΔ]
  · rw [hW, coeff_mk, Finset.sum_mul, hP, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    simp only [map_mul, map_pow, expandColour_C, hG]
    rw [show 2 * j + 1 = 2 * n + 1 + 2 * (j - n) by omega, pow_add]
    have hu : (V * expandColour (φ Δ)) ^ (2 * n + 1) = 1 := by rw [mul_comm, hV1, one_pow]
    linear_combination PowerSeries.C (-1 : ℚ) ^ j * PowerSeries.C (expSubOneCoeff j n) *
      expandColour (φ (Rh n)) * expandColour (φ Δ) ^ (2 * (j - n)) * hu
  · choose S hS1 hS2 using hS
    refine ⟨∑ n ∈ Finset.range (j + 1),
      HahnSeries.C ((-1) ^ j * expSubOneCoeff j n) * S n, fun i => ?_, ?_⟩
    · rw [HahnSeries.coeff_sum, LaurentPolynomial.expSubstB,
        LaurentPolynomial.expExpansion_invert_eq, ← LaurentPolynomial.rescale_expSubst,
        coeff_rescale, ← expSubstSeries_expandAtOne, coeff_expSubstSeries, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, hS1, expSubOneCoeff]
      ring
    · rw [Finset.sum_mul, hP, map_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_range] at hn
      have hC : ∀ r : ℚ, expandAtZero (LaurentPolynomial.C r) = HahnSeries.C r :=
        fun r => LaurentPolynomial.eval₂_C _ _ r
      simp only [map_mul, map_pow, hC]
      rw [show 2 * j + 1 = 2 * n + 1 + 2 * (j - n) by omega, pow_add]
      linear_combination HahnSeries.C (-1 : ℚ) ^ j * HahnSeries.C (expSubOneCoeff j n) *
        expandAtZero (φ Δ) ^ (2 * (j - n)) * hS2 n

end HomogeneousBraid
