/-
The expansions at `t = 0` of the Melvin–Morton–Rozansky series of a homogeneous braid word.
-/
import Canon.Lemmas.HomogeneousBraid.Bound
import Canon.Lemmas.HomogeneousBraid.Map
import Canon.Lemmas.HomogeneousBraid.Perturbation
import Canon.Lemmas.HomogeneousBraid.Series
import Canon.Lemmas.MelvinMorton.RationalExpansion

/-!
# The expansions at `t = 0` are Laurent polynomials in `q`

The inverted state sum has Laurent polynomials in `Q` as coefficients of the powers of `t`.  If
the coefficient of `(Q - 1) ^ n` of the inverted sum and that of the Verma-type sum are
expansions of the same rational function up to one sign, these Laurent polynomials expand, at
`Q = 1 + X`, to the expansions at `t = 0` of the rational functions of Rozansky's theorem.

* `HomogeneousBraid.expandAtZero`: the expansion at `t = 0` of a Laurent polynomial in `t`.
* `HomogeneousBraid.HasCommonNumerators`: the two state sums share their numerators up to sign.
* `HomogeneousBraid.exists_laurentPolynomial_expansion`: the conclusion, for a braid word with
  one sign in every column.

Lemma-level file: no notion of the library is defined here.
-/

namespace HomogeneousBraid

open MelvinMorton

/-- The expansion at `t = 0` of a Laurent polynomial in `t` with rational coefficients. -/
noncomputable def expandAtZero : LaurentPolynomial ℚ →+* LaurentSeries ℚ :=
  LaurentPolynomial.eval₂ HahnSeries.C tUnit

/-- The coefficient of `(Q - 1) ^ n` of the Verma-type state sum and that of the inverted one,
times the power `2 * n + 1` of the determinant, tend to the same numerator up to the sign `ε`,
the one at `t = 1` and the other at `t = 0`. -/
def HasCommonNumerators {ι : Type*} [Fintype ι] [DecidableEq ι] (inv : ι → Bool)
    (w : List (Crossing ι)) (o : ι) (ε : ℤˣ) : Prop :=
  ∀ n : ℕ, ∃ r : LaurentPolynomial ℚ,
    (∀ D M : ℕ, (D + (2 * n + 1)) * Fintype.card ι + 1 ≤ M →
      PowerSeries.coeff n (MelvinMorton.stateSum (tSer tRat) (qSer (LaurentPolynomial ℚ)) w o M) *
          Matrix.det (1 - cutMatrix tRat w o) ^ (2 * n + 1) - r
        ∈ Ideal.span {(LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℚ)} ^ D) ∧
    ∀ D : ℕ, ∃ M₀, ∀ M, M₀ ≤ M → ∃ E : PowerSeries ℚ,
      HahnSeries.ofPowerSeries ℤ ℚ
          (PowerSeries.coeff n (swapVars (stateSum (qSer ℚ) inv w o M))) *
          expandAtZero (Matrix.det (1 - cutMatrix tRat w o)) ^ (2 * n + 1) -
        ((ε : ℤ) : LaurentSeries ℚ) * expandAtZero r =
        HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X ^ D * E)

/-- The unit `t` to an integer power. -/
theorem val_tUnit_zpow (j : ℤ) :
    ((tUnit ^ j : (LaurentSeries ℚ)ˣ) : LaurentSeries ℚ) = HahnSeries.single j 1 := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    simp [tUnit, HahnSeries.single_mul_single]
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    simp [tUnit, HahnSeries.single_mul_single, sub_eq_add_neg]

/-- The expansion of a power of `t`. -/
theorem expandAtZero_T (j : ℤ) :
    expandAtZero (LaurentPolynomial.T j) = HahnSeries.single j 1 := by
  rw [expandAtZero, LaurentPolynomial.eval₂_T, val_tUnit_zpow]

/-- The powers of `tRat` are the powers of `T`. -/
theorem val_tRat_zpow (j : ℤ) :
    ((tRat ^ j : (LaurentPolynomial ℚ)ˣ) : LaurentPolynomial ℚ) = LaurentPolynomial.T j := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, Units.val_mul, ih, tRat_val, ← LaurentPolynomial.T_add]
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    have h : ((tRat⁻¹ : (LaurentPolynomial ℚ)ˣ) : LaurentPolynomial ℚ) =
        LaurentPolynomial.T (-1) := Units.inv_eq_of_mul_eq_one_right (by
      rw [tRat_val, ← LaurentPolynomial.T_add]
      simp)
    rw [h, ← LaurentPolynomial.T_add]
    rfl

/-- A multiple of high powers of `t` by a fixed series has no low coefficients. -/
theorem coeff_ofPowerSeries_X_pow_mul_mul (c : LaurentSeries ℚ) (D : ℕ) (E : PowerSeries ℚ)
    {i : ℤ} (hi : i < D + c.order) :
    (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X ^ D * E) * c).coeff i = 0 := by
  have hc : c = HahnSeries.single c.order (1 : ℚ) *
      HahnSeries.ofPowerSeries ℤ ℚ c.powerSeriesPart :=
    (LaurentSeries.single_order_mul_powerSeriesPart c).symm
  rw [hc, map_mul, HahnSeries.ofPowerSeries_X_pow,
    show ∀ a b e f : LaurentSeries ℚ, a * b * (e * f) = a * e * (b * f) from fun a b e f => by
      ring,
    ← map_mul, HahnSeries.single_mul_single, one_mul, HahnSeries.coeff_single_mul, one_mul,
    PowerSeries.coeff_coe, if_pos (by omega)]

/-- The coefficient of `(Q - 1) ^ p` of `Q ^ k`. -/
noncomputable def powCoeff (k : ℤ) (p : ℕ) : ℤ :=
  PowerSeries.coeff p ((onePlusX ^ k : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)

/-- The coefficient of `(Q - 1) ^ p` of the normalising factor `(Q / t) ^ k` of the state
sum. -/
theorem coeff_qSer_mul_tSer_inv_zpow (k : ℤ) (p : ℕ) :
    PowerSeries.coeff p (((qSer (LaurentPolynomial ℚ) * (tSer tRat)⁻¹) ^ k :
        (PowerSeries (LaurentPolynomial ℚ))ˣ) : PowerSeries (LaurentPolynomial ℚ)) =
      (powCoeff k p : LaurentPolynomial ℚ) * LaurentPolynomial.T (-k) := by
  have hq : qSer (LaurentPolynomial ℚ) = Units.map ((PowerSeries.map
      (Int.castRingHom (LaurentPolynomial ℚ)) : PowerSeries ℤ →+* _) :
        PowerSeries ℤ →* PowerSeries (LaurentPolynomial ℚ)) onePlusX := by
    apply Units.ext
    rw [val_qSer, Units.coe_map, MonoidHom.coe_coe, coe_onePlusX, map_add, map_one,
      PowerSeries.map_X]
  rw [mul_zpow, inv_zpow', hq, ← map_zpow, Units.val_mul, Units.coe_map, MonoidHom.coe_coe,
    tSer, ← map_zpow, Units.coe_map]
  change PowerSeries.coeff p (_ * PowerSeries.C _) = _
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_map, val_tRat_zpow]
  rfl

/-- The inverted positions of a word with the sign `sgn i` in column `i`. -/
def invertedOfSigns {m : ℕ} (sgn : Fin m → Bool) : Fin (m + 1) → Bool :=
  Fin.cases false fun i => !sgn i

/-- A word with one sign in every column has `invertedOfSigns` as a fitting set. -/
theorem isInvertedSet_invertedOfSigns {m : ℕ} (sgn : Fin m → Bool)
    (w : List (Fin (m + 1 - 1) × Bool)) (hsgn : ∀ x ∈ w, x.2 = sgn x.1) :
    IsInvertedSet (invertedOfSigns sgn) (w.reverse.map ColoredJones.toCrossing) 0 where
  base := rfl
  right_eq c hc := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    have h : (ColoredJones.toCrossing x : Crossing (Fin (m + 1))).right =
        (x.1 : Fin m).succ := Fin.ext rfl
    rw [h]
    simp only [invertedOfSigns, Fin.cases_succ, ← hsgn x (List.mem_reverse.mp hx)]
    rfl

/-- **The expansions at `t = 0` are Laurent polynomials in `q`.**  Let `w` be a braid word on
`m + 1` strands with a knot closure, with the sign `sgn i` at every letter of column `i` and
every column used, and suppose that the Verma-type and the inverted state sums share their
numerators up to sign.  Then there are integer Laurent polynomials `g i` in `q`, zero for small
`i`, such that for every `n` the series `∑ i, [(q - 1) ^ n] (g i) * t ^ i` is the expansion at
`t = 0` of the coefficient `P n / Δ ^ (2 * n + 1)` of the integral Melvin–Morton expansion. -/
theorem exists_laurentPolynomial_expansion {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (hw : (Braid.strandPerm w).IsCycleOn Set.univ) (sgn : Fin m → Bool)
    (hsgn : ∀ x ∈ w, x.2 = sgn x.1) (huse : ∀ i : Fin m, ∃ b, (i, b) ∈ w) (ε : ℤˣ)
    (hnum : HasCommonNumerators (invertedOfSigns sgn)
      (w.reverse.map ColoredJones.toCrossing) 0 ε) :
    ∃ (P : ℕ → Polynomial ℤ) (d : Polynomial ℤ) (dinv : PowerSeries ℤ)
      (g : ℤ → LaurentPolynomial ℤ) (b : ℤ),
      (d : PowerSeries ℤ) * dinv = 1 ∧
      Polynomial.aeval
          (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ) d =
        Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) ∧
      IsIntegralExpansion (m + 1) w (ratSeries P dinv) ∧ (∀ i, i < b → g i = 0) ∧
      ∀ n, ∃ S : LaurentSeries ℚ,
        (∀ i, S.coeff i = ((PowerSeries.coeff n (expandAtOne (g i)) : ℤ) : ℚ)) ∧
        S * expandAtZero (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
            (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)))) ^ (2 * n + 1) =
          expandAtZero (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (Polynomial.aeval
            (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) - 2 : LaurentPolynomial ℤ)
              (P n))) := by
  set inv := invertedOfSigns sgn with hinvdef
  set c : List (Crossing (Fin (m + 1))) := w.reverse.map ColoredJones.toCrossing with hc
  set k : ℤ := ((Fintype.card (Fin (m + 1)) : ℤ) - 1 - exponentSum c) / 2 with hk
  set φ : LaurentPolynomial ℤ →+* LaurentPolynomial ℚ :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) with hφ
  set D₀ := Matrix.det (1 - cutMatrix Burau.tUnit c 0) with hD₀
  have hD₀' : φ D₀ = Matrix.det (1 - cutMatrix tRat c 0) := by
    rw [hD₀, map_det_one_sub_cutMatrix, map_tUnit]
  have hcyc : (wordPerm c).IsCycleOn Set.univ := by
    rw [hc, ColoredJones.wordPerm_map_toCrossing, ColoredJones.strandPerm_reverse]
    exact hw.inv
  have hΔ : Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) =
      LaurentPolynomial.T k * D₀ := by
    rw [hk, hD₀, hc]
    change _ = _ * (1 - cutMatrix Burau.tUnit _ (⟨0, m.succ_pos⟩ : Fin (m + 1))).det
    rw [Burau.alexander_eq, Burau.det_one_sub_cutMatrix,
      Burau.toAdd_exponentSum_mk_eq_wordExponent, ColoredJones.exponentSum_map_toCrossing,
      ColoredJones.wordExponent_reverse, Fintype.card_fin]
    norm_num
  have hinv : IsInvertedSet inv c 0 := isInvertedSet_invertedOfSigns sgn w hsgn
  have hadj : ∀ x ∈ c, (x.right : ℕ) = x.left + 1 := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    rfl
  have huse' : ∀ j : Fin (m + 1), j ≠ 0 → ∃ x ∈ c, x.right = j := by
    intro j hj
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj
    obtain ⟨b, hb⟩ := huse i
    exact ⟨ColoredJones.toCrossing (i, b),
      List.mem_map.mpr ⟨(i, b), List.mem_reverse.mpr hb, rfl⟩, Fin.ext rfl⟩
  -- the numerators over the rationals and over the integers
  choose r hr hr0 using hnum
  set rn : ℕ → LaurentPolynomial ℚ := fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
    (powCoeff k p.1 : LaurentPolynomial ℚ) * LaurentPolynomial.T (-k) *
      φ D₀ ^ (2 * p.1) * r p.2 with hrn
  obtain ⟨R, hR⟩ := exists_laurent_int_sub_mem c hcyc (0 : Fin (m + 1))
  have hRr : ∀ n, φ (R n) = rn n := by
    intro n
    have hsub : ∀ D : ℕ, φ (R n) - rn n ∈
        Ideal.span {(LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℚ)} ^ D := by
      intro D
      set M := (D + (2 * n + 1)) * Fintype.card (Fin (m + 1)) + 1 with hM
      have h1 := Ideal.mem_map_of_mem φ (hR n D M le_rfl)
      rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_sub, map_one, hφ,
        LaurentPolynomial.mapRingHom_intCast_T, ← hφ, map_sub, map_mul, map_pow, hD₀',
        ← PowerSeries.coeff_map, map_normalisedStateSum, map_tSer, map_qSer, map_tUnit] at h1
      have key : PowerSeries.coeff n
            (normalisedStateSum (tSer tRat) (qSer (LaurentPolynomial ℚ)) c 0 M) *
            Matrix.det (1 - cutMatrix tRat c 0) ^ (2 * n + 1) - rn n =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (powCoeff k p.1 : LaurentPolynomial ℚ) *
            LaurentPolynomial.T (-k) * φ D₀ ^ (2 * p.1) *
            (PowerSeries.coeff p.2
                (MelvinMorton.stateSum (tSer tRat) (qSer (LaurentPolynomial ℚ)) c 0 M) *
              Matrix.det (1 - cutMatrix tRat c 0) ^ (2 * p.2 + 1) - r p.2) := by
        rw [normalisedStateSum, ← hk, PowerSeries.coeff_mul, Finset.sum_mul, hrn,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [coeff_qSer_mul_tSer_inv_zpow, hD₀',
          show 2 * n + 1 = 2 * p.1 + (2 * p.2 + 1) by omega, pow_add]
        ring
      have h2 : PowerSeries.coeff n
            (normalisedStateSum (tSer tRat) (qSer (LaurentPolynomial ℚ)) c 0 M) *
            Matrix.det (1 - cutMatrix tRat c 0) ^ (2 * n + 1) - rn n ∈
          Ideal.span {(LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℚ)} ^ D := by
        rw [key]
        refine Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ (hr p.2 D M ?_)
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have : (D + (2 * p.2 + 1)) * Fintype.card (Fin (m + 1)) ≤
            (D + (2 * n + 1)) * Fintype.card (Fin (m + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have h3 := Ideal.sub_mem _ h2 h1
      rwa [sub_sub_sub_cancel_left] at h3
    obtain ⟨R', hR'⟩ := LaurentPolynomial.exists_mapRingHom_eq_of_forall_sub_mem (rn n)
      fun D => ⟨R n, by simpa [neg_sub] using neg_mem (hsub D)⟩
    have : R n = R' := sub_eq_zero.mp (eq_zero_of_forall_mem_span_T_sub_one_pow _ fun D =>
      LaurentPolynomial.mem_span_T_sub_one_pow_of_mapRingHom_mem _ D (by
        rw [map_sub, hR', ← hφ]
        exact hsub D))
    rw [this]
    exact hR'
  -- the integral expansion
  obtain ⟨P, d, dinv, hP, hdinv, hd, hF⟩ :=
    exists_isIntegralExpansion_ratSeries_of_coeffTendsto m.succ_pos w hw
      (fun n => LaurentPolynomial.T ((2 * (n : ℤ) + 1) * k) * R n) fun N u hu =>
        coeffTendsto_normalisedStateSum_of_forall_X_pow_dvd c (0 : Fin (m + 1)) R
          (fun τ hτ V hV E => exists_forall_X_pow_dvd_of_forall_sub_mem c 0 R hR τ hτ V hV E)
          N u (by rwa [← hk, ← hD₀, ← hΔ])
  -- the stable coefficients of the inverted sum
  choose B hB using exists_coeff_stateSum_eq hinv hadj huse' Burau.tUnit
  set G : ℕ → LaurentPolynomial ℤ := fun i =>
    PowerSeries.coeff i (stateSum Burau.tUnit inv c 0 (B i)) with hG
  set L : ℕ → LaurentSeries ℚ := fun j => HahnSeries.ofPowerSeries ℤ ℚ
    (PowerSeries.mk fun i => ((PowerSeries.coeff j (expandAtOne (G i)) : ℤ) : ℚ)) with hL
  have hjet : ∀ j M i, PowerSeries.coeff i
      (PowerSeries.coeff j (swapVars (stateSum (qSer ℚ) inv c 0 M))) =
      ((PowerSeries.coeff j
        (expandAtOne (PowerSeries.coeff i (stateSum Burau.tUnit inv c 0 M))) : ℤ) : ℚ) := by
    intro j M i
    set f : LaurentPolynomial ℤ →+* PowerSeries ℚ :=
      (PowerSeries.map (Int.castRingHom ℚ)).comp expandAtOne with hf
    have hu : Units.map (f : LaurentPolynomial ℤ →* PowerSeries ℚ) Burau.tUnit = qSer ℚ := by
      apply Units.ext
      rw [Units.coe_map, val_qSer, MonoidHom.coe_coe, hf, RingHom.comp_apply, Burau.tUnit_val,
        expandAtOne_T_one, map_add, map_one, PowerSeries.map_X]
    rw [coeff_coeff_swapVars, ← hu, ← map_stateSum, PowerSeries.coeff_map, hf,
      RingHom.comp_apply, PowerSeries.coeff_map]
    rfl
  have hL0 : ∀ j, L j * expandAtZero (φ D₀) ^ (2 * j + 1) =
      ((ε : ℤ) : LaurentSeries ℚ) * expandAtZero (r j) := by
    intro j
    rw [← sub_eq_zero]
    apply HahnSeries.ext
    funext i
    set cc := expandAtZero (φ D₀) ^ (2 * j + 1) with hcc
    set D := (i - cc.order + 1).toNat + (i + 1).toNat with hD
    obtain ⟨M₀, hM₀⟩ := hr0 j D
    obtain ⟨E, hE⟩ := hM₀ (max M₀ ((Finset.range D).sup B)) (le_max_left _ _)
    rw [← hD₀', ← hcc] at hE
    set jet := PowerSeries.coeff j
      (swapVars (stateSum (qSer ℚ) inv c 0 (max M₀ ((Finset.range D).sup B)))) with hjetdef
    obtain ⟨E', hE'⟩ : (PowerSeries.X : PowerSeries ℚ) ^ D ∣
        (PowerSeries.mk fun i => ((PowerSeries.coeff j (expandAtOne (G i)) : ℤ) : ℚ)) - jet := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro a ha
      rw [map_sub, PowerSeries.coeff_mk, hjetdef, hjet, hG,
        hB a _ ((Finset.le_sup (Finset.mem_range.mpr ha)).trans (le_max_right _ _)), sub_self]
    have hsplit : L j * cc - ((ε : ℤ) : LaurentSeries ℚ) * expandAtZero (r j) =
        HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X ^ D * E) * 1 +
          HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X ^ D * E') * cc := by
      rw [← hE, ← hE', map_sub, hL]
      ring
    rw [hsplit, HahnSeries.coeff_add, coeff_ofPowerSeries_X_pow_mul_mul _ _ _
        (by rw [HahnSeries.order_one]; omega),
      coeff_ofPowerSeries_X_pow_mul_mul _ _ _ (by omega), add_zero]
    rfl
  -- the Laurent polynomials
  set g : ℤ → LaurentPolynomial ℤ := fun i =>
    if 0 ≤ i + k then ((ε : ℤ) : LaurentPolynomial ℤ) *
      (LaurentPolynomial.T k * G (i + k).toNat) else 0 with hg
  refine ⟨P, d, dinv, g, -k, hdinv, hd, hF, fun i hi => if_neg (by omega), fun n => ?_⟩
  refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
    ((ε : ℤ) : LaurentSeries ℚ) * (powCoeff k p.1 : LaurentSeries ℚ) *
      (HahnSeries.single (-k) (1 : ℚ) * L p.2), fun i => ?_, ?_⟩
  · have hcast : ∀ (a b : ℤ) (x : LaurentSeries ℚ),
        ((a : LaurentSeries ℚ) * (b : LaurentSeries ℚ) * x).coeff i =
          (a : ℚ) * (b : ℚ) * x.coeff i := by
      intro a b x
      rw [← map_intCast (HahnSeries.C : ℚ →+* LaurentSeries ℚ),
        ← map_intCast (HahnSeries.C : ℚ →+* LaurentSeries ℚ), ← map_mul,
        HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    rw [HahnSeries.coeff_sum]
    simp only [hcast, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, hL,
      PowerSeries.coeff_coe, PowerSeries.coeff_mk]
    by_cases hik : 0 ≤ i + k
    · have hT : expandAtOne (LaurentPolynomial.T k) =
          ((onePlusX ^ k : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
        rw [expandAtOne, LaurentPolynomial.eval₂_T]
      simp only [hg, if_pos hik, map_mul, map_intCast, hT, if_neg (not_lt.mpr hik)]
      rw [← map_intCast (PowerSeries.C : ℤ →+* PowerSeries ℤ), PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mul, Int.cast_id, Int.cast_mul, Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [powCoeff, show (i + k).natAbs = (i + k).toNat by omega, Int.cast_mul]
      ring
    · simp [hg, if_neg hik, if_pos (not_le.mp hik)]
  · have hρΔ : expandAtZero (φ (Burau.alexander (Braid.BraidGroup.mk (m + 1)
        (FreeGroup.mk w)))) = HahnSeries.single k (1 : ℚ) * expandAtZero (φ D₀) := by
      rw [hΔ, map_mul, map_mul, hφ, LaurentPolynomial.mapRingHom_intCast_T, expandAtZero_T]
    have hε : ((ε : ℤ) : LaurentSeries ℚ) * ((ε : ℤ) : LaurentSeries ℚ) = 1 := by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    have hpow : (HahnSeries.single k (1 : ℚ) : LaurentSeries ℚ) ^ (2 * n + 1) =
        HahnSeries.single ((2 * (n : ℤ) + 1) * k) 1 := by
      rw [HahnSeries.single_pow, one_pow]
      congr 1
    rw [hρΔ, hP, map_mul, hφ, LaurentPolynomial.mapRingHom_intCast_T, ← hφ, hRr, hrn,
      map_mul, map_sum, expandAtZero_T, mul_pow, hpow, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [map_mul, map_pow, map_intCast, expandAtZero_T]
    rw [show 2 * n + 1 = 2 * p.1 + (2 * p.2 + 1) by omega, pow_add]
    linear_combination ((ε : ℤ) : LaurentSeries ℚ) * (powCoeff k p.1 : LaurentSeries ℚ) *
        HahnSeries.single (-k) (1 : ℚ) * HahnSeries.single ((2 * (n : ℤ) + 1) * k) (1 : ℚ) *
        expandAtZero (φ D₀) ^ (2 * p.1) * hL0 p.2 +
      (powCoeff k p.1 : LaurentSeries ℚ) * HahnSeries.single (-k) (1 : ℚ) *
        HahnSeries.single ((2 * (n : ℤ) + 1) * k) (1 : ℚ) *
        expandAtZero (φ D₀) ^ (2 * p.1) * expandAtZero (r p.2) * hε

end HomogeneousBraid
