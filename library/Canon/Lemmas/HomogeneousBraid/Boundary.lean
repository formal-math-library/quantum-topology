/-
The boundary series of a homogeneous braid word.
-/
import Canon.Lemmas.HomogeneousBraid.LargeColour
import Canon.Lemmas.HomogeneousBraid.Recursion

/-!
# The two-variable series of a homogeneous word

Write `z = x ^ (1 / 2)` and `s = q ^ (1 / 2)`.  For a homogeneous word there are integer Laurent
polynomials `f k` in `q`, odd in `k`, whose expansions at `q = e ^ ħ` are the coefficients of
`z ^ k` in the difference of the expansions at `z = 0` and at `z = ∞` of
`(z - z⁻¹) P j / Δ ^ (2 * j + 1)`, and every recursion of the unnormalised coloured Jones
function at large colours kills `∑ f k z ^ k` coefficient by coefficient.

* `HomogeneousBraid.doubleExponents`, `HomogeneousBraid.doubleSeries`: the substitution `x = z ^ 2`.
* `HomogeneousBraid.halfColour`: the series `e ^ (θ / 2) - e ^ (-θ / 2)` of the unknot.
* `HomogeneousBraid.exists_expansion_at_zero`: the coefficients of the expansion at `z = 0`.
* `HomogeneousBraid.isLinked_mul_halfColour`, `HomogeneousBraid.sum_boundary_eq_zero`: a
  recursion at large colours passes to the series.
* `HomogeneousBraid.exists_boundary_series`: the series and its three properties.

Lemma-level file: no notion of the library is defined here.
-/

namespace HomogeneousBraid

open PowerSeries MelvinMorton

/-- The substitution `x = z ^ 2` in Laurent polynomials. -/
noncomputable def doubleExponents : LaurentPolynomial ℚ →+* LaurentPolynomial ℚ :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.isUnit_T 2).unit

/-- The substitution in a monomial. -/
theorem doubleExponents_C_mul_T (a : ℚ) (k : ℤ) :
    doubleExponents (LaurentPolynomial.C a * LaurentPolynomial.T k) =
      LaurentPolynomial.C a * LaurentPolynomial.T (2 * k) := by
  rw [doubleExponents, LaurentPolynomial.eval₂_C_mul_T]
  congr 1
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← LaurentPolynomial.T_add, mul_add,
      mul_one]
  | pred i ih =>
    have hinv : (((LaurentPolynomial.isUnit_T 2).unit⁻¹ : (LaurentPolynomial ℚ)ˣ) :
        LaurentPolynomial ℚ) = LaurentPolynomial.T (-2) := by
      apply Units.inv_eq_of_mul_eq_one_right
      rw [IsUnit.unit_spec, ← LaurentPolynomial.T_add]
      simp
    rw [zpow_sub_one, Units.val_mul, ih, hinv, ← LaurentPolynomial.T_add]
    congr 1
    ring

/-- The substitution `x = z ^ 2` in Laurent series. -/
noncomputable def doubleSeries : LaurentSeries ℚ →+* LaurentSeries ℚ :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (2 : ℤ))
    (fun a b h => by simpa using h) (fun a b => by simp)

/-- The coefficients of the even powers of `z`. -/
theorem coeff_doubleSeries_two_mul (S : LaurentSeries ℚ) (i : ℤ) :
    (doubleSeries S).coeff (2 * i) = S.coeff i :=
  HahnSeries.embDomain_coeff

/-- The odd powers of `z` do not occur. -/
theorem coeff_doubleSeries_of_odd (S : LaurentSeries ℚ) {k : ℤ} (hk : ¬Even k) :
    (doubleSeries S).coeff k = 0 := by
  apply HahnSeries.embDomain_notin_image_support
  rintro ⟨i, -, rfl⟩
  exact hk (even_two_mul i)

/-- The expansion at `z = e ^ (θ / 2)` after `x = z ^ 2` is that at `x = e ^ θ`. -/
theorem expandAtExp_doubleExponents (p : LaurentPolynomial ℚ) :
    expandAtExp (doubleExponents p) = expandColour p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T k a =>
    rw [doubleExponents_C_mul_T, expandAtExp_C_mul_T, expandColour_C_mul_T]
    congr 3
    push_cast
    ring

/-- The expansion at `z = 0` after `x = z ^ 2`. -/
theorem expandAtZero_doubleExponents (p : LaurentPolynomial ℚ) :
    expandAtZero (doubleExponents p) = doubleSeries (expandAtZero p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T k a =>
    rw [doubleExponents_C_mul_T, expandAtZero_C_mul_T, expandAtZero_C_mul_T]
    symm
    exact HahnSeries.embDomain_single

/-- The expansion at `q = e ^ ħ` of an integer Laurent polynomial in `q`. -/
theorem expandAtExp_doubleExponents_map (p : LaurentPolynomial ℤ) :
    expandAtExp (doubleExponents (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p)) =
      LaurentPolynomial.expSubstB p := by
  rw [expandAtExp_doubleExponents]
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T k a =>
    rw [LaurentPolynomial.expSubstB, LaurentPolynomial.expExpansion_C_mul_T_eq, mul_one, map_mul,
      map_mul, LaurentPolynomial.mapRingHom_intCast_T,
      eq_intCast (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) a, map_intCast, map_intCast]
    congr 1
    simpa using expandColour_C_mul_T 1 k

/-- The series `e ^ (θ / 2) - e ^ (-θ / 2)`. -/
noncomputable def halfColour : PowerSeries ℚ :=
  expandAtExp (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))

/-- The value of `halfColour` at `θ = n ħ`. -/
theorem rescale_halfColour (n : ℚ) :
    rescale n halfColour = ((expUnitB (n / 2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) -
      ((expUnitB (-(n / 2)) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  have h : ∀ k : ℤ, expandAtExp (LaurentPolynomial.T k) =
      ((expUnitB (k / 2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := fun k => by
    have h1 := expandAtExp_C_mul_T 1 k
    rwa [map_one, one_mul, map_one, one_mul] at h1
  rw [halfColour, map_sub, map_sub, h, h, coe_expUnit, coe_expUnit, coe_expUnit, coe_expUnit,
    rescale_rescale, rescale_rescale]
  congr 3 <;> push_cast <;> ring_nf

/-- A series with even coefficients takes the same value at the colours `n` and `-n`. -/
theorem evalColour_neg_of_even {W : PowerSeries (PowerSeries ℚ)}
    (hW : ∀ j, rescale (-1) (coeff j W) = coeff j W) (n : ℚ) :
    evalColour (-n) W = evalColour n W := by
  ext k
  rw [coeff_evalColour, coeff_evalColour]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg (coeff (k - j)) (hW j)
  rw [coeff_rescale] at h
  rw [neg_eq_neg_one_mul, mul_pow, mul_comm ((-1 : ℚ) ^ (k - j)), mul_assoc, h]

/-- The unnormalised series is odd in the colour. -/
theorem evalColour_neg_mul_halfColour {W : PowerSeries (PowerSeries ℚ)}
    (hW : ∀ j, rescale (-1) (coeff j W) = coeff j W) (n : ℚ) :
    evalColour (-n) (W * C halfColour) = -evalColour n (W * C halfColour) := by
  rw [map_mul, map_mul, evalColour_neg_of_even hW, evalColour_C, evalColour_C,
    rescale_halfColour, rescale_halfColour, neg_div, neg_neg]
  ring

/-- **The expansion at `z = 0`.**  Integer Laurent polynomials `h k` in `q`, zero for small `k`
and for even `k`, whose expansions at `q = e ^ ħ` are the coefficients of the expansion at `z = 0`
of `(z - z⁻¹) P j / Δ ^ (2 * j + 1)`. -/
theorem exists_expansion_at_zero {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (hw : (Braid.strandPerm w).IsCycleOn Set.univ) (sgn : Fin m → Bool)
    (hsgn : ∀ x ∈ w, x.2 = sgn x.1) (huse : ∀ i : Fin m, ∃ b, (i, b) ∈ w) (ε : ℤˣ)
    (hnum : HasCommonNumerators (invertedOfSigns sgn)
      (w.reverse.map ColoredJones.toCrossing) 0 ε) :
    ∃ (P : ℕ → LaurentPolynomial ℚ) (W : PowerSeries (PowerSeries ℚ))
      (h : ℤ → LaurentPolynomial ℤ) (b : ℤ),
      P 0 = 1 ∧ (∀ j, LaurentPolynomial.invert (P j) = P j) ∧
      (∀ j, coeff j W * expandColour (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
        (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)))) ^ (2 * j + 1) =
          expandColour (P j)) ∧
      (∀ j, rescale (-1) (coeff j W) = coeff j W) ∧
      (∀ N : ℕ, 1 ≤ N →
        rescale (-1 / 4 : ℚ) (LaurentPolynomial.expSubstB (ColoredJones.normalized N (m + 1) w)) =
          evalColour N W) ∧
      (∀ k, Even k → h k = 0) ∧ (∀ k, k < b → h k = 0) ∧
      doubleExponents (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
        (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)))) ≠ 0 ∧
      ∀ j, ∃ S : LaurentSeries ℚ,
        S * expandAtZero (doubleExponents (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
            (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w))))) ^ (2 * j + 1) =
          expandAtZero ((LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) *
            doubleExponents (P j)) ∧
        ∀ k, S.coeff k = coeff j (LaurentPolynomial.expSubstB (h k)) := by
  obtain ⟨P, W, g, b, hP0, hPinv, hW, hWeven, hJ, hg0, hS⟩ :=
    exists_largeColour_expansion w hw sgn hsgn huse ε hnum
  set φ : LaurentPolynomial ℤ →+* LaurentPolynomial ℚ :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
  set Δ := φ (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w))) with hΔ
  choose S hS1 hS2 using hS
  -- the coefficients of the expansion at `z = 0`
  set gd : ℤ → LaurentPolynomial ℤ := fun k => if Even k then g (k / 2) else 0 with hgd
  set h : ℤ → LaurentPolynomial ℤ := fun k => gd (k - 1) - gd (k + 1) with hh
  set S' : ℕ → LaurentSeries ℚ := fun j =>
    expandAtZero (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * doubleSeries (S j) with hS'
  have hd : ∀ j k, (doubleSeries (S j)).coeff k =
      coeff j (LaurentPolynomial.expSubstB (gd k)) := by
    intro j k
    by_cases hk : Even k
    · obtain ⟨i, rfl⟩ := hk
      rw [show i + i = 2 * i by ring, coeff_doubleSeries_two_mul, hS1, hgd]
      simp
    · rw [coeff_doubleSeries_of_odd _ hk]
      simp [hgd, hk]
  have hcoef : ∀ j k, (S' j).coeff k = coeff j (LaurentPolynomial.expSubstB (h k)) := by
    intro j k
    simp only [hS']
    rw [map_sub, sub_mul, HahnSeries.coeff_sub, expandAtZero_T, expandAtZero_T,
      HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul, one_mul, hd, hd, hh,
      map_sub, map_sub, sub_neg_eq_add]
  have hΔ0 : doubleExponents Δ ≠ 0 := by
    intro h0
    have h1 := hW 0
    rw [hP0, map_one, ← expandAtExp_doubleExponents, h0, map_zero, mul_zero, zero_add, pow_one,
      mul_zero] at h1
    exact zero_ne_one h1
  have hS'eq : ∀ j, S' j * expandAtZero (doubleExponents Δ) ^ (2 * j + 1) =
      expandAtZero ((LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) *
        doubleExponents (P j)) := by
    intro j
    rw [hS', map_mul, expandAtZero_doubleExponents, expandAtZero_doubleExponents, mul_assoc,
      ← map_pow doubleSeries, ← map_mul doubleSeries, hS2]
  refine ⟨P, W, h, 2 * b - 1, hP0, hPinv, hW, hWeven, hJ, fun k hk => ?_, fun k hk => ?_, hΔ0,
    fun j => ⟨S' j, hS'eq j, hcoef j⟩⟩
  · simp [hh, hgd, Int.not_odd_iff_even.mpr hk, parity_simps]
  · have h1 : ∀ l, l < 2 * b → gd l = 0 := fun l hl => by
      simp only [hgd]
      split_ifs with he
      · exact hg0 _ (by omega)
      · rfl
    simp only [hh, h1 (k - 1) (by omega), h1 (k + 1) (by omega), sub_self]

/-- The unnormalised coefficient is linked to the expansion at `z = 0` of
`(z - z⁻¹) P j / Δ ^ (2 * j + 1)`. -/
theorem isLinked_mul_halfColour {Δ : LaurentPolynomial ℚ} {P : ℕ → LaurentPolynomial ℚ}
    {W : PowerSeries (PowerSeries ℚ)}
    (hW : ∀ j, coeff j W * expandColour Δ ^ (2 * j + 1) = expandColour (P j)) {j : ℕ}
    {S : LaurentSeries ℚ} (hS : S * expandAtZero (doubleExponents Δ) ^ (2 * j + 1) =
      expandAtZero ((LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * doubleExponents (P j))) :
    IsLinked (doubleExponents Δ) (coeff j (W * PowerSeries.C halfColour)) S := by
  refine ⟨(LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * doubleExponents (P j),
    2 * j + 1, ?_, hS⟩
  rw [coeff_mul_C, map_mul, expandAtExp_doubleExponents, expandAtExp_doubleExponents, ← hW j,
    halfColour]
  ring

/-- **A recursion at large colours kills the boundary series.**  If the expansions at `z = 0` of
`(z - z⁻¹) P j / Δ ^ (2 * j + 1)` come from `h k`, an operator that kills the unnormalised series
at all but finitely many colours kills `∑ (h k - h (-k)) z ^ k` coefficient by coefficient. -/
theorem sum_boundary_eq_zero {Δ : LaurentPolynomial ℚ} {P : ℕ → LaurentPolynomial ℚ}
    {W : PowerSeries (PowerSeries ℚ)} {h : ℤ → LaurentPolynomial ℤ}
    (hΔ : doubleExponents Δ ≠ 0)
    (hW : ∀ j, coeff j W * expandColour Δ ^ (2 * j + 1) = expandColour (P j))
    (hWeven : ∀ j, rescale (-1) (coeff j W) = coeff j W) (S : ℕ → LaurentSeries ℚ)
    (hS : ∀ j, S j * expandAtZero (doubleExponents Δ) ^ (2 * j + 1) =
      expandAtZero ((LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * doubleExponents (P j)))
    (hcoef : ∀ j k, (S j).coeff k = coeff j (LaurentPolynomial.expSubstB (h k)))
    (A : Finset (ℤ × ℤ × ℤ)) (c : ℤ × ℤ × ℤ → ℚ) (N₀ : ℕ)
    (hA : ∀ n : ℤ, N₀ ≤ n.natAbs → ∑ a ∈ A, PowerSeries.C (c a) *
      ((expUnitB ((a.2.1 : ℚ) * n + (a.2.2 : ℚ) / 2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
        evalColour ((n : ℚ) + a.1) (W * PowerSeries.C halfColour) = 0) (i : ℤ) :
    ∑ a ∈ A, LaurentPolynomial.C (c a) *
      LaurentPolynomial.T (a.2.2 + a.1 * (i - 2 * a.2.1)) *
        doubleExponents (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
          (h (i - 2 * a.2.1) - h (-(i - 2 * a.2.1)))) = 0 := by
  set φ : LaurentPolynomial ℤ →+* LaurentPolynomial ℚ :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
  -- a recursion kills the expansion at zero
  have hrec : ∀ (k l e : ℤ × ℤ × ℤ → ℤ),
      (∀ n : ℕ, N₀ ≤ n → ∑ a ∈ A, PowerSeries.C (c a) *
        ((expUnitB ((l a : ℚ) * n + (e a : ℚ) / 2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
          evalColour ((n : ℚ) + k a) (W * PowerSeries.C halfColour) = 0) →
      ∀ i, ∑ a ∈ A, LaurentPolynomial.C (c a) *
        LaurentPolynomial.T (e a + k a * (i - 2 * l a)) *
          doubleExponents (φ (h (i - 2 * l a))) = 0 := by
    intro k l e hA i
    exact sum_shifted_eq_zero A c k l e hΔ _ S (fun i => doubleExponents (φ (h i)))
      (fun j => isLinked_mul_halfColour hW (hS j))
      (fun j i => by rw [hcoef, expandAtExp_doubleExponents_map])
      (applyOperator_eq_zero A c k l e _ hA) i
  have h1 := hrec (fun a => a.1) (fun a => a.2.1) (fun a => a.2.2)
    (fun n hn => by simpa using hA n (by simpa using hn)) i
  have h2 := hrec (fun a => -a.1) (fun a => -a.2.1) (fun a => a.2.2)
    (fun n hn => by
      rw [← neg_eq_zero, ← hA (-(n : ℤ)) (by simpa using hn), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show ((n : ℚ) + ((-a.1 : ℤ) : ℚ)) = -(((-(n : ℤ) : ℤ) : ℚ) + a.1) by push_cast; ring,
        evalColour_neg_mul_halfColour hWeven]
      push_cast
      ring_nf) (-i)
  rw [Finset.sum_congr rfl fun a _ => show _ = LaurentPolynomial.C (c a) *
      LaurentPolynomial.T (a.2.2 + a.1 * (i - 2 * a.2.1)) *
        doubleExponents (φ (h (i - 2 * a.2.1))) - LaurentPolynomial.C (c a) *
      LaurentPolynomial.T (a.2.2 + a.1 * (i - 2 * a.2.1)) *
        doubleExponents (φ (h (-(i - 2 * a.2.1)))) by rw [map_sub, map_sub, mul_sub],
    Finset.sum_sub_distrib, h1, zero_sub, neg_eq_zero]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h2
  rw [show -i - 2 * -a.2.1 = -(i - 2 * a.2.1) by ring]
  congr 3
  ring

/-- **The two-variable series of a homogeneous word.**  The Laurent polynomials `f k` in `q` are
odd in `k`, zero for even `k`; their expansions are the coefficients of the difference of the two
expansions of `(z - z⁻¹) P j / Δ ^ (2 * j + 1)`; and an operator
`∑ c (a) x ^ a.2.1 s ^ a.2.2 y ^ a.1` that kills the unnormalised function at all but finitely
many colours kills `∑ f k z ^ k`. -/
theorem exists_boundary_series {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (hw : (Braid.strandPerm w).IsCycleOn Set.univ) (sgn : Fin m → Bool)
    (hsgn : ∀ x ∈ w, x.2 = sgn x.1) (huse : ∀ i : Fin m, ∃ b, (i, b) ∈ w) (ε : ℤˣ)
    (hnum : HasCommonNumerators (invertedOfSigns sgn)
      (w.reverse.map ColoredJones.toCrossing) 0 ε) :
    ∃ (P : ℕ → LaurentPolynomial ℚ) (W : PowerSeries (PowerSeries ℚ))
      (f : ℤ → LaurentPolynomial ℤ),
      P 0 = 1 ∧ (∀ j, LaurentPolynomial.invert (P j) = P j) ∧
      (∀ j, coeff j W * expandColour (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
        (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)))) ^ (2 * j + 1) =
          expandColour (P j)) ∧
      (∀ j, rescale (-1) (coeff j W) = coeff j W) ∧
      (∀ N : ℕ, 1 ≤ N →
        rescale (-1 / 4 : ℚ) (LaurentPolynomial.expSubstB (ColoredJones.normalized N (m + 1) w)) =
          evalColour N W) ∧
      (∀ k, f (-k) = -f k) ∧ (∀ k, Even k → f k = 0) ∧
      (∀ j, ∃ S : LaurentSeries ℚ,
        S * expandAtZero (doubleExponents (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
            (Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w))))) ^ (2 * j + 1) =
          expandAtZero ((LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) *
            doubleExponents (P j)) ∧
        ∀ k, coeff j (LaurentPolynomial.expSubstB (f k)) = S.coeff k - S.coeff (-k)) ∧
      ∀ (A : Finset (ℤ × ℤ × ℤ)) (c : ℤ × ℤ × ℤ → ℚ) (N₀ : ℕ),
        (∀ n : ℤ, N₀ ≤ n.natAbs → ∑ a ∈ A, PowerSeries.C (c a) *
          ((expUnitB ((a.2.1 : ℚ) * n + (a.2.2 : ℚ) / 2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
            evalColour ((n : ℚ) + a.1) (W * PowerSeries.C halfColour) = 0) →
        ∀ i, ∑ a ∈ A, LaurentPolynomial.C (c a) *
          LaurentPolynomial.T (a.2.2 + a.1 * (i - 2 * a.2.1)) *
            doubleExponents (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
              (f (i - 2 * a.2.1))) = 0 := by
  obtain ⟨P, W, h, b, hP0, hPinv, hW, hWeven, hJ, hheven, -, hΔ0, hS⟩ :=
    exists_expansion_at_zero w hw sgn hsgn huse ε hnum
  choose S hSeq hcoef using hS
  refine ⟨P, W, fun k => h k - h (-k), hP0, hPinv, hW, hWeven, hJ, fun k => by simp,
    fun k hk => ?_, fun j => ⟨S j, hSeq j, fun k => ?_⟩,
    sum_boundary_eq_zero hΔ0 hW hWeven S hSeq hcoef⟩
  · simp [hheven k hk, hheven (-k) hk.neg]
  · rw [map_sub, map_sub, hcoef, hcoef]

end HomogeneousBraid
