/-
The two-variable series of a torus knot.
-/
import Canon.Lemmas.Braid.PositiveSubmonoid
import Canon.Lemmas.Braid.Torus
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.ColoredJones.TorusBraid
import Canon.Lemmas.GukovManolescu.BraidKnot
import Canon.Lemmas.GukovManolescu.LaurentSeries
import Canon.Lemmas.HomogeneousBraid.HalfVariable
import Canon.Lemmas.HomogeneousBraid.Jets

/-!
# The two-variable series of a torus knot

For coprime `a, b ≥ 2` let `ε m` be the periodic sign modulo `2ab`, `1` at `ab ± (a - b)` and `-1`
at `ab ± (a + b)`.  The series of the torus knot `T(a, b)` has the coefficients
`f m = ε m q ^ ((m² + a² b² - a² - b²) / (4ab))`.

By the formula of Rosso–Jones and Morton the unnormalised coloured Jones function satisfies an
inhomogeneous recursion with two terms on the left and four monomials on the right; so do the
coefficients of the expansion at `z = 0` of the series of its large colours, and with these the
recursion has one solution that vanishes for small `m`.

* `GukovManolescu.torusSign`, `GukovManolescu.torusCoeff`: the sign and the coefficient.
* `GukovManolescu.torusCoeff_isSeries`: integrality, boundary value and annihilation.

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold LaurentPolynomial

open LaurentPolynomial HomogeneousBraid

namespace GukovManolescu

/-- The sign of the torus knot `T(a, b)`, periodic modulo `2ab`. -/
def torusSign (a b : ℕ) (m : ℤ) : ℤ :=
  if (2 * a * b : ℤ) ∣ m - (a * b + a - b) ∨ (2 * a * b : ℤ) ∣ m - (a * b - a + b) then 1
  else if (2 * a * b : ℤ) ∣ m - (a * b + a + b) ∨ (2 * a * b : ℤ) ∣ m - (a * b - a - b) then -1
  else 0

/-- The coefficient at `x ^ (m / 2)` of the series of `T(a, b)`. -/
noncomputable def torusCoeff (a b : ℕ) (m : ℤ) : HahnSeries ℚ ℚ :=
  HahnSeries.single
    (((m : ℚ) ^ 2 + ((a : ℚ) * b) ^ 2 - (a : ℚ) ^ 2 - (b : ℚ) ^ 2) / (4 * a * b))
    (torusSign a b m : ℚ)

/-- The monomial at `z ^ i` of the expansion at `z = 0`, in `s = q ^ (1 / 2)`. -/
noncomputable def torusMonomial (a b : ℕ) (i : ℤ) : ℚ[T;T⁻¹] :=
  if 0 < i then
    C (torusSign a b i : ℚ) * T ((i ^ 2 + ((a : ℤ) * b) ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b))
  else 0

/-- The residue `ab ± a ± b` of a pair of signs. -/
def torusResidue (a b : ℕ) (x : Bool × Bool) : ℤ :=
  a * b + (if x.1 then (a : ℤ) else -a) + if x.2 then (b : ℤ) else -b

/-- The sign of the monomial of a pair of signs. -/
def pairSign (x : Bool × Bool) : ℤ :=
  if x.1 = x.2 then 1 else -1

/-- The series `e ^ (c ħ)`. -/
private noncomputable abbrev expSeries (c : ℚ) : PowerSeries ℚ :=
  ((PowerSeries.expUnitB c : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)

/-- Exponential series multiply by adding their exponents. -/
private theorem exp_mul_exp {x y z : ℚ} (h : x + y = z) :
    expSeries x * expSeries y = expSeries z := by
  rw [expSeries, expSeries, expSeries, ← Units.val_mul, ← PowerSeries.expUnit_add, h]

/-- The exponential series of zero is one. -/
private theorem exp_zero_eq_one : expSeries 0 = 1 := by
  have h := PowerSeries.expUnit_add (0 : ℚ) 0
  rw [add_zero, left_eq_mul] at h
  rw [expSeries, h, Units.val_one]

/-- The coloured Jones function of a torus braid, turned to `q = e ^ ħ`. -/
theorem exp_mul_expHalfSub_mul_unnormalized (a b N : ℕ) (ha : 2 ≤ a) (hab : Nat.Coprime a b)
    (w : List (Fin (a - 1) × Bool))
    (hw : Braid.BraidGroup.mk a (FreeGroup.mk w) = Braid.torusBraid a b) :
    (expSeries ((a * b * ((N : ℚ) ^ 2 - 1)) / 4)) * (MelvinMorton.expHalfSub *
        expExpansion (1 / 4) (invert (ColoredJones.unnormalized N a w))) =
      ∑ i ∈ Finset.range N, (fun j : ℚ =>
        (expSeries (a * b * j ^ 2 / 4 + (a + b) * j / 2 + 1 / 2)) -
          (expSeries (a * b * j ^ 2 / 4 + ((b : ℚ) - a) * j / 2 - 1 / 2)))
        (2 * (i : ℚ) - ((N : ℚ) - 1)) := by
  rw [ColoredJones.unnormalized_torusBraid N a ha b (Nat.isCoprime_iff_coprime.2 hab) w hw,
    map_mul, map_mul, invert_T, expExpansion_T_eq_expUnit, map_sum, map_sum, ← mul_assoc,
    ← mul_assoc, mul_right_comm ((expSeries _)), exp_mul_exp (z := 0) (by push_cast; ring),
    exp_zero_eq_one, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, invert_T, expExpansion_T_eq_expUnit, ColoredJones.invert_qInt,
    mul_left_comm, MelvinMorton.expHalfSub_mul_expExpansion_qInt, ← halfColour_eq_expHalfSub,
    rescale_halfColour, mul_sub]
  congr 1 <;> exact exp_mul_exp (by push_cast; ring)

/-- **The recursion of the torus knot.** -/
theorem torus_recursion (a b : ℕ) (ha : 2 ≤ a) (hab : Nat.Coprime a b)
    (w : List (Fin (a - 1) × Bool))
    (hw : Braid.BraidGroup.mk a (FreeGroup.mk w) = Braid.torusBraid a b) (D : ℕ → PowerSeries ℚ)
    (hD : ∀ N, 1 ≤ N → D N = MelvinMorton.expHalfSub *
      expExpansion (1 / 4) (invert (ColoredJones.unnormalized N a w))) (M : ℕ) :
    (expSeries (a * b * ((M : ℚ) + 2))) * D (M + 3) - D (M + 1) =
      ∑ x : Bool × Bool, PowerSeries.C (pairSign x : ℚ) *
        (expSeries ((torusResidue a b x : ℚ) / 2 * ((M : ℚ) + 2) + (pairSign x : ℚ) / 2)) := by
  set n : ℚ := (M : ℚ) + 2 with hn
  set τ : ℚ → PowerSeries ℚ := fun j => (expSeries (a * b * j ^ 2 / 4 + (a + b) * j / 2 + 1 / 2)) -
    (expSeries (a * b * j ^ 2 / 4 + ((b : ℚ) - a) * j / 2 - 1 / 2)) with hτ
  have hG : ∀ N : ℕ, 1 ≤ N → (expSeries ((a * b * ((N : ℚ) ^ 2 - 1)) / 4)) * D N =
      ∑ i ∈ Finset.range N, τ (2 * (i : ℚ) - ((N : ℚ) - 1)) := fun N hN => by
    rw [hD N hN]
    exact exp_mul_expHalfSub_mul_unnormalized a b N ha hab w hw
  have hsum : ∑ i ∈ Finset.range (M + 3), τ (2 * (i : ℚ) - (((M + 3 : ℕ) : ℚ) - 1)) =
      τ (-n) + τ n + ∑ i ∈ Finset.range (M + 1), τ (2 * (i : ℚ) - (((M + 1 : ℕ) : ℚ) - 1)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have e : ∀ i ∈ Finset.range (M + 1), τ (2 * ((i + 1 : ℕ) : ℚ) - (((M + 3 : ℕ) : ℚ) - 1)) =
        τ (2 * (i : ℚ) - (((M + 1 : ℕ) : ℚ) - 1)) := fun i _ => by
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl e,
      show 2 * ((0 : ℕ) : ℚ) - (((M + 3 : ℕ) : ℚ) - 1) = -n by rw [hn]; push_cast; ring,
      show 2 * ((M + 2 : ℕ) : ℚ) - (((M + 3 : ℕ) : ℚ) - 1) = n by rw [hn]; push_cast; ring]
    ring
  have h3 := hG (M + 3) (by omega)
  rw [hsum, ← hG (M + 1) (by omega)] at h3
  -- multiply by the factor of the colour `M + 1`, inverted
  have h4 := congrArg ((expSeries (-(a * b * (((M + 1 : ℕ) : ℚ) ^ 2 - 1) / 4))) * ·) h3
  have k₁ : (expSeries (-(a * b * (((M + 1 : ℕ) : ℚ) ^ 2 - 1) / 4))) *
      (expSeries (a * b * (((M + 3 : ℕ) : ℚ) ^ 2 - 1) / 4)) = (expSeries (a * b * n)) := by
    refine exp_mul_exp ?_
    rw [hn]
    push_cast
    ring
  have k₀ : (expSeries (-(a * b * (((M + 1 : ℕ) : ℚ) ^ 2 - 1) / 4))) *
      (expSeries (a * b * (((M + 1 : ℕ) : ℚ) ^ 2 - 1) / 4)) = 1 := by
    rw [exp_mul_exp (z := 0) (by ring), exp_zero_eq_one]
  have h5 : (expSeries (a * b * n)) * D (M + 3) - D (M + 1) =
      (expSeries (-(a * b * (((M + 1 : ℕ) : ℚ) ^ 2 - 1) / 4))) * (τ (-n) + τ n) := by
    linear_combination h4 - D (M + 3) * k₁ + D (M + 1) * k₀
  rw [h5]
  simp only [hτ, mul_add, mul_sub]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, torusResidue, pairSign, if_true,
    Bool.false_eq_true, if_false, Bool.true_eq_false, Int.cast_one, Int.cast_neg, map_one,
    map_neg, one_mul, neg_one_mul]
  have k : ∀ {x y z : ℚ}, x + y = z → expSeries x * expSeries y = expSeries z :=
    fun h => exp_mul_exp h
  rw [k (z := ((a : ℚ) * b - a - b) / 2 * n + 1 / 2) (by rw [hn]; push_cast; ring),
    k (z := ((a : ℚ) * b + a - b) / 2 * n + -1 / 2) (by rw [hn]; push_cast; ring),
    k (z := ((a : ℚ) * b + a + b) / 2 * n + 1 / 2) (by rw [hn]; push_cast; ring),
    k (z := ((a : ℚ) * b - a + b) / 2 * n + -1 / 2) (by rw [hn]; push_cast; ring)]
  push_cast
  ring_nf

/-- A multiple of the period does not change the sign. -/
theorem torusSign_sub_period (a b : ℕ) (i : ℤ) :
    torusSign a b (i - 2 * a * b) = torusSign a b i := by
  have h : ∀ c : ℤ, ((2 * a * b : ℤ) ∣ i - 2 * a * b - c) ↔ (2 * a * b : ℤ) ∣ i - c := fun c => by
    rw [show i - 2 * (a : ℤ) * b - c = i - c - 2 * a * b by ring, dvd_sub_self_right]
  simp only [torusSign, h]

/-- Where the sign is not zero the exponent is an integer. -/
theorem two_mul_mul_dvd_sq_of_torusSign_ne_zero {a b : ℕ} {i : ℤ} (h : torusSign a b i ≠ 0) :
    (2 * a * b : ℤ) ∣ i ^ 2 + ((a : ℤ) * b) ^ 2 - a ^ 2 - b ^ 2 := by
  have key : ∀ α β : ℤ, α * α = 1 → β * β = 1 →
      (2 * a * b : ℤ) ∣ i - (a * b + α * a + β * b) →
      (2 * a * b : ℤ) ∣ i ^ 2 + ((a : ℤ) * b) ^ 2 - a ^ 2 - b ^ 2 := by
    rintro α β hα hβ ⟨t, ht⟩
    refine ⟨2 * a * b * t ^ 2 + 2 * t * (a * b + α * a + β * b) + a * b + α * a + β * b + α * β, ?_⟩
    rw [show i = 2 * a * b * t + (a * b + α * a + β * b) by linarith]
    linear_combination (a : ℤ) ^ 2 * hα + (b : ℤ) ^ 2 * hβ
  unfold torusSign at h
  split_ifs at h with h1 h2
  · rcases h1 with h1 | h1
    · exact key 1 (-1) rfl rfl (by simpa [← sub_eq_add_neg] using h1)
    · exact key (-1) 1 rfl rfl (by simpa [← sub_eq_add_neg] using h1)
  · rcases h2 with h2 | h2
    · exact key 1 1 rfl rfl (by simpa using h2)
    · exact key (-1) (-1) rfl rfl (by simpa [← sub_eq_add_neg] using h2)
  · exact absurd rfl h

/-- **The monomials solve the recursion.** -/
theorem torusMonomial_recursion {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : Nat.Coprime a b)
    (i : ℤ) :
    T (i - 2 * a * b) * torusMonomial a b (i - 2 * a * b) - T (-i) * torusMonomial a b i =
      ∑ x : Bool × Bool, if i = torusResidue a b x
        then C (pairSign x : ℚ) * T (pairSign x) else 0 := by
  have hne : a ≠ b := fun h => by
    subst h
    rw [Nat.coprime_self] at hab
    omega
  have hlt : (a : ℤ) + b < a * b := by
    rcases Nat.lt_or_gt_of_ne hne with h | h <;>
      · have : a + b < a * b := by nlinarith
        exact_mod_cast this
  have haz : (2 : ℤ) ≤ a := by exact_mod_cast ha
  have hbz : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have hzero : ∀ j : ℤ, ¬(0 < j ∧ j ≤ 2 * a * b) →
      (∑ x : Bool × Bool, if j = torusResidue a b x
        then C (pairSign x : ℚ) * T (pairSign x) else (0 : ℚ[T;T⁻¹])) = 0 := fun j hj => by
    refine Finset.sum_eq_zero fun x _ => if_neg fun he => hj ?_
    obtain ⟨x₁, x₂⟩ := x
    cases x₁ <;> cases x₂ <;> simp [torusResidue] at he <;> constructor <;> linarith
  by_cases hi : 0 < i
  swap
  · rw [torusMonomial, torusMonomial, if_neg (by nlinarith), if_neg hi, hzero i (fun h => hi h.1)]
    simp
  by_cases hi' : i ≤ 2 * a * b
  · rw [torusMonomial, if_neg (show ¬0 < i - 2 * (a : ℤ) * b by linarith), mul_zero, zero_sub,
      torusMonomial, if_pos hi, torusSign]
    have hres : ∀ c : ℤ, 0 < c → c < 2 * a * b → ((2 * a * b : ℤ) ∣ i - c ↔ i = c) := by
      refine fun c h1 h2 => ⟨fun h => ?_, fun h => by simp [h]⟩
      have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by linarith, by linarith⟩)
      linarith
    simp only [hres _ (show 0 < (a : ℤ) * b + a - b by linarith) (by linarith),
      hres _ (show 0 < (a : ℤ) * b - a + b by linarith) (by linarith),
      hres _ (show 0 < (a : ℤ) * b + a + b by linarith) (by linarith),
      hres _ (show 0 < (a : ℤ) * b - a - b by linarith) (by linarith),
      Fintype.sum_prod_type, Fintype.sum_bool, torusResidue, pairSign, if_true,
      Bool.false_eq_true, if_false, Bool.true_eq_false, ← sub_eq_add_neg]
    have hval : ∀ α β : ℤ, α * α = 1 → β * β = 1 → i = a * b + α * a + β * b →
        (i ^ 2 + ((a : ℤ) * b) ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b) = i + α * β := by
      intro α β hα hβ he
      have e : i ^ 2 + ((a : ℤ) * b) ^ 2 - a ^ 2 - b ^ 2 = (i + α * β) * (2 * a * b) := by
        subst he
        linear_combination (a : ℤ) ^ 2 * hα + (b : ℤ) ^ 2 * hβ
      rw [e, Int.mul_ediv_cancel _ (by nlinarith)]
    have hT : ∀ (c : ℚ) (u : ℤ), -(T (-i) * (C c * T (i + u))) = C (-c) * T u := fun c u => by
      rw [mul_left_comm, ← T_add, map_neg, neg_mul]
      congr 3
      ring
    have habne : (a : ℤ) ≠ b := by exact_mod_cast hne
    by_cases h : i = a * b + a - b ∨ i = a * b - a + b ∨ i = a * b + a + b ∨ i = a * b - a - b
    · rcases h with h | h | h | h
      on_goal 1 => rw [hval 1 (-1) rfl rfl (by linarith), hT]
      on_goal 2 => rw [hval (-1) 1 rfl rfl (by linarith), hT]
      on_goal 3 => rw [hval 1 1 rfl rfl (by linarith), hT]
      on_goal 4 => rw [hval (-1) (-1) rfl rfl (by linarith), hT]
      all_goals
        split_ifs <;> first | (exfalso; omega) | simp
    simp only [not_or] at h
    simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
  · rw [torusMonomial, if_pos (show 0 < i - 2 * (a : ℤ) * b by linarith), torusMonomial, if_pos hi,
      torusSign_sub_period, hzero i (fun h => hi' h.2), sub_eq_zero, mul_left_comm, ← T_add,
      mul_left_comm, ← T_add]
    congr 2
    have e : (i - 2 * (a : ℤ) * b) ^ 2 + ((a : ℤ) * b) ^ 2 - a ^ 2 - b ^ 2 =
        i ^ 2 + ((a : ℤ) * b) ^ 2 - a ^ 2 - b ^ 2 + 2 * a * b * (2 * a * b - 2 * i) := by ring
    rw [e, Int.add_mul_ediv_left _ _ (by nlinarith)]
    ring

/-- The series in `s` of the monomial is the coefficient. -/
theorem halfPowerSeries_torusMonomial {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {i : ℤ} (hi : 0 < i) :
    halfPowerSeries (torusMonomial a b i) = torusCoeff a b i := by
  rw [torusMonomial, if_pos hi, halfPowerSeries_C_mul_T, torusCoeff]
  rcases eq_or_ne (torusSign a b i) 0 with h | h
  · simp [h]
  obtain ⟨k, hk⟩ := two_mul_mul_dvd_sq_of_torusSign_ne_zero h
  have hne : (2 * a * b : ℤ) ≠ 0 := by positivity
  have hq : (i : ℚ) ^ 2 + ((a : ℚ) * b) ^ 2 - (a : ℚ) ^ 2 - (b : ℚ) ^ 2 = 2 * a * b * k := by
    exact_mod_cast hk
  rw [hk, Int.mul_ediv_cancel_left _ hne, hq]
  congr 2
  field_simp
  ring

/-- Coefficients of the expansion at `z = 0` that satisfy the recursion of the torus knot and
vanish for small indices are the monomials. -/
theorem eq_torusMonomial {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : Nat.Coprime a b)
    (H : ℤ → ℚ[T;T⁻¹]) (b₀ : ℤ) (hH0 : ∀ i, i < b₀ → H i = 0)
    (hrec : ∀ i, T (i - 2 * a * b) * H (i - 2 * a * b) - T (-i) * H i =
      ∑ x : Bool × Bool, if i = torusResidue a b x
        then C (pairSign x : ℚ) * T (pairSign x) else 0) (i : ℤ) :
    H i = torusMonomial a b i := by
  have hpos : (1 : ℤ) ≤ 2 * a * b := by
    have : (1 : ℕ) ≤ 2 * a * b := by nlinarith
    exact_mod_cast this
  suffices ∀ (n : ℕ) (i : ℤ), i < min b₀ 1 + n → H i = torusMonomial a b i from
    this ((i - min b₀ 1).toNat + 1) i (by omega)
  intro n
  induction n with
  | zero =>
    intro i hi
    rw [hH0 i (by omega), torusMonomial, if_neg (by omega)]
  | succ n ih =>
    intro i hi
    have h := (hrec i).trans (torusMonomial_recursion ha hb hab i).symm
    rw [ih (i - 2 * a * b) (by omega)] at h
    exact (isUnit_T (-i)).mul_left_cancel (sub_right_injective h)

/-- **The series of a torus knot.**  For coprime `a, b ≥ 2` and a knot in the sphere that closes
the torus braid, the coefficients `torusCoeff a b m` lie in `ℤ((q))`, their series has the
balanced expansion as boundary value, and the recurrence polynomials kill it. -/
theorem torusCoeff_isSeries {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : Nat.Coprime a b)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK₀ : Braid.IsClosure (Braid.torusBraid a b) K₀) (hK : K₀.toSphere.IsotopicB K)
    (t : ℚ[T;T⁻¹]ˣ) (ht : (t : ℚ[T;T⁻¹]) = T 1) (Δ : ℤ[T;T⁻¹])
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) (P : ℕ → ℚ[T;T⁻¹])
    (hP : MelvinMorton.IsRozanskyExpansion K Δ P) :
    (∀ m : ℤ, Odd m → 0 < m → IsTwoPowerIntegral 0 0 (torusCoeff a b m)) ∧
      (∀ k : ℤ, HasExpExpansion (antisymmetrization (torusCoeff a b) k)
        (fun j => boundaryCoeff Δ P j k)) ∧
      ∀ (J : ℤ → ℚ[T;T⁻¹]) (α : Polynomial (Polynomial ℚ[T;T⁻¹])),
        ColoredJones.IsJonesFunction K
          (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
        QHolonomic.IsRecurrencePolynomial t J α →
          ∀ k : ℤ, operatorAction α (antisymmetrization (torusCoeff a b)) k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  set w : List (Fin (m + 1 - 1) × Bool) :=
    ((List.replicate b (List.finRange (m + 1 - 1))).flatten).map fun i => (i, true) with hwdef
  have hw : Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w) = Braid.torusBraid (m + 1) b := by
    rw [hwdef, Braid.mk_map_true_eq_prod, Braid.torusBraid_natCast, List.map_flatten,
      List.map_replicate, List.prod_flatten, List.map_replicate, List.prod_replicate]
  rw [← hw] at hK₀
  obtain ⟨-, hcyc⟩ := ColoredJones.isCycleOn_of_isClosure w K₀ hK₀
  have hsgn : ∀ x ∈ w, x.2 = (fun _ : Fin m => true) x.1 := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    rfl
  have huse : ∀ i : Fin m, ∃ c, (i, c) ∈ w := fun i =>
    ⟨true, List.mem_map.2 ⟨i, List.mem_flatten.2 ⟨List.finRange (m + 1 - 1),
      List.mem_replicate.2 ⟨by omega, rfl⟩, List.mem_finRange _⟩, rfl⟩⟩
  obtain ⟨ε, hnum⟩ := exists_hasCommonNumerators w hcyc (fun _ => true) hsgn huse
  obtain ⟨P', W, h, b₀, hP0, hPinv, hW, hWeven, hJW, hheven, hh0, -, hS⟩ :=
    exists_expansion_at_zero w hcyc (fun _ => true) hsgn huse ε hnum
  obtain ⟨-, hΔinv, hΔ0, -, huniq⟩ :=
    isRozanskyExpansion_of_isClosure hK₀ hK hP0 hW hWeven hJW
  obtain rfl := (Alexander.isNormalizedAlexanderPolynomial_iff_of_isClosure hK hK₀ Δ).1 hΔ
  obtain rfl := huniq P hP
  set φ : ℤ[T;T⁻¹] →+* ℚ[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) with hφ
  choose S hSeq hcoef using hS
  -- the recursion of the series at large colours
  set Z : PowerSeries (PowerSeries ℚ) := W * PowerSeries.C halfColour with hZ
  set k : Bool → ℤ := fun x => if x then 1 else -1
  set l : Bool → ℤ := fun x => if x then ((m + 1 : ℕ) : ℤ) * b else 0
  set V : PowerSeries (PowerSeries ℚ) := ∑ x : Bool × Bool,
    PowerSeries.C (PowerSeries.C (pairSign x : ℚ) * expandAtExp (T (torusResidue (m + 1) b x))) *
      qPower ((pairSign x : ℚ) / 2) with hV
  have hop : applyOperator Finset.univ (fun x : Bool => ((k x : ℤ) : ℚ)) k l (fun _ => 0) Z =
      V := by
    refine sub_eq_zero.1 (eq_zero_of_forall_evalColour _ (N₀ := 2) fun n hn => ?_)
    obtain ⟨M, rfl⟩ : ∃ M, n = M + 2 := ⟨n - 2, by omega⟩
    have hrec := torus_recursion (m + 1) b ha hab w hw
      (fun N : ℕ => evalColour (N : ℚ) Z) (fun N hN => by
        rw [hZ, ← Int.cast_natCast, evalColour_mul_halfColour w hWeven hJW,
          ColoredJones.wordFunction, Int.sign_natCast_of_ne_zero (by omega), one_smul,
          Int.natAbs_natCast, eval₂_isUnit_T_neg_one]) M
    have hVval : evalColour ((M + 2 : ℕ) : ℚ) V = ∑ x : Bool × Bool,
        PowerSeries.C (pairSign x : ℚ) *
          expSeries
            ((torusResidue (m + 1) b x : ℚ) / 2 * ((M : ℚ) + 2) + (pairSign x : ℚ) / 2) := by
      rw [hV, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, evalColour_C, evalColour_qPower, map_mul, ← one_mul (T _), ← map_one C,
        expandAtExp_C_mul_T, map_one, one_mul]
      have hC : PowerSeries.rescale ((M + 2 : ℕ) : ℚ) (PowerSeries.C (pairSign x : ℚ)) =
          PowerSeries.C (pairSign x : ℚ) := by
        ext j
        rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
        split_ifs with hj <;> simp [hj]
      rw [hC, PowerSeries.coe_expUnit ((torusResidue (m + 1) b x : ℚ) / 2),
        PowerSeries.rescale_rescale, ← PowerSeries.coe_expUnit, mul_assoc]
      congr 1
      exact exp_mul_exp (by push_cast; ring)
    rw [map_sub, evalColour_applyOperator, hVval, ← hrec, sub_eq_zero, Fintype.sum_bool]
    simp only [k, l, if_true, Bool.false_eq_true, if_false, Int.cast_one, Int.cast_neg,
      Int.cast_zero, zero_mul, zero_div, add_zero, map_one, map_neg, one_mul,
      neg_one_mul, ← sub_eq_add_neg]
    push_cast
    ring_nf
    simp [exp_zero_eq_one]
  have hlinkV : ∀ j, IsLinked (doubleExponents (φ (Burau.alexander
      (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w))))) (PowerSeries.coeff j V)
      (∑ x : Bool × Bool, HahnSeries.C ((pairSign x : ℚ) *
        (((pairSign x : ℚ) / 2) ^ j / j.factorial)) *
          expandAtZero (T (torusResidue (m + 1) b x))) := fun j => by
    rw [hV, map_sum]
    refine isLinked_sum _ fun x _ => ?_
    rw [PowerSeries.coeff_C_mul, qPower, PowerSeries.coeff_map, PowerSeries.coeff_coe_expUnit,
      mul_right_comm, ← map_mul]
    exact IsLinked.const_mul ⟨T (torusResidue (m + 1) b x), 0, by simp, by simp⟩ _
  have hH : ∀ i, doubleExponents (φ (h i)) = torusMonomial (m + 1) b i := by
    refine eq_torusMonomial ha hb hab (fun i => doubleExponents (φ (h i))) b₀
      (fun i hi => by rw [hh0 i hi, map_zero, map_zero]) fun i => ?_
    have hs := sum_shifted_eq Finset.univ (fun x : Bool => ((k x : ℤ) : ℚ)) k l (fun _ => 0) hΔ0
      Z V S _ (fun i => doubleExponents (φ (h i)))
      (fun i => ∑ x : Bool × Bool, if i = torusResidue (m + 1) b x
        then C (pairSign x : ℚ) * T (pairSign x) else 0)
      (fun j => isLinked_mul_halfColour hW (hSeq j))
      (fun j i => by rw [hcoef, expandAtExp_doubleExponents_map]) hlinkV (fun j i => ?_) hop i
    · rw [Fintype.sum_bool] at hs
      simp only [k, l, if_true, Bool.false_eq_true, if_false, Int.cast_one, Int.cast_neg, map_one,
        map_neg, one_mul, neg_mul, zero_add, mul_zero, sub_zero, ← sub_eq_add_neg,
        zero_sub, ← mul_assoc] at hs
      exact hs
    · rw [map_sum, map_sum, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [expandAtZero_T, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one,
        HahnSeries.coeff_single]
      split_ifs with h1
      · rw [expandAtExp_C_mul_T, PowerSeries.coeff_C_mul, PowerSeries.coeff_coe_expUnit]
      · simp
  -- the boundary series and the closed form
  set f : ℤ → ℤ[T;T⁻¹] := fun i => h i - h (-i) with hf
  have hfneg : ∀ i, f (-i) = -f i := fun i => by simp [hf]
  have hfeven : ∀ i, Even i → f i = 0 := fun i hi => by
    simp [hf, hheven i hi, hheven (-i) hi.neg]
  have hval : ∀ i, 0 < i → halfPowerSeries (doubleExponents (φ (f i))) =
      torusCoeff (m + 1) b i := fun i hi => by
    rw [hf, map_sub, map_sub, hH, hH, show torusMonomial (m + 1) b (-i) = 0 from if_neg (by omega),
      sub_zero, halfPowerSeries_torusMonomial ha hb hi]
  have hanti : antisymmetrization (torusCoeff (m + 1) b) =
      antisymmetrization fun i => halfPowerSeries (doubleExponents (φ (f i))) := by
    funext i
    rw [antisymmetrization_eq_ite, antisymmetrization_eq_ite]
    split_ifs with ho hpos
    · rw [hval i hpos]
    · have hi0 : i ≠ 0 := fun h0 => by simp [h0] at ho
      rw [hval (-i) (by omega)]
    · rfl
  refine ⟨fun i _ hi => ?_, fun i => ?_, fun J α hJ hα i => ?_⟩
  · rw [← hval i hi]
    exact isTwoPowerIntegral_halfPowerSeries (f i)
  · rw [hanti]
    exact hasExpExpansion_antisymmetrization hfneg hfeven hΔinv hΔ0 hPinv
      (fun j => ⟨S j, hSeq j, fun i => by rw [hf, map_sub, map_sub, hcoef, hcoef]⟩) i
  · rw [hanti]
    obtain ⟨N₀, hN₀⟩ := exists_forall_sum_evalColour_eq_zero t ht w J
      (fun n => congrFun (hJ.eq_wordFunction hK.symm hK₀) n) hα
      (evalColour_mul_halfColour w hWeven hJW)
    exact operatorAction_antisymmetrization_eq_zero hfneg hfeven α
      (sum_boundary_eq_zero hΔ0 hW hWeven S hSeq hcoef _ _ N₀ hN₀) i

end GukovManolescu
