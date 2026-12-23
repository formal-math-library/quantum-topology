/-
The weights of the coefficients of skein-valued counts.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Coefficients

/-!
# Weights of Laurent series over Laurent polynomials

Give both `z` and `a - a⁻¹` the weight one.  The value `(a - a⁻¹) / z` of a circle has weight zero,
and only the coefficient zero has weight at least `N` for every `N`.

## Main definitions and results

* `SkeinCount.weightGroup N`: the coefficients of weight at least `N`.
* `SkeinCount.weightRing`: the coefficients of weight at least zero.
* `SkeinCount.eq_zero_of_forall_mem_weightGroup`: only zero has weight at least `N` for all `N`.
-/

noncomputable section

namespace SkeinCount

open LaurentPolynomial

/-- The variable of the skein relation is `z`. -/
theorem rootVar_sub_inv :
    (rootVar : Scalars) - ((rootVar⁻¹ : Scalarsˣ) : Scalars) = HahnSeries.single 1 1 :=
  LowDimensionalTopology.OoguriVafa.halfPower_sub_inv _

/-- The variable of the skein relation is invertible. -/
theorem isUnit_rootVar_sub_inv :
    IsUnit ((rootVar : Scalars) - ((rootVar⁻¹ : Scalarsˣ) : Scalars)) :=
  rootVar_sub_inv ▸ IsUnit.of_mul_eq_one (HahnSeries.single (-1) 1)
    (by rw [HahnSeries.single_mul_single]; simp)

/-- The element `a - a⁻¹` of `ℚ[a^±]`. -/
def circleNumerator : LaurentPolynomial ℚ := T 1 - T (-1)

/-- The value of a circle is `(a - a⁻¹) / z`. -/
theorem rootVar_sub_inv_mul_single :
    ((rootVar : Scalars) - ((rootVar⁻¹ : Scalarsˣ) : Scalars)) *
        HahnSeries.single (-1) circleNumerator =
      (((framingVar⁻¹)⁻¹ : Scalarsˣ) : Scalars) - ((framingVar⁻¹ : Scalarsˣ) : Scalars) := by
  rw [rootVar_sub_inv, HahnSeries.single_mul_single, one_mul, inv_inv, add_neg_cancel]
  exact map_sub (HahnSeries.C : LaurentPolynomial ℚ →+* Scalars) (T 1) (T (-1))

/-- The element `a - a⁻¹` is not invertible. -/
theorem not_isUnit_circleNumerator : ¬ IsUnit circleNumerator := fun hu => by
  have h := hu.map (LaurentPolynomial.eval₂ (RingHom.id ℚ) (1 : ℚˣ))
  simp [circleNumerator] at h

/-- No Laurent polynomial but zero is divisible by all powers of `a - a⁻¹`. -/
theorem eq_zero_of_forall_pow_dvd {p : LaurentPolynomial ℚ} (h : ∀ n : ℕ, circleNumerator ^ n ∣ p) :
    p = 0 := by
  have : IsNoetherianRing (LaurentPolynomial ℚ) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℚ)) _ inferInstance
  by_contra hp
  obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit not_isUnit_circleNumerator hp
  exact hn (h (n + 1))

/-- The coefficients of weight at least `N`: that of `z ^ (N - n)` is divisible by
`(a - a⁻¹) ^ n`. -/
def weightGroup (N : ℤ) : AddSubgroup Scalars where
  carrier := {x | ∀ n : ℕ, circleNumerator ^ n ∣ x.coeff (N - n)}
  add_mem' {x y} hx hy n := HahnSeries.coeff_add (x := x) (y := y) ▸ dvd_add (hx n) (hy n)
  zero_mem' n := dvd_zero _
  neg_mem' {x} hx n := by
    rw [HahnSeries.coeff_neg]
    exact (dvd_neg).2 (hx n)

/-- The weights of a product add up. -/
theorem mul_mem_weightGroup {M N : ℤ} {x y : Scalars} (hx : x ∈ weightGroup M)
    (hy : y ∈ weightGroup N) : x * y ∈ weightGroup (M + N) := fun n => by
  rw [HahnSeries.coeff_mul]
  refine Finset.dvd_sum fun ij hij => ?_
  have hsum : ij.1 + ij.2 = M + N - n := (Finset.mem_antidiagonal.1 hij).2.2
  have key : ∀ {K i : ℤ} {w : Scalars}, w ∈ weightGroup K →
      circleNumerator ^ (K - i).toNat ∣ w.coeff i := fun {K i w} hw => by
    rcases le_total K i with h | h
    · rw [Int.toNat_of_nonpos (by omega), pow_zero]
      exact one_dvd _
    · have := hw (K - i).toNat
      rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at this
  refine (pow_dvd_pow circleNumerator ?_).trans
    (pow_add circleNumerator _ _ ▸ mul_dvd_mul (key hx) (key hy) :
      circleNumerator ^ ((M - ij.1).toNat + (N - ij.2).toNat) ∣ x.coeff ij.1 * y.coeff ij.2)
  omega

/-- A series that begins at `z ^ N` has weight at least `N`. -/
theorem mem_weightGroup_of_forall_lt {N : ℤ} {x : Scalars} (h : ∀ n < N, x.coeff n = 0) :
    x ∈ weightGroup N := fun n => by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rw [h _ (by omega)]
    exact dvd_zero _

/-- The weight of `z ^ k (a - a⁻¹) ^ n` is `k + n`. -/
theorem single_mem_weightGroup_iff {k N : ℤ} {n : ℕ} :
    HahnSeries.single k (circleNumerator ^ n) ∈ weightGroup N ↔ N ≤ k + n := by
  constructor
  · intro h
    by_contra! hN
    have h1 := h (N - k).toNat
    rw [show N - ((N - k).toNat : ℤ) = k by omega, HahnSeries.coeff_single_same,
      pow_dvd_pow_iff ?_ not_isUnit_circleNumerator] at h1
    · omega
    · intro h0
      have h2 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 2 two_ne_zero)) h0
      norm_num [circleNumerator] at h2
  · intro h m
    by_cases hm : N - (m : ℤ) = k
    · rw [hm, HahnSeries.coeff_single_same]
      exact pow_dvd_pow _ (by omega)
    · rw [HahnSeries.coeff_single_of_ne hm]
      exact dvd_zero _

/-- Only zero has weight at least `N` for every `N`. -/
theorem eq_zero_of_forall_mem_weightGroup {x : Scalars} (h : ∀ N, x ∈ weightGroup N) : x = 0 :=
  HahnSeries.ext <| funext fun m => eq_zero_of_forall_pow_dvd fun n => by
    have := h (m + n) n
    rwa [add_sub_cancel_right] at this

/-- The ring of the coefficients of weight at least zero. -/
def weightRing : Subring Scalars where
  toSubmonoid :=
    { carrier := weightGroup 0
      mul_mem' := fun hx hy => by
        have h := mul_mem_weightGroup hx hy
        rwa [add_zero] at h
      one_mem' := mem_weightGroup_of_forall_lt fun n hn => by
        rw [HahnSeries.coeff_one, if_neg hn.ne] }
  add_mem' := (weightGroup 0).add_mem
  zero_mem' := (weightGroup 0).zero_mem
  neg_mem' := (weightGroup 0).neg_mem

end SkeinCount
