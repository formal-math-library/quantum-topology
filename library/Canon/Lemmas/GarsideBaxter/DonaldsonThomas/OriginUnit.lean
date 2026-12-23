import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Origin
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Monomials times units at the origin

A function given in every field of characteristic zero can be a monomial times a quotient of
polynomials with non-negative coefficients and constant term one.  Such functions are closed
under products and powers, and one plus one of them is such a function when the monomial is not
constant and is a polynomial or the inverse of one.  A monomial tends to one at the origin only if
it is constant.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.IsOriginUnit`: the polynomials that occur.
* `GarsideBaxter.DonaldsonThomas.HasExponent`: a monomial times a unit at the origin.

## Main statements

* `GarsideBaxter.DonaldsonThomas.HasExponent.oneAdd`: one plus such a function.
* `GarsideBaxter.DonaldsonThomas.eq_zero_of_tendsto_zpow`: a power of the parameter with a
  positive limit is constant.
-/

open MvPolynomial Filter Topology

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {I : Type*}

/-- A polynomial with non-negative coefficients and constant term one. -/
def IsOriginUnit (P : MvPolynomial I ℚ) : Prop :=
  constantCoeff P = 1 ∧ ∀ d, 0 ≤ P.coeff d

namespace IsOriginUnit

/-- The constant one. -/
theorem one : IsOriginUnit (1 : MvPolynomial I ℚ) := by
  classical
  refine ⟨map_one _, fun d => ?_⟩
  rw [coeff_one]
  split <;> norm_num

/-- The product. -/
theorem mul {P Q : MvPolynomial I ℚ} (hP : IsOriginUnit P) (hQ : IsOriginUnit Q) :
    IsOriginUnit (P * Q) := by
  classical
  refine ⟨by rw [map_mul, hP.1, hQ.1, mul_one], fun d => ?_⟩
  rw [coeff_mul]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hP.2 _) (hQ.2 _)

/-- A unit plus a multiple by a non-constant monomial of a unit. -/
theorem add_monomial_mul {P Q : MvPolynomial I ℚ} (hP : IsOriginUnit P) (hQ : IsOriginUnit Q)
    {a : I →₀ ℕ} (ha : a ≠ 0) : IsOriginUnit (Q + MvPolynomial.monomial a 1 * P) := by
  classical
  refine ⟨?_, fun d => ?_⟩
  · rw [map_add, map_mul, hQ.1, constantCoeff_monomial, if_neg ha, zero_mul, add_zero]
  · rw [coeff_add, coeff_monomial_mul']
    split
    · exact add_nonneg (hQ.2 _) (mul_nonneg zero_le_one (hP.2 _))
    · simpa using hQ.2 d

/-- The values at the points with non-negative coordinates are at least one. -/
theorem one_le_aeval {P : MvPolynomial I ℚ} (hP : IsOriginUnit P) {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) : 1 ≤ aeval x P := by
  have h0 : (0 : I →₀ ℕ) ∈ P.support := by
    rw [mem_support_iff, ← constantCoeff_eq, hP.1]
    exact one_ne_zero
  have hterm : ∀ d : I →₀ ℕ, 0 ≤ algebraMap ℚ ℝ (P.coeff d) * ∏ i ∈ d.support, x i ^ d i :=
    fun d => mul_nonneg (by simpa using (Rat.cast_nonneg (K := ℝ)).2 (hP.2 d))
      (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _)
  rw [aeval_def, eval₂_eq]
  refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun d _ => hterm d) h0)
  simp [← constantCoeff_eq, hP.1]

/-- The values tend to one at the origin. -/
theorem tendsto_aeval {P : MvPolynomial I ℚ} (hP : IsOriginUnit P) {α : Type*} {l : Filter α}
    {x : α → I → ℝ} (hx : Tendsto x l (𝓝 0)) :
    Tendsto (fun a => aeval (x a) P) l (𝓝 1) := by
  have hc : Continuous fun y : I → ℝ => aeval y P := by
    simp only [aeval_def, eval₂_eq]
    fun_prop
  have h := (hc.tendsto 0).comp hx
  rwa [aeval_zero, hP.1, map_one] at h

end IsOriginUnit

variable [Fintype I]

/-- The function `f`, given in every field of characteristic zero, is the monomial with the
exponents `c` times a quotient of units at the origin, at the points with non-zero coordinates
outside the zeros of a unit. -/
def HasExponent (c : I → ℤ) (f : ∀ (K : Type) [Field K] [CharZero K], (I → K) → K) : Prop :=
  ∃ q P Q : MvPolynomial I ℚ, IsOriginUnit q ∧ IsOriginUnit P ∧ IsOriginUnit Q ∧
    ∀ (K : Type) [Field K] [CharZero K] (x : I → K), (∀ i, x i ≠ 0) → aeval x q ≠ 0 →
      aeval x P ≠ 0 ∧ aeval x Q ≠ 0 ∧ f K x = (∏ i, x i ^ c i) * (aeval x P / aeval x Q)

/-- The point with the coordinates outside `J` multiplied by `t`. -/
def scaleOutside (J : Finset I) [DecidableEq I] (x : I → ℝ) (t : ℝ) : I → ℝ :=
  fun i => if i ∈ J then x i else t * x i

namespace HasExponent

variable {c d : I → ℤ} {f g : ∀ (K : Type) [Field K] [CharZero K], (I → K) → K}

/-- A coordinate. -/
theorem coord [DecidableEq I] (i : I) : HasExponent (Pi.single i 1) fun _ _ _ x => x i :=
  ⟨1, 1, 1, .one, .one, .one, fun _ _ _ x _ _ => by
    refine ⟨by simp, by simp, ?_⟩
    rw [Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp⟩

/-- Equal non-zero values give the same exponents. -/
theorem congr (hf : HasExponent c f)
    (h : ∀ (K : Type) [Field K] [CharZero K] (x : I → K), (∀ i, x i ≠ 0) → f K x ≠ 0 →
      f K x = g K x) : HasExponent c g := by
  obtain ⟨q, P, Q, hq, hP, hQ, hval⟩ := hf
  refine ⟨q, P, Q, hq, hP, hQ, fun K _ _ x hx hqx => ?_⟩
  obtain ⟨hPx, hQx, hfx⟩ := hval K x hx hqx
  refine ⟨hPx, hQx, ?_⟩
  rw [← h K x hx (hfx ▸ mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i))
    (div_ne_zero hPx hQx)), hfx]

/-- The product. -/
theorem mul (hf : HasExponent c f) (hg : HasExponent d g) :
    HasExponent (c + d) fun K _ _ x => f K x * g K x := by
  obtain ⟨q, P, Q, hq, hP, hQ, hval⟩ := hf
  obtain ⟨q', P', Q', hq', hP', hQ', hval'⟩ := hg
  refine ⟨q * q', P * P', Q * Q', hq.mul hq', hP.mul hP', hQ.mul hQ', fun K _ _ x hx hqx => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hqx
  obtain ⟨h1, h2, h3⟩ := hval K x hx hqx.1
  obtain ⟨h1', h2', h3'⟩ := hval' K x hx hqx.2
  refine ⟨by simp [h1, h1'], by simp [h2, h2'], ?_⟩
  simp only [map_mul, h3, h3', Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib,
    mul_div_mul_comm]
  ring

/-- The inverse. -/
theorem inv (hf : HasExponent c f) : HasExponent (-c) fun K _ _ x => (f K x)⁻¹ := by
  obtain ⟨q, P, Q, hq, hP, hQ, hval⟩ := hf
  refine ⟨q, Q, P, hq, hQ, hP, fun K _ _ x hx hqx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hval K x hx hqx
  exact ⟨h2, h1, by simp only [h3, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, mul_inv,
    inv_div]⟩

/-- An integral power. -/
theorem zpow (hf : HasExponent c f) (n : ℤ) :
    HasExponent (n • c) fun K _ _ x => f K x ^ n := by
  have hnat : ∀ m : ℕ, HasExponent ((m : ℤ) • c) fun K _ _ x => f K x ^ m := fun m => by
    induction m with
    | zero => exact ⟨1, 1, 1, .one, .one, .one, fun _ _ _ _ _ _ => by simp⟩
    | succ m ih => simpa [pow_succ, add_smul] using ih.mul hf
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using hnat m
  · simpa using (hnat m).inv

/-- One plus a function whose monomial is a non-constant polynomial. -/
theorem oneAdd (hf : HasExponent c f) (hc : 0 < c) :
    HasExponent 0 fun K _ _ x => 1 + f K x := by
  obtain ⟨q, P, Q, hq, hP, hQ, hval⟩ := hf
  obtain ⟨h0, j, hj⟩ := Pi.lt_def.1 hc
  set a : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (c i).toNat with ha
  have ha0 : a ≠ 0 := fun h => by
    have hh := DFunLike.congr_fun h j
    simp only [ha, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_zero, Pi.zero_apply,
      Int.toNat_eq_zero] at hh
    exact (lt_irrefl (0 : ℤ)) (lt_of_lt_of_le (by simpa using hj) hh)
  refine ⟨q * (Q + MvPolynomial.monomial a 1 * P), Q + MvPolynomial.monomial a 1 * P, Q,
    hq.mul (hP.add_monomial_mul hQ ha0), hP.add_monomial_mul hQ ha0, hQ,
    fun K _ _ x hx hqx => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hqx
  obtain ⟨-, h2, h3⟩ := hval K x hx hqx.1
  refine ⟨hqx.2, h2, ?_⟩
  have hmon : aeval x (MvPolynomial.monomial a (1 : ℚ)) = ∏ i, x i ^ c i := by
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ha, Finsupp.coe_equivFunOnFinite_symm, ← zpow_natCast, Int.toNat_of_nonneg (h0 i)]
  simp only [h3, Pi.zero_apply, zpow_zero, Finset.prod_const_one, one_mul, map_add, map_mul, hmon]
  field_simp

/-- One plus a function whose monomial is the inverse of a non-constant polynomial. -/
theorem oneAdd_of_neg (hf : HasExponent c f) (hc : c < 0) :
    HasExponent c fun K _ _ x => 1 + f K x := by
  have h := hf.mul (hf.inv.oneAdd (neg_pos.2 hc))
  rw [add_zero] at h
  refine h.congr fun K _ _ x _ h0 => ?_
  rw [mul_add, mul_one, mul_inv_cancel₀ (left_ne_zero_of_mul h0), add_comm]

omit [Fintype I] in
/-- A power of the parameter with a positive limit at zero is constant. -/
theorem _root_.GarsideBaxter.DonaldsonThomas.eq_zero_of_tendsto_zpow {n : ℤ} {L : ℝ} (hL : 0 < L)
    (h : Tendsto (fun t : ℝ => t ^ n) (𝓝[>] 0) (𝓝 L)) : n = 0 := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hn | hn
  · refine not_tendsto_nhds_of_tendsto_atTop ?_ _ h
    obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    refine ((tendsto_pow_atTop (show N ≠ 0 by omega)).comp tendsto_inv_nhdsGT_zero).congr
      fun t => ?_
    rw [Function.comp_apply, show n = -(N : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]
  · obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
    have h0 : Tendsto (fun t : ℝ => t ^ (N : ℤ)) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_pow (show N ≠ 0 by omega)] using
        ((continuous_pow N).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact hL.ne' (tendsto_nhds_unique h h0)

omit [Fintype I] in
/-- The points near the origin are positive and tend to it. -/
theorem _root_.GarsideBaxter.DonaldsonThomas.eventually_positiveOrigin :
    (∀ᶠ x in positiveOrigin I, ∀ i, 0 < x i) ∧ Tendsto id (positiveOrigin I) (𝓝 0) :=
  ⟨eventually_mem_nhdsWithin, nhdsWithin_le_nhds⟩

end HasExponent

end GarsideBaxter.DonaldsonThomas
