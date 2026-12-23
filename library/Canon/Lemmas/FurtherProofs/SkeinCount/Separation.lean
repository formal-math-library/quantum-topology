/-
The skein of the solid torus in its completion.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Completion
import Canon.Lemmas.Homfly.Annulus.TuraevClosure
import Canon.Lemmas.FurtherProofs.SkeinCount.LinkingValues
import Canon.Lemmas.FurtherProofs.SkeinCount.Weights

/-!
# Closed braids in the completed skein

A combination of closed braids in the skein of the solid torus is determined by its classes modulo
all powers of `z`: its values with parallel circles have weight at least `N` for every `N`, so they
are zero, and they separate the closed braids.

## Main result

* `SkeinCount.eq_zero_of_forall_mem_orderSubgroup`.
-/

noncomputable section

namespace SkeinCount

open Set Function Homfly Homfly.Annulus LaurentPolynomial

/-- What is transcendental over a ring is so over the subfield that the ring generates. -/
theorem transcendental_closure {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    {v : K} (h : Transcendental A v) :
    Transcendental (Subfield.closure (range (algebraMap A K))) v := fun halg => by
  set k := Subfield.closure (range (algebraMap A K))
  let _ : Algebra A k := ((algebraMap A K).codRestrict k fun a =>
    Subfield.subset_closure ⟨a, rfl⟩).toAlgebra
  have : IsScalarTower A k K := .of_algebraMap_eq fun y => rfl
  have : Algebra.IsAlgebraic A k := ⟨fun y => by
    obtain ⟨b, hb, c, hc, hbc⟩ := Subfield.mem_closure_iff.1 y.2
    rw [← RingHom.coe_range, Subring.closure_eq] at hb hc
    obtain ⟨b, rfl⟩ := hb
    obtain ⟨c, rfl⟩ := hc
    refine (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom A k K) Subtype.val_injective).1 ?_
    show IsAlgebraic A (y : K)
    rw [← hbc, div_eq_mul_inv]
    exact (isAlgebraic_algebraMap b).mul (isAlgebraic_algebraMap c).inv⟩
  exact h (IsAlgebraic.restrictScalars A halg)

/-- The series in `z` with rational coefficients. -/
def constantSeries : Subring Scalars where
  carrier := {x | ∀ n, x.coeff n ∈ (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ).range}
  mul_mem' {x y} hx hy n := by
    rw [HahnSeries.coeff_mul]
    exact sum_mem fun ij _ => mul_mem (hx _) (hy _)
  one_mem' n := by
    rw [HahnSeries.coeff_one]
    split_ifs
    exacts [one_mem _, zero_mem _]
  add_mem' {x y} hx hy n := by
    rw [HahnSeries.coeff_add]
    exact add_mem (hx n) (hy n)
  zero_mem' n := zero_mem _
  neg_mem' {x} hx n := by
    rw [HahnSeries.coeff_neg]
    exact neg_mem (hx n)

/-- The variable `q ^ (1/2)` is a series with rational coefficients. -/
theorem rootVar_mem_constantSeries : (rootVar : Scalars) ∈ constantSeries := fun n => by
  have hC : algebraMap ℚ (LaurentPolynomial ℚ) (1 / 2) ∈
    (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ).range := ⟨1 / 2, rfl⟩
  show HahnSeries.coeff (((LowDimensionalTopology.OoguriVafa.evenRoot (LaurentPolynomial ℚ) +
    PowerSeries.C (algebraMap ℚ _ (1 / 2)) * PowerSeries.X : PowerSeries (LaurentPolynomial ℚ)) :
      LaurentSeries (LaurentPolynomial ℚ))) n ∈ _
  rw [PowerSeries.coeff_coe]
  split_ifs with hn
  · exact zero_mem _
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, LowDimensionalTopology.OoguriVafa.evenRoot,
    PowerSeries.coeff_rescale, PowerSeries.coeff_expand]
  refine add_mem (mul_mem (pow_mem hC _) ?_) (mul_mem hC ?_)
  · split_ifs
    · rw [PowerSeries.binomialSeries_coeff]
      exact ⟨Ring.choose (1 / 2 : ℚ) _, by rw [Algebra.smul_def, mul_one]; rfl⟩
    · exact zero_mem _
  · split_ifs
    exacts [one_mem _, zero_mem _]

/-- The framing variable is transcendental over the series with rational coefficients. -/
theorem transcendental_framingVar_inv :
    Transcendental constantSeries ((framingVar⁻¹ : Scalarsˣ) : Scalars) := by
  have hv : ∀ j : ℕ, ((framingVar⁻¹ : Scalarsˣ) : Scalars) ^ j =
      HahnSeries.single 0 (T (-j) : LaurentPolynomial ℚ) := fun j => by
    show HahnSeries.single 0 (T (-1) : LaurentPolynomial ℚ) ^ j = _
    rw [HahnSeries.single_pow, smul_zero, T_pow, mul_neg_one]
  rw [transcendental_iff]
  intro p hp
  ext i : 1
  refine Subtype.ext (HahnSeries.ext (funext fun n => ?_))
  choose q hq using fun i : ℕ => (p.coeff i).2 n
  by_cases hi : i ∈ p.support
  · have h1 := congrArg (fun x : Scalars => (x.coeff n).coeff (-i)) hp
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at h1
    simp only [HahnSeries.coeff_sum, hv, HahnSeries.coeff_mul_single_zero] at h1
    have h2 : ∀ j, ((algebraMap constantSeries Scalars (p.coeff j)).coeff n *
        T (-(j : ℤ))).coeff (-(i : ℤ)) = if j = i then q i else 0 := fun j => by
      rw [show (algebraMap constantSeries Scalars (p.coeff j)).coeff n = _ from (hq j).symm,
        ← LaurentPolynomial.single_eq_C_mul_T]
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · rw [if_neg hji, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by omega)]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h1
    simp only [h2, Finset.sum_ite_eq', hi, if_true] at h1
    rw [← hq i, h1]
    simp
  · rw [Polynomial.notMem_support_iff.1 hi]
    simp

/-- The variable `q ^ (1/2)` is transcendental, as `z` is. -/
theorem transcendental_rootVar {K : Type*} [Field K] {σ : Scalars →+* K} (hσ : Injective σ) :
    Transcendental ℤ (σ rootVar) := fun hs => by
  have hz : IsAlgebraic ℤ (σ (HahnSeries.single 1 1)) := by
    have hi : σ ((rootVar⁻¹ : Scalarsˣ) : Scalars) = (σ rootVar)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
    rw [← rootVar_sub_inv, map_sub]
    exact hs.sub (hi ▸ hs.inv)
  obtain ⟨p, hp, h0⟩ := hz
  refine hp (Polynomial.ext fun n => ?_)
  have h1 : Polynomial.eval₂ (Int.castRingHom Scalars) (HahnSeries.single 1 1) p = 0 := hσ (by
    rw [Polynomial.hom_eval₂, map_zero, ← h0, Polynomial.aeval_def]
    congr 1
    exact RingHom.ext_int _ _)
  have hc : ∀ i, (Int.castRingHom Scalars (p.coeff i) * HahnSeries.single 1 1 ^ i).coeff (n : ℤ) =
      if i = n then (p.coeff n : LaurentPolynomial ℚ) else 0 := fun i => by
    rw [HahnSeries.single_pow, one_pow, eq_intCast, ← map_intCast (HahnSeries.C (Γ := ℤ)),
      HahnSeries.C_apply, HahnSeries.single_mul_single, mul_one, zero_add, nsmul_one,
      HahnSeries.coeff_single]
    simp only [Nat.cast_inj]
    split_ifs with h1 h2 h2 <;> simp_all
  by_cases hn : n ∈ p.support
  · have h2 := congrArg (fun x : Scalars => x.coeff n) h1
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, HahnSeries.coeff_sum] at h2
    simp only [hc, Finset.sum_ite_eq', hn, if_true, HahnSeries.coeff_zero] at h2
    have : CharZero (LaurentPolynomial ℚ) := algebraRat.charZero _
    rw [Int.cast_eq_zero.1 h2, Polynomial.coeff_zero]
  · rw [Polynomial.notMem_support_iff.1 hn, Polynomial.coeff_zero]

/-- **Closed braids in the completed skein.**  A combination of closed braids that has order at
least `N` in `z` for every `N` is zero. -/
theorem eq_zero_of_forall_mem_orderSubgroup {y : CountSkein region}
    (hy : y ∈ ⨆ n, closureSpan 1 framingVar⁻¹
      ((rootVar : Scalars) - ((rootVar⁻¹ : Scalarsˣ) : Scalars)) n)
    (h : ∀ N, y ∈ orderSubgroup region N) : y = 0 := by
  have hσ : Injective (algebraMap Scalars (FractionRing Scalars)) := IsFractionRing.injective _ _
  have hC : ∀ r : LaurentPolynomial ℚ, (HahnSeries.C r : Scalars) ∈ weightRing := fun r =>
    mem_weightGroup_of_forall_lt fun n hn => HahnSeries.coeff_single_of_ne hn.ne
  refine eq_zero_of_forall_mem_closure hσ (δ := HahnSeries.single (-1) circleNumerator)
    (S := weightRing)
    (k := Subfield.closure (range (algebraMap constantSeries (FractionRing Scalars))))
    (U := fun N => {r | ∀ n < N, r.coeff n = 0}) (W := weightGroup) (one_mem _) ?_ (hC _) (hC _) ?_
    ?_ isUnit_rootVar_sub_inv rootVar_sub_inv_mul_single rfl ?_ (transcendental_rootVar hσ) ?_ ?_ ?_
    (fun r => eq_zero_of_forall_mem_weightGroup) hy h
  · rw [inv_one]
    exact one_mem _
  · rw [rootVar_sub_inv]
    exact mem_weightGroup_of_forall_lt fun n hn => HahnSeries.coeff_single_of_ne (by omega)
  · show _ ∈ weightGroup 0
    rw [← pow_one circleNumerator, single_mem_weightGroup_iff]
    rfl
  · exact transcendental_closure
      ((transcendental_algebraMap_iff hσ).2 transcendental_framingVar_inv)
  · rw [Units.val_one, map_one]
    exact one_mem _
  · exact Subfield.subset_closure ⟨⟨_, rootVar_mem_constantSeries⟩, rfl⟩
  · intro N r hr c hc
    rw [← add_zero N]
    exact mul_mem_weightGroup (mem_weightGroup_of_forall_lt hr) hc

end SkeinCount
