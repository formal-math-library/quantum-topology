import Canon.Lemmas.AlgebraicSet.PlaceOrder

/-!
# Elements of a given order at a place

## Main result

* `AlgebraicSet.Place.exists_ord_eq`: every integer is the order of some element at a place.
-/

namespace AlgebraicSet.Place

open IsDedekindDomain WithZero

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Every integer is the order at `x` of some element of the field. -/
theorem exists_ord_eq (x : Place k K) (n : ℤ) : ∃ f : K, f ≠ 0 ∧ x.ord f = n := by
  obtain ⟨p, hp⟩ := HeightOneSpectrum.valuation_exists_uniformizer K
    (IsDiscreteValuationRing.maximalIdeal x.ring)
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact exp_ne_zero ((map_zero _).symm.trans hp).symm
  refine ⟨p ^ n, zpow_ne_zero _ hp0, ?_⟩
  rw [ord, map_zpow₀, adicValuation, hp, ← exp_zsmul, log_exp, smul_neg, neg_neg, smul_eq_mul,
    mul_one]

end AlgebraicSet.Place
