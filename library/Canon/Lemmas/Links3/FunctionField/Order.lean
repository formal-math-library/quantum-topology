/-
Orders at the places of a function field of one variable.
-/
import Canon.Lemmas.AlgebraicSet.PlaceDegree
import Canon.Lemmas.ClassicalLanglands.CurveField.Approximation

/-!
# Orders at the places of a function field

In a function field of one variable an element has finitely many zeros and poles. For rational
functions in one variable, the order at infinity is minus the degree, and the order at the place of
a prime ideal is the adic order.

## Main results

* `Published3.FunctionField.finite_support_ord`.
* `Published3.FunctionField.ord_eq_neg_log`.
* `Published3.FunctionField.ord_placeInfty`, `Published3.FunctionField.ord_placeOfPrime`.
-/

open AlgebraicSet CurveField IsDedekindDomain Polynomial WithZero

namespace Published3.FunctionField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- An element that is algebraic over the constants has order zero at every place. -/
theorem ord_eq_zero_of_isAlgebraic {f : K} (hf : IsAlgebraic k f) (x : Place k K) :
    x.ord f = 0 := by
  have hmem : ∀ g : K, IsAlgebraic k g → 0 ≤ x.ord g := fun g hg => by
    have hg' : IsIntegral x.ring g := hg.isIntegral.tower_top
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hg'
    exact x.ord_nonneg_iff.2 (hy ▸ y.2)
  have h1 := hmem f hf
  have h2 := hmem f⁻¹ hf.inv
  rw [Place.ord_inv] at h2
  omega

/-- An element of a function field of one variable has finitely many zeros and poles. -/
theorem finite_support_ord [IsCurveField k K] (f : K) :
    (Function.support fun x : Place k K => x.ord f).Finite := by
  by_cases hf : IsAlgebraic k f
  · exact Set.finite_empty.subset fun x hx => hx (ord_eq_zero_of_isAlgebraic hf x)
  · refine ((finite_setOf_ord_pos (k := k) hf).union
      (finite_setOf_ord_pos (k := k) fun h => hf (IsAlgebraic.inv_iff.1 h))).subset fun x hx => ?_
    rcases lt_or_gt_of_ne (hx : x.ord f ≠ 0) with h | h
    · exact Or.inr ((neg_pos.2 h).trans_eq (x.ord_inv f).symm)
    · exact Or.inl h

/-- The elements of the maximal ideal of a place are those of positive order, and `0`. -/
theorem mem_maximalIdeal_iff (x : Place k K) (a : x.ring) :
    a ∈ IsLocalRing.maximalIdeal x.ring ↔ (a : K) = 0 ∨ 0 < x.ord (a : K) := by
  rw [ValuationSubring.valuation_lt_one_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ← x.ord_nonneg_iff, Place.ord_inv]
  simp

/-- The order at a place is given by any discrete valuation with the same valuation ring. -/
theorem ord_eq_neg_log (x : Place k K) (v : Valuation K (WithZero (Multiplicative ℤ)))
    (hv : ∀ z, z ∈ x.ring ↔ v z ≤ 1) {π : K} (hπ : v π = exp (-1 : ℤ)) (z : K) :
    x.ord z = -log (v z) := by
  have hπ0 : π ≠ 0 := fun h => exp_ne_zero (by rw [← hπ, h, map_zero])
  -- the order of every element is its valuation times the order of the uniformizer
  have key : ∀ w : K, w ≠ 0 → x.ord w = -log (v w) * x.ord π := by
    intro w hw
    have hpow : ∀ m : ℤ, x.ord (π ^ m) = m * x.ord π := by
      intro m
      obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg <;> simp
    have hunit : v (w * π ^ log (v w)) = 1 := by
      rw [map_mul, map_zpow₀, hπ, ← exp_zsmul, smul_eq_mul, mul_neg_one, exp_neg,
        exp_log ((Valuation.ne_zero_iff _).2 hw), mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hw)]
    have h1 := x.ord_nonneg_iff.2 ((hv _).2 hunit.le)
    have h2 : 0 ≤ x.ord (w * π ^ log (v w))⁻¹ :=
      x.ord_nonneg_iff.2 ((hv _).2 (by rw [map_inv₀, hunit, inv_one]))
    rw [Place.ord_inv] at h2
    rw [x.ord_mul hw (zpow_ne_zero _ hπ0), hpow] at h1 h2
    linarith
  have hπ1 : x.ord π = 1 := by
    obtain ⟨ρ, hρ⟩ := HeightOneSpectrum.valuation_exists_uniformizer K
      (IsDiscreteValuationRing.maximalIdeal x.ring)
    have hρ1 : x.ord ρ = 1 := by
      rw [Place.ord, show x.adicValuation ρ = exp (-1 : ℤ) from hρ, log_exp, neg_neg]
    have hρ0 : ρ ≠ 0 := fun h => by simp [h] at hρ1
    have hπnonneg : 0 ≤ x.ord π :=
      x.ord_nonneg_iff.2 ((hv _).2 (hπ ▸ exp_zero (M := ℤ) ▸ exp_le_exp.2 (by norm_num)))
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right _ ((key ρ hρ0).symm.trans hρ1)) with h | h
    · exact h
    · omega
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [key z hz, hπ1, mul_one]

/-- The order at infinity is minus the degree. -/
theorem ord_placeInfty (f : RatFunc k) : (placeInfty k).ord f = -f.intDegree := by
  classical
  rw [ord_eq_neg_log (placeInfty k) (RatFunc.inftyValuation k) (fun _ => Iff.rfl)
    ((map_inv₀ _ _).trans ((congrArg _ (RatFunc.inftyValuation.X k)).trans (exp_neg 1).symm)) f]
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero k hf, log_exp]

/-- The order at the place of a prime ideal is the adic order. -/
theorem ord_placeOfPrime (u : HeightOneSpectrum k[X]) (f : RatFunc k) :
    (placeOfPrime u).ord f = -log (u.valuation (RatFunc k) f) :=
  Place.ord_ofPrime (k := k) u f

/-- The generator of a prime ideal of `k[X]` has order one at the place of the ideal. -/
theorem ord_placeOfPrime_generator (u : HeightOneSpectrum k[X]) {p : k[X]}
    (hp : u.asIdeal = Ideal.span {p}) :
    (placeOfPrime u).ord (algebraMap k[X] (RatFunc k) p) = 1 := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact u.ne_bot (by simpa using hp)
  rw [ord_placeOfPrime, HeightOneSpectrum.valuation_of_algebraMap, u.intValuation_singleton hp0 hp,
    log_exp, neg_neg]

/-- A polynomial outside a prime ideal has order zero at the place of the ideal. -/
theorem ord_placeOfPrime_of_notMem (u : HeightOneSpectrum k[X]) {p : k[X]} (hp : p ∉ u.asIdeal) :
    (placeOfPrime u).ord (algebraMap k[X] (RatFunc k) p) = 0 := by
  rw [ord_placeOfPrime, (u.valuation_eq_one_iff_notMem (K := RatFunc k)).2 hp, log_one, neg_zero]

/-- A rational function has finitely many zeros and poles. -/
theorem finite_support_ord_ratFunc (f : RatFunc k) :
    (Function.support fun x : Place k (RatFunc k) => x.ord f).Finite := by
  refine ((finite_setOf_notMem_ring f).union (finite_setOf_notMem_ring f⁻¹)).subset fun y hy => ?_
  simp only [Set.mem_union, Set.mem_ofPred_eq, ← Place.ord_nonneg_iff, Place.ord_inv]
  have hy' : y.ord f ≠ 0 := hy
  omega

/-- The place of a prime ideal is not the place at infinity. -/
theorem placeOfPrime_ne_placeInfty (u : HeightOneSpectrum k[X]) :
    placeOfPrime u ≠ placeInfty k := by
  intro h
  refine X_notMem_ring_placeInfty (k := k) ?_
  rw [← h, ← RatFunc.algebraMap_X]
  exact u.valuation_le_one _

end Published3.FunctionField
