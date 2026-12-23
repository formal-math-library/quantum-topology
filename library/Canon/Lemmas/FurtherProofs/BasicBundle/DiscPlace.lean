/-
The place of a disc of a curve.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.TwoChart
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor
import Canon.Lemmas.FurtherProofs.BasicBundle.Words
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.GlobalFunctions

/-!
# The place of a disc

The expansions of the functions on the overlap of two charts of a curve at the complement of the
first chart extend to the function field.  They are the expansions in powers of a uniformiser at a
place, and the functions on the first chart are the rational functions regular at all other places.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Disc.exists_place`
-/

noncomputable section

open AlgebraicSet CurveField CurveField.Complex StackVerlinde.Bridge

namespace ClassicalLanglands.Picard.TwoChartCurve.Disc

variable {C : TwoChartCurve ℂ} (E : C.Disc)

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

/-- Constants are constant. -/
theorem exp_algebraMap (c : ℂ) : E.exp (algebraMap ℂ C.A c) = HahnSeries.single 0 c :=
  (E.exp.commutes c).trans (HahnSeries.ofPowerSeries_C c)

/-- Expansions are injective. -/
theorem exp_injective : Function.Injective E.exp := by
  have := C.finiteType
  refine (RingHom.injective_iff_ker_eq_bot _).2 (by_contra fun hne => ?_)
  have hmax : (RingHom.ker E.exp).IsMaximal := (RingHom.ker_isPrime E.exp).isMaximal hne
  let := Ideal.Quotient.field (RingHom.ker E.exp)
  have : Module.Finite ℂ (C.A ⧸ RingHom.ker E.exp) := finite_of_finite_type_of_isJacobsonRing ℂ _
  obtain ⟨a, ha⟩ := E.exists_sub_mem (HahnSeries.single (-1) 1) 0
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ)
    (K := C.A ⧸ RingHom.ker E.exp)).2 (Ideal.Quotient.mk _ a)
  have h1 : E.exp (algebraMap ℂ C.A c) = E.exp a := sub_eq_zero.1
    ((map_sub E.exp _ _).symm.trans ((Ideal.Quotient.eq (I := RingHom.ker E.exp)).1 hc))
  have h2 := ha (-1) (by norm_num)
  rw [← h1, exp_algebraMap, HahnSeries.coeff_sub, HahnSeries.coeff_single_same,
    HahnSeries.coeff_single_of_ne (by norm_num)] at h2
  norm_num at h2

/-- The expansions of the rational functions. -/
def expansion : FractionRing C.A →+* LaurentSeries ℂ :=
  IsFractionRing.lift (g := E.exp.toRingHom) E.exp_injective

/-- Expansions of functions on the overlap. -/
theorem expansion_algebraMap (a : C.A) : E.expansion (algebraMap C.A _ a) = E.exp a :=
  IsFractionRing.lift_algebraMap _ a

/-- **The place of a disc.** -/
theorem exists_place :
    ∃ (_ : IsCurveField ℂ (FractionRing C.A)) (x : Surface (FractionRing C.A))
      (π : FractionRing C.A) (ε : FractionRing C.A →+* LaurentSeries ℂ),
      ord x.place π = 1 ∧ IsExpansion x π ε ∧ (∀ a, ε (algebraMap C.A _ a) = E.exp a) ∧
      ∀ f : FractionRing C.A, (∀ y ≠ x, f ∈ y.place.ring) ↔ ∃ a, algebraMap C.A _ (C.i₀ a) = f := by
  have := C.isCurveField (FractionRing C.A)
  have hconst (c : ℂ) :
      E.expansion (algebraMap ℂ (FractionRing C.A) c) = HahnSeries.single 0 c := by
    rw [IsScalarTower.algebraMap_apply ℂ C.A, expansion_algebraMap, exp_algebraMap]
  have hW (f : FractionRing C.A) : f ∈ Valued.v.valuationSubring.comap E.expansion ↔
      E.expansion f ∈ LaurentSeries.degreeGE 0 := by
    simpa [LaurentSeries.mem_degreeGE] using
      LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ℂ (D := 0) (f := E.expansion f)
  obtain ⟨x, hx⟩ := exists_place_ring_eq _ (fun c => (hW _).2 (by
    rw [hconst]
    exact LaurentSeries.single_mem_degreeGE 0 c)) fun h => by
    obtain ⟨a, ha⟩ := E.exists_sub_mem (HahnSeries.single (-1) 1) 0
    have h1 := (hW (algebraMap C.A _ a)).1 (h ▸ ValuationSubring.mem_top _)
    have h2 := sub_mem h1 ha (-1) (by norm_num)
    rw [expansion_algebraMap, sub_sub_cancel, HahnSeries.coeff_single_same] at h2
    exact one_ne_zero h2
  rw [← hx] at hW
  have hne {f : FractionRing C.A} (hf : f ≠ 0) : E.expansion f ≠ 0 := (map_ne_zero _).2 hf
  have hord {f : FractionRing C.A} (hf : f ≠ 0) : 0 ≤ (E.expansion f).order ↔ 0 ≤ ord x f := by
    rw [← mem_ring_iff x hf, hW]
    exact ⟨fun h n hn => HahnSeries.coeff_eq_zero_of_lt_order (hn.trans_le h), fun h =>
      not_lt.1 fun hlt => HahnSeries.coeff_order_eq_zero.not.2 (hne hf) (h _ hlt)⟩
  have hinv {f : FractionRing C.A} (hf : f ≠ 0) :
      (E.expansion f⁻¹).order = -(E.expansion f).order := by
    have h := HahnSeries.order_mul (hne hf) (hne (inv_ne_zero hf))
    rw [← map_mul, mul_inv_cancel₀ hf, map_one, HahnSeries.order_one] at h
    omega
  obtain ⟨a, b, hb, hab⟩ := E.exists_eq_X_mul
  set π : FractionRing C.A := algebraMap C.A _ a / algebraMap C.A _ b with hπ
  have hεπ : E.expansion π = HahnSeries.single 1 1 := by
    rw [hπ, map_div₀, expansion_algebraMap, expansion_algebraMap, hab, mul_div_cancel_right₀]
    exact (map_ne_zero_iff _ E.exp_injective).2 hb
  have hπ0 : π ≠ 0 := fun h => HahnSeries.single_ne_zero (a := (1 : ℤ)) (one_ne_zero (α := ℂ))
    (by rw [← hεπ, h, map_zero])
  have hπ1 : (E.expansion π).order = 1 := by rw [hεπ, HahnSeries.order_single one_ne_zero]
  have hπx : ord x π = 1 := by
    obtain ⟨u, hu0, hu⟩ := exists_ord_eq_one x
    have h1 := (hord hu0).2 (by omega)
    have h2 := (hord (inv_ne_zero hu0)).not.2 (by rw [ord_inv]; omega)
    have h3 := (hord hπ0).1 (by omega)
    have h4 := (hord (inv_ne_zero hπ0)).not.1 (by rw [hinv hπ0]; omega)
    have h5 := (hord (mul_ne_zero hu0 (inv_ne_zero hπ0))).1 (by
      rw [map_mul, HahnSeries.order_mul (hne hu0) (hne (inv_ne_zero hπ0)), hinv hπ0]
      rw [hinv hu0] at h2
      omega)
    rw [ord_mul x hu0 (inv_ne_zero hπ0), ord_inv] at h5
    rw [ord_inv] at h4
    omega
  refine ⟨this, x, π, E.expansion, hπx, ⟨hconst, fun f hf n hn => (hW f).1 hf n hn, hεπ⟩,
    E.expansion_algebraMap, ?_⟩
  have hreg (a : C.A) : algebraMap C.A _ a ∈ x.ring ↔ a ∈ C.i₁.range := by
    rw [hW, expansion_algebraMap, E.mem_range_iff]
  set τ := C.coordField (FractionRing C.A)
  have hτx : τ ∉ x.ring := fun h => by
    obtain ⟨b, hb⟩ := (hreg (C.i₀ C.t)).1 h
    obtain ⟨y, hy⟩ := exists_notMem_ring (C.transcendental_coordField (FractionRing C.A))
    exact hy ((y.ring.mem_or_inv_mem τ).elim id
      ((C.mem_range_iff₁ _ τ).1 ⟨b, congrArg (algebraMap C.A _) hb⟩ y))
  have hτy (y : Place ℂ (FractionRing C.A)) (hyx : y ≠ x) : τ ∈ y.ring := by
    by_contra hy
    have hyτ := (y.ring.mem_or_inv_mem τ).resolve_left hy
    have hxτ := (x.ring.mem_or_inv_mem τ).resolve_left hτx
    have htr : Transcendental ℂ τ⁻¹ := fun h =>
      have h' : IsAlgebraic ℂ τ := inv_inv τ ▸ h.inv
      C.transcendental_coordField _ h'
    obtain ⟨u, hu0, hu⟩ := exists_ord_eq_one y
    obtain ⟨f, hf, hf'⟩ := exists_strong_approximation htr {y} (by simpa using hyτ) fun _ => u⁻¹
    have hfy : f ∉ y.ring := fun h => by
      have h1 := sub_mem h (hf y (Finset.mem_singleton_self y))
      rw [sub_sub_cancel, mem_ring_iff y (inv_ne_zero hu0), ord_inv] at h1
      omega
    have hf0 : f ≠ 0 := fun h => hfy (h ▸ zero_mem _)
    have hτ0 : τ ≠ 0 := C.coordField_ne_zero _
    obtain ⟨b, hb⟩ := (C.mem_range_iff₁ _ (τ⁻¹ ^ (ord y f).natAbs * f)).2 fun z hz => by
      rcases eq_or_ne z y with rfl | hzy
      · refine mem_ring_of_ord_nonneg z ?_
        have h1 := ord_neg_of_notMem z hy
        rw [ord_mul z (pow_ne_zero _ (inv_ne_zero hτ0)) hf0, ← zpow_natCast, ord_zpow, ord_inv,
          Int.natCast_natAbs]
        nlinarith [neg_abs_le (ord z f), abs_nonneg (ord z f)]
      · exact mul_mem (pow_mem hz _) (hf' z hz (by simpa using hzy))
    have ha : algebraMap C.A (FractionRing C.A) (C.i₀ C.t ^ (ord y f).natAbs * C.i₁ b) = f := by
      rw [map_mul, map_pow, show algebraMap C.A _ (C.i₁ b) = _ from hb, ← mul_assoc, ← mul_pow,
        show algebraMap C.A _ (C.i₀ C.t) = τ from rfl, mul_inv_cancel₀ hτ0, one_pow, one_mul]
    obtain ⟨c, hc⟩ := (hreg _).1 (ha ▸ hf' x hxτ (by simpa using hyx.symm))
    exact hfy ((C.mem_range_iff₁ _ f).1 ⟨c, (congrArg (algebraMap C.A _) hc).trans ha⟩ y hyτ)
  exact fun f => ⟨fun h => (C.mem_range_iff₀ _ f).2 fun y hy => h y fun e => hτx (e ▸ hy),
    fun ha y hy => (C.mem_range_iff₀ _ f).1 ha y (hτy y hy)⟩

end ClassicalLanglands.Picard.TwoChartCurve.Disc
