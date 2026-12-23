import Canon.Lemmas.GukovManolescu.BorelExpansion

/-!
# Asymptotic expansions of Borel sums

The Borel sums of a power series along a ray have this series as their asymptotic expansion at
infinity, in the coordinate `u = 1 / |τ|`.  Exponentially small terms do not change it.

## Main results

* `Resurgence.StokesUnique.hasExpansion_of_hasBorelSumAlong`: Watson's lemma on a ray.
-/

open Complex Filter Set PowerSeries Asymptotics
open scoped Real Topology

noncomputable section

namespace Resurgence.StokesUnique

/-- `g` has the **asymptotic expansion** `f` in the powers of `c / u` as `u` tends to infinity. -/
def HasExpansion (c : ℂ) (g : ℝ → ℂ) (f : PowerSeries ℂ) : Prop :=
  ∀ N : ℕ, (fun u : ℝ => g u - ∑ k ∈ Finset.range N, coeff k f * (c / u) ^ k) =O[atTop]
    fun u : ℝ => u⁻¹ ^ N

variable {c : ℂ} {g : ℝ → ℂ} {f : PowerSeries ℂ}

/-- A function with an expansion that does not vanish is at least a power of `1 / u`. -/
theorem HasExpansion.exists_le_norm (hc : c ≠ 0) (h : HasExpansion c g f) (hf : f ≠ 0) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ u in atTop, C * u⁻¹ ^ m ≤ ‖g u‖ := by
  set m := f.order.toNat with hm
  have h1 : coeff m f ≠ 0 := coeff_order hf
  set a : ℝ := ‖coeff m f‖ * ‖c‖ ^ m with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨K, hK, hb⟩ := (h (m + 1)).exists_pos
  refine ⟨m, a / 2, half_pos ha0, ?_⟩
  filter_upwards [hb.bound, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * K / a)]
    with u hu hu0 hu1
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
    rw [coeff_of_lt_order_toNat i (Finset.mem_range.1 hi), zero_mul], zero_add] at hu
  have h2 : ‖coeff m f * (c / u) ^ m‖ = a * u⁻¹ ^ m := by
    rw [norm_mul, norm_pow, norm_div, norm_real, Real.norm_of_nonneg hu0.le, div_eq_mul_inv,
      mul_pow, ← mul_assoc]
  have h3 : K * ‖u⁻¹ ^ (m + 1)‖ ≤ a / 2 * u⁻¹ ^ m := by
    rw [Real.norm_of_nonneg (by positivity), pow_succ', ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ ha0] at hu1
    rw [← div_eq_mul_inv, div_le_iff₀ hu0]
    linarith
  have h4 := norm_sub_norm_le (coeff m f * (c / u) ^ m) (g u)
  rw [norm_sub_rev, h2] at h4
  linarith

/-- Functions with expansions have a common bound. -/
theorem exists_bound_of_hasExpansion {J : Type*} [Finite J] {s : J → ℝ → ℂ}
    {f : J → PowerSeries ℂ} (h : ∀ j, HasExpansion c (s j) (f j)) :
    ∃ V : ℝ, ∀ᶠ u in atTop, ∀ j, ‖s j u‖ ≤ V := by
  have h1 (j : J) : ∃ V : ℝ, ∀ᶠ u in atTop, ‖s j u‖ ≤ V := by
    obtain ⟨V, h⟩ := (h j 0).bound
    exact ⟨V, by simpa using h⟩
  choose V h using h1
  obtain ⟨M, hM⟩ := (finite_range V).bddAbove
  exact ⟨M, eventually_all.2 fun j => (h j).mono fun u hu => hu.trans (hM (mem_range_self j))⟩

/-- Exponentially small terms do not change the expansion. -/
theorem HasExpansion.of_norm_sub_le {g' : ℝ → ℂ} (h : HasExpansion c g f) {δ M : ℝ} (hδ : 0 < δ)
    (h' : ∀ᶠ u : ℝ in atTop, ‖g' u - g u‖ ≤ M * Real.exp (-(δ * u))) : HasExpansion c g' f := by
  intro N
  have h1 : (fun u : ℝ => Real.exp (-(δ * u))) =O[atTop] fun u : ℝ => u⁻¹ ^ N := by
    have h2 := (isLittleO_pow_exp_pos_mul_atTop (k := N) hδ).isBigO.inv_rev (by
      filter_upwards [eventually_gt_atTop 0] with u hu h0
      exact absurd h0 (pow_pos hu N).ne')
    simpa only [Real.exp_neg, inv_pow] using h2
  have h3 : (fun u => g' u - g u) =O[atTop] fun u : ℝ => Real.exp (-(δ * u)) :=
    .of_bound M (h'.mono fun u hu => hu.trans_eq (by rw [Real.norm_of_nonneg (Real.exp_pos _).le]))
  refine ((h3.trans h1).add (h N)).congr_left fun u => ?_
  ring

/-- If a function has finitely many small values, its positive values have a positive bound. -/
theorem exists_pos_le_of_finite {P : Type*} {f : P → ℝ} (hf : {p | f p ≤ 1}.Finite) :
    ∃ δ > 0, ∀ p, 0 < f p → δ ≤ f p := by
  rcases eq_empty_or_nonempty ({p | f p ≤ 1} ∩ {p | 0 < f p}) with he | he
  · exact ⟨1, one_pos, fun p hp => (not_le.1 fun h => notMem_empty p (he ▸ ⟨h, hp⟩)).le⟩
  · obtain ⟨p, hp, h⟩ := exists_min_image _ f (hf.inter_of_left _) he
    exact ⟨f p, hp.2, fun x hx => (le_total (f x) 1).elim (fun h1 => h x ⟨h1, hx⟩) hp.1.trans⟩

/-- The Borel sums on a ray have the series as their expansion (Watson's lemma). -/
theorem hasExpansion_of_hasBorelSumAlong {θ x : ℝ} (hx : 0 < Real.cos x) {s : ℝ → ℂ}
    (h : ∀ᶠ u : ℝ in atTop, HasBorelSumAlong f (u * Circle.exp (-θ) : ℂ)⁻¹ x (s u)) :
    HasExpansion (Circle.exp θ) s f := by
  intro N
  obtain ⟨u₀, h⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  have hu₀ : 0 < u₀ := (h u₀ le_rfl).2
  have hτ (u : ℝ) : (u * Circle.exp (-θ) : ℂ)⁻¹ = Circle.exp θ / u := by
    rw [mul_inv, ← Circle.coe_inv, ← Circle.exp_neg, neg_neg, div_eq_inv_mul]
  have h1 := AdditionalLemmas.BorelSum.isBigO_sub_sum hx (h u₀ le_rfl).1 (B := fun y => s (u₀ / y))
    (fun y hy => by
      have h2 := (h (u₀ / y) ((le_div_iff₀ hy.1).2 (by nlinarith [hy.2]))).1
      have h3 : (y : ℂ) * (u₀ * Circle.exp (-θ) : ℂ)⁻¹ =
          ((u₀ / y : ℝ) * Circle.exp (-θ) : ℂ)⁻¹ := by
        rw [hτ, hτ, ofReal_div, div_div_eq_mul_div, mul_div_assoc', mul_comm]
      rwa [h3]) N
  have h2 : Tendsto (fun u : ℝ => u₀ / u) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id,
      (eventually_gt_atTop 0).mono fun u hu => div_pos hu₀ hu⟩
  refine ((h1.comp_tendsto h2).congr' ?_ .rfl).trans ?_
  · filter_upwards [eventually_gt_atTop 0] with u hu
    simp only [Function.comp_apply]
    rw [div_div_cancel₀ hu₀.ne']
    congr 2 with k
    rw [hτ, ofReal_div]
    have : (u₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 hu₀.ne'
    field_simp
  · refine .of_bound (u₀ ^ N) (.of_forall fun u => ?_)
    simp [div_eq_mul_inv, mul_pow, abs_of_pos hu₀]

end Resurgence.StokesUnique
