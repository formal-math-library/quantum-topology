import Canon.Analysis.RationalSeries
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Rational functions given by expansions at infinity, and Mathlib's field of rational functions

A sequence stands for the rational function with that expansion at infinity, and
`FurtherNotions.IsExpansion` relates it to an element `f` of Mathlib's field `RatFunc ℂ`.

## Main results

* `FurtherNotions.IsExpansion.value_eq`: the values of the sequence are those of `f`.
* `FurtherNotions.IsExpansion.poles_eq`: its poles are the zeros of the denominator of `f`.
* `FurtherNotions.exists_isExpansion`: if some number is no pole of the sequence, there is such an `f`.
-/

open Polynomial Filter Topology Bornology
open LinearRecurrence (IsGeneratingPoly starProd)

namespace FurtherNotions

variable {c : ℕ → ℂ} {g : ℂ[X]} {u S : ℂ}

/-- The polynomial with the values of the numerator. -/
theorem exists_polynomial_numerator (c : ℕ → ℂ) (g : ℂ[X]) :
    ∃ P : ℂ[X], ∀ u, P.eval u = RationalSeries.numerator c g u :=
  ⟨g.sum fun k a => C a * ∑ r ∈ Finset.range k, X ^ (k - 1 - r) * C (c r), fun u => by
    simp [RationalSeries.numerator, Polynomial.sum, eval_finsetSum, mul_comm (c _)]⟩

/-- The product of a polynomial with a sequence is additive in the polynomial. -/
theorem starProd_add (p q : ℂ[X]) (c : ℕ → ℂ) :
    starProd (p + q) c = starProd p c + starProd q c :=
  sum_add_index _ _ _ (by simp) fun _ _ _ => add_smul _ _ _

/-- A polynomial times an expansion at infinity: the polynomial part and the rest. -/
theorem hasSum_starProd (hu : u ≠ 0) (h : HasSum (fun r => c r * u⁻¹ ^ (r + 1)) S) (g : ℂ[X]) :
    HasSum (fun s => starProd (X ^ s * g) c * u⁻¹ ^ (s + 1))
      (g.eval u * S - RationalSeries.numerator c g u) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    have hn : RationalSeries.numerator c (p + q) u =
        RationalSeries.numerator c p u + RationalSeries.numerator c q u :=
      sum_add_index _ _ _ (by simp) fun _ _ _ => add_smul _ _ _
    convert! hp.add hq using 1
    · funext s
      rw [mul_add, starProd_add, add_mul]
    · rw [hn, eval_add]
      ring
  | monomial k a =>
    have h1 := ((hasSum_nat_add_iff' k).2 h).mul_left (a * u ^ k)
    have hk : ∀ r, u ^ k * u⁻¹ ^ (r + k + 1) = u⁻¹ ^ (r + 1) := fun r => by
      rw [inv_pow, inv_pow, ← div_eq_mul_inv, div_eq_iff (by positivity), inv_mul_eq_div,
        eq_div_iff (by positivity)]
      ring
    convert! h1 using 1
    · funext s
      rw [X_pow_mul_monomial, starProd, sum_monomial_index _ _ (by simp), smul_eq_mul,
        ← hk, add_comm k s]
      ring
    · rw [eval_monomial, RationalSeries.numerator, sum_monomial_index _ _ (by simp), mul_sub,
        Finset.mul_sum, smul_eq_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      have : u ^ (k - 1 - r) = u ^ k * u⁻¹ ^ (r + 1) := by
        rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add]
        congr 1
        omega
      rw [smul_eq_mul, this]
      ring

/-- An expansion at infinity without constant term of a polynomial is zero, and so is the
polynomial. -/
theorem eq_zero_of_hasSum {d : ℕ → ℂ} {Q : ℂ[X]}
    (h : ∀ᶠ u in cobounded ℂ, HasSum (fun s => d s * u⁻¹ ^ (s + 1)) (Q.eval u)) :
    Q = 0 ∧ ∀ s, d s = 0 := by
  let e : ℕ → ℂ := fun n => n.casesOn 0 d
  let p := FormalMultilinearSeries.ofScalars ℂ e
  obtain ⟨v, hv, hv0⟩ := (h.and (eventually_ne_cobounded 0)).exists
  have hrad : 0 < p.radius := by
    obtain ⟨B, hB⟩ := hv.summable.tendsto_atTop_zero.norm.bddAbove_range
    refine lt_of_lt_of_le (ENNReal.coe_pos.2 (nnnorm_pos.2 (inv_ne_zero hv0)))
      (p.le_radius_of_bound (max B 0) fun n => ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, coe_nnnorm, ← norm_pow, ← norm_mul]
    rcases n with _ | n
    · simp [e]
    · exact (hB ⟨n, rfl⟩).trans (le_max_left _ _)
  have hp : HasFPowerSeriesAt p.sum p 0 :=
    (FormalMultilinearSeries.hasFPowerSeriesOnBall p hrad).hasFPowerSeriesAt
  have hzero : p.sum 0 = 0 := by
    refine (tsum_congr fun n => ?_).trans tsum_zero
    rw [FormalMultilinearSeries.ofScalars_apply_eq]
    rcases n with _ | n <;> simp [e]
  have hQ : ∀ᶠ u in cobounded ℂ, p.sum u⁻¹ = Q.eval u := by
    filter_upwards [h] with u hu
    have h1 : HasSum (fun n => e n * u⁻¹ ^ n) (Q.eval u) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [e] using hu
    rw [← h1.tsum_eq]
    exact tsum_congr fun n => FormalMultilinearSeries.ofScalars_apply_eq _ _ _
  have hlim : Tendsto (fun u => Q.eval u) (cobounded ℂ) (𝓝 0) := by
    have := (hp.continuousAt.tendsto.comp tendsto_inv₀_cobounded).congr' hQ
    rwa [hzero] at this
  have hQ0 : Q = 0 := by
    by_contra hne
    rcases lt_or_ge 0 Q.degree with hd | hd
    · exact not_tendsto_nhds_of_tendsto_atTop
        (Q.tendsto_norm_atTop hd tendsto_norm_cobounded_atTop) _ hlim.norm
    · rw [eq_C_of_degree_le_zero hd] at hlim hne
      simp only [eval_C] at hlim
      exact hne (by rw [tendsto_nhds_unique tendsto_const_nhds hlim, C_0])
  refine ⟨hQ0, fun s => ?_⟩
  have hev : p.sum =ᶠ[𝓝 0] 0 := by
    rw [← nhdsNE_sup_pure, EventuallyEq, eventually_sup]
    refine ⟨?_, hzero⟩
    filter_upwards [tendsto_inv₀_nhdsNE_zero.eventually hQ] with T hT
    rwa [inv_inv, hQ0, eval_zero] at hT
  have := (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).1 (hp.eq_zero_of_eventually hev)
  exact congrFun this (s + 1)

/-- `c` is the expansion at infinity of the rational function `f`. -/
def IsExpansion (c : ℕ → ℂ) (f : RatFunc ℂ) : Prop :=
  ∀ᶠ u in cobounded ℂ, HasSum (fun r => c r * u⁻¹ ^ (r + 1)) (f.eval (RingHom.id ℂ) u)

/-- A polynomial that is not zero has no zero near infinity. -/
theorem eventually_eval_ne_zero (hg : g ≠ 0) : ∀ᶠ u in cobounded ℂ, g.eval u ≠ 0 :=
  isBounded_def.1 (finite_setOfPred_isRoot hg).isBounded

variable {f : RatFunc ℂ}

/-- The denominator of a rational function generates its expansion at infinity, and the numerator
is the product of the two. -/
theorem IsExpansion.isGeneratingPoly_denom (h : IsExpansion c f) :
    IsGeneratingPoly f.denom c ∧ ∀ u, RationalSeries.numerator c f.denom u = f.num.eval u := by
  obtain ⟨P, hP⟩ := exists_polynomial_numerator c f.denom
  have key : f.num - P = 0 ∧ ∀ s, starProd (X ^ s * f.denom) c = 0 := by
    refine eq_zero_of_hasSum ?_
    filter_upwards [h, eventually_ne_cobounded 0, eventually_eval_ne_zero f.denom_ne_zero]
      with u h1 h2 h3
    convert! hasSum_starProd h2 h1 f.denom using 1
    rw [eval_sub, hP, RatFunc.eval, eval₂_id, eval₂_id, mul_div_cancel₀ _ h3]
  exact ⟨key.2, fun u => by rw [← hP, sub_eq_zero.1 key.1]⟩

/-- A polynomial that generates the expansion of `f` is a denominator of `f`. -/
theorem IsExpansion.eval_mul_num (h : IsExpansion c f) (hg : IsGeneratingPoly g c) (u : ℂ) :
    g.eval u * f.num.eval u = RationalSeries.numerator c g u * f.denom.eval u := by
  obtain ⟨P, hP⟩ := exists_polynomial_numerator c g
  have key : g * f.num - P * f.denom = 0 := by
    by_contra hne
    obtain ⟨v, h1, h2, h3, h4⟩ := (h.and ((eventually_ne_cobounded 0).and
      ((eventually_eval_ne_zero f.denom_ne_zero).and (eventually_eval_ne_zero hne)))).exists
    have h5 := hasSum_starProd h2 h1 g
    simp only [hg _, zero_mul] at h5
    have h6 := sub_eq_zero.1 (hasSum_zero.unique h5).symm
    rw [RatFunc.eval, eval₂_id, eval₂_id, ← hP, ← mul_div_assoc, div_eq_iff h3] at h6
    exact h4 (by rw [eval_sub, eval_mul, eval_mul, h6, sub_self])
  rw [← hP, ← eval_mul, ← eval_mul, sub_eq_zero.1 key]

/-- Agreement with Mathlib. The poles of the rational function with expansion `c` at infinity are
the zeros of its denominator in lowest terms. -/
theorem IsExpansion.poles_eq (h : IsExpansion c f) :
    RationalSeries.poles c = {a | f.denom.eval a = 0} := by
  ext a
  refine ⟨fun ha => ha _ h.isGeneratingPoly_denom.1, fun ha g hg => ?_⟩
  have h1 := h.eval_mul_num hg a
  rw [show f.denom.eval a = 0 from ha, mul_zero, mul_eq_zero] at h1
  refine h1.resolve_right fun h2 => ?_
  obtain ⟨x, y, hxy⟩ := f.isCoprime_num_denom
  have h3 := congrArg (eval a) hxy
  rw [eval_add, eval_mul, eval_mul, h2, show f.denom.eval a = 0 from ha] at h3
  simp at h3

/-- Agreement with Mathlib. The value of the rational function with expansion `c` at infinity is the
value of the element of `RatFunc ℂ`, at every number. -/
theorem IsExpansion.value_eq (h : IsExpansion c f) (u : ℂ) :
    RationalSeries.value c u = f.eval (RingHom.id ℂ) u := by
  rw [RatFunc.eval, eval₂_id, eval₂_id, RationalSeries.value]
  split_ifs with hex
  · obtain ⟨h1, h2⟩ := hex.choose_spec
    have h3 : f.denom.eval u ≠ 0 := fun h0 =>
      h2 ((h.poles_eq ▸ h0 : u ∈ RationalSeries.poles c) _ h1)
    rw [smul_eq_mul, inv_mul_eq_div, div_eq_div_iff h2 h3, ← h.eval_mul_num h1, mul_comm]
  · have h0 : f.denom.eval u = 0 := by
      by_contra h0
      exact hex ⟨_, h.isGeneratingPoly_denom.1, h0⟩
    rw [h0, div_zero]

/-- The product of a shifted polynomial with a sequence, by coefficients. -/
theorem starProd_X_pow_mul (g : ℂ[X]) (c : ℕ → ℂ) (i : ℕ) :
    starProd (X ^ i * g) c = ∑ k ∈ Finset.range (g.natDegree + 1), g.coeff k * c (i + k) := by
  rw [← sum_over_range g (f := fun k a => a * c (i + k)) (by simp)]
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, starProd_add, hp, hq, sum_add_index _ _ _ (by simp) fun _ _ _ => add_mul _ _ _]
  | monomial k a =>
    rw [X_pow_mul_monomial, starProd, sum_monomial_index _ _ (by simp),
      sum_monomial_index _ _ (by simp), smul_eq_mul, add_comm]

/-- A sequence with a generating polynomial grows at most like a geometric one. -/
theorem exists_norm_le_of_isGeneratingPoly (hg : IsGeneratingPoly g c) (h0 : g ≠ 0) :
    ∃ B R : ℝ, 1 ≤ R ∧ ∀ r, ‖c r‖ ≤ B * R ^ r := by
  set m := g.natDegree with hm
  have ha : g.coeff m ≠ 0 := leadingCoeff_ne_zero.2 h0
  set A : ℝ := ∑ k ∈ Finset.range m, ‖g.coeff k / g.coeff m‖
  set B : ℝ := ∑ k ∈ Finset.range m, ‖c k‖
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨B, 1 + A, le_add_of_nonneg_right hA, fun r => ?_⟩
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases lt_or_ge r m with hr | hr
    · exact (Finset.single_le_sum (f := fun k => ‖c k‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.2 hr)).trans
          (le_mul_of_one_le_right hB (one_le_pow₀ (le_add_of_nonneg_right hA)))
    · have h1 : c r = -∑ k ∈ Finset.range m, g.coeff k / g.coeff m * c (r - m + k) := by
        have h2 := hg (r - m)
        rw [starProd_X_pow_mul, ← hm, Finset.sum_range_succ, Nat.sub_add_cancel hr] at h2
        rw [eq_neg_iff_add_eq_zero, ← mul_right_inj' ha, mul_zero, ← h2, mul_add, Finset.mul_sum,
          add_comm]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by field_simp
      rw [h1, norm_neg]
      refine (norm_sum_le _ _).trans ?_
      rcases r with _ | r
      · rw [Nat.le_zero.1 hr]
        simpa using hB
      calc ∑ k ∈ Finset.range m, ‖g.coeff k / g.coeff m * c (r + 1 - m + k)‖
          ≤ ∑ k ∈ Finset.range m, ‖g.coeff k / g.coeff m‖ * (B * (1 + A) ^ r) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_range] at hk
            rw [norm_mul]
            gcongr
            refine (ih _ (by omega)).trans ?_
            gcongr
            · exact le_add_of_nonneg_right hA
            · omega
        _ = A * (B * (1 + A) ^ r) := by rw [← Finset.sum_mul]
        _ ≤ (1 + A) * (B * (1 + A) ^ r) := by gcongr; linarith
        _ = B * (1 + A) ^ (r + 1) := by ring

/-- Agreement with Mathlib. A sequence for which some number is no pole is the expansion at infinity
of an element of `RatFunc ℂ`. -/
theorem exists_isExpansion (h : RationalSeries.poles c ≠ Set.univ) :
    ∃ f : RatFunc ℂ, IsExpansion c f := by
  obtain ⟨a, ha⟩ := (Set.ne_univ_iff_exists_notMem _).1 h
  simp only [RationalSeries.poles, Set.mem_ofPred_eq, not_forall] at ha
  obtain ⟨g, hg, hga⟩ := ha
  have h0 : g ≠ 0 := fun h => hga (by rw [h, eval_zero])
  obtain ⟨P, hP⟩ := exists_polynomial_numerator c g
  obtain ⟨B, R, hR, hB⟩ := exists_norm_le_of_isGeneratingPoly hg h0
  let f : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) g
  refine ⟨f, ?_⟩
  have hf : f.num * g = P * f.denom := by
    refine RatFunc.algebraMap_injective ℂ ?_
    rw [map_mul, map_mul, ← div_eq_div_iff (RatFunc.algebraMap_ne_zero f.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero h0), f.num_div_denom]
  filter_upwards [eventually_ne_cobounded 0, eventually_eval_ne_zero h0,
    eventually_eval_ne_zero f.denom_ne_zero,
    tendsto_norm_cobounded_atTop.eventually_gt_atTop R] with u h1 h2 h3 h4
  have hu : 0 < ‖u‖ := norm_pos_iff.2 h1
  have hs : Summable fun r => c r * u⁻¹ ^ (r + 1) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one
      (div_nonneg (zero_le_one.trans hR) hu.le) ((div_lt_one hu).2 h4)).mul_left (B / ‖u‖))
      fun r => ?_
    rw [norm_mul, norm_pow, norm_inv]
    refine (mul_le_mul_of_nonneg_right (hB r) (by positivity)).trans_eq ?_
    rw [inv_pow, div_pow, pow_succ]
    field_simp
  have h5 := hasSum_starProd h1 hs.hasSum g
  simp only [hg _, zero_mul] at h5
  have h6 := sub_eq_zero.1 (hasSum_zero.unique h5).symm
  have h7 := congrArg (eval u) hf
  rw [eval_mul, eval_mul, hP, ← h6] at h7
  convert! hs.hasSum using 1
  rw [RatFunc.eval, eval₂_id, eval₂_id, div_eq_iff h3]
  exact mul_right_cancel₀ h2 (h7.trans (by ring))

end FurtherNotions
