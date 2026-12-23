/-
Stokes constants and connection formulas of a family with one line of singular points.
-/
import Canon.Lemmas.ComplementaryLemmas.StirlingStokes
import Canon.Lemmas.KnotResurgence.RayIntegral
import Canon.Lemmas.FurtherProofs.StokesIntegrality.Ambiguity

/-!
# Stokes matrices are automorphisms across half-planes

The singular points of a family with a lattice of singularities lie on vertical lines, so their rays
accumulate at the imaginary axis unless they all lie on it.  In this case the sums of the family
jump on the two halves of the axis only, and its Stokes constants are the coefficients of the
connection formulas across the upper and the lower half-plane.

## Main results

* `PowerSeries.exists_hasSum_horodisc`: the sum of an exponential series on the axis of a horodisc
  is its sum on a smaller horodisc.
* `Resurgence.ExponentialFamily.isStokesData_iff_hasHalfPlaneJump`: the Stokes constants by the
  connection formulas.
-/

open Complex Filter Set Metric
open scoped Real Topology

namespace PowerSeries

variable {P J : Type*} [Finite J] {ε R r : ℝ}

theorem axis_mem_horodisc_iff (hε : |ε| = 1) {t : ℝ} (ht : 0 < t) :
    R * normSq (t * (ε * I)) < ε * ((t : ℂ) * (ε * I)).im ↔ R * t < 1 := by
  have hε2 : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have h1 : normSq ((t : ℂ) * (ε * I)) = t * t := by
    rw [normSq_mul, normSq_mul, normSq_ofReal, normSq_ofReal, normSq_I, mul_one, hε2, mul_one]
  have h2 : ((t : ℂ) * (ε * I)).im = t * ε := by simp
  rw [h1, h2, show ε * (t * ε) = t by linear_combination t * hε2, ← mul_assoc]
  exact mul_lt_iff_lt_one_left ht

theorem tendsto_axis (hε : |ε| = 1) (t : ℝ) :
    Tendsto (fun t : ℝ => (t : ℂ) * (ε * I)) (𝓝[≠] t) (𝓝[≠] (t * (ε * I))) := by
  have h0 : (ε * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 fun h => by simp [h] at hε) I_ne_zero
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun u hu h => hu ?_⟩
  · exact (Continuous.tendsto (by fun_prop) t).mono_left nhdsWithin_le_nhds
  · exact ofReal_injective (mul_right_cancel₀ h0 h)

open Classical in
/-- An exponential series with finitely many analytic functions as coefficients that has a given sum
on the axis of a horodisc has this sum on a smaller horodisc. -/
theorem exists_hasSum_horodisc {j : P → J} {ι c : P → ℂ} {b : J → ℂ → ℂ} {a : ℂ → ℂ} (hR : 0 < R)
    (hε : |ε| = 1) (hι : ∀ p, (ι p).re = 0) (hc : ∀ p, c p ≠ 0 → 0 ≤ ε * (ι p).im)
    (hb : ∀ j, DifferentiableOn ℂ (b j) {τ | R * normSq τ < ε * τ.im})
    (ha : DifferentiableOn ℂ a {τ | R * normSq τ < ε * τ.im}) (hr : 0 < r)
    (h : ∀ t : ℝ, t ∈ Ioo 0 r → HasSum
      (fun p => c p * cexp (-ι p / (t * (ε * I))) * b (j p) (t * (ε * I))) (a (t * (ε * I)))) :
    ∃ R' ≥ R, ∀ τ, R' * normSq τ < ε * τ.im →
      HasSum (fun p => c p * cexp (-ι p / τ) * b (j p) τ) (a τ) := by
  have hε2 : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  set U : Set ℂ := {τ | R * normSq τ < ε * τ.im} with hU
  have hUo : IsOpen U := isOpen_horodisc ε R
  have hUc : IsPreconnected U := (convex_horodisc hR.le).isPreconnected
  have hbN (i : J) : AnalyticOnNhd ℂ (b i) U := (hb i).analyticOnNhd hUo
  have hm : 0 < min r (1 / R) := lt_min hr (one_div_pos.2 hR)
  -- a point of the axis at which the coefficients that do not vanish identically are not zero
  have haxis {t : ℝ} (ht : t ∈ Ioo 0 (min r (1 / R))) : (t * (ε * I) : ℂ) ∈ U :=
    (axis_mem_horodisc_iff hε ht.1).2 (by
      have := (lt_div_iff₀ hR).1 (ht.2.trans_le (min_le_right _ _))
      linarith)
  obtain ⟨t₀, ht₀, hb₀⟩ : ∃ t₀ ∈ Ioo 0 (min r (1 / R)), ∀ i, EqOn (b i) 0 U ∨
      b i (t₀ * (ε * I)) ≠ 0 := by
    obtain ⟨t₁, h1, h2⟩ := exists_between hm
    have h3 (i : J) : ∀ᶠ t : ℝ in 𝓝[≠] t₁, EqOn (b i) 0 U ∨ b i (t * (ε * I)) ≠ 0 := by
      rcases (hbN i _ (haxis ⟨h1, h2⟩)).eventually_eq_zero_or_eventually_ne_zero with h | h
      · exact .of_forall fun _ => .inl
          ((hbN i).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc (haxis ⟨h1, h2⟩) h)
      · exact ((tendsto_axis hε t₁).eventually h).mono fun _ => .inr
    obtain ⟨t₀, h4, h5⟩ := ((eventually_all.2 h3).and
      (nhdsWithin_le_nhds (Ioo_mem_nhds h1 h2))).exists
    exact ⟨t₀, h5, h4⟩
  have ht₀r : t₀ < r := ht₀.2.trans_le (min_le_left _ _)
  have hRt : R ≤ 1 / t₀ := by
    rw [le_div_iff₀ ht₀.1]
    have := (lt_div_iff₀ hR).1 (ht₀.2.trans_le (min_le_right _ _))
    linarith
  have hsub {τ : ℂ} (hτ : 1 / t₀ * normSq τ < ε * τ.im) : τ ∈ U :=
    (mul_le_mul_of_nonneg_right hRt (normSq_nonneg τ)).trans_lt hτ
  set c' : P → ℂ := fun p => if EqOn (b (j p)) 0 U then 0 else c p with hc'
  set u : P → ℝ := fun p => ‖c' p‖ * Real.exp (-(ε * (ι p).im / t₀)) with hu
  have hre (p : P) (τ : ℂ) : (-ι p / τ).re = -(ε * (ι p).im * (ε * τ.im / normSq τ)) := by
    rw [div_re, neg_re, hι, neg_im]
    linear_combination (ι p).im * τ.im / normSq τ * hε2
  have hsum : Summable u := by
    obtain ⟨M, hM⟩ := (finite_range fun i => ‖b i (t₀ * (ε * I))‖⁻¹).bddAbove
    refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
      ((h t₀ ⟨ht₀.1, ht₀r⟩).summable.norm.mul_left M)
    have hMp : ‖b (j p) (t₀ * (ε * I))‖⁻¹ ≤ M := hM (mem_range_self (j p))
    have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ _).trans hMp
    by_cases h0 : EqOn (b (j p)) 0 U
    · simp only [hu, hc', if_pos h0, norm_zero, zero_mul]
      positivity
    · have h1 := (hb₀ (j p)).resolve_left h0
      have h2 : 1 ≤ M * ‖b (j p) (t₀ * (ε * I))‖ := by
        rw [← inv_le_iff_one_le_mul₀ (norm_pos_iff.2 h1)]
        exact hMp
      have h3 : ‖cexp (-ι p / (t₀ * (ε * I)))‖ = Real.exp (-(ε * (ι p).im / t₀)) := by
        rw [norm_exp, hre]
        have h4 : normSq ((t₀ : ℂ) * (ε * I)) = t₀ * t₀ := by
          rw [normSq_mul, normSq_mul, normSq_ofReal, normSq_ofReal, normSq_I, mul_one, hε2, mul_one]
        have h5 : ((t₀ : ℂ) * (ε * I)).im = t₀ * ε := by simp
        rw [h4, h5, mul_left_comm ε t₀, hε2, mul_one]
        congr 1
        field_simp
      simp only [hu, hc', if_neg h0]
      rw [norm_mul, norm_mul, h3]
      nlinarith [mul_nonneg (norm_nonneg (c p)) (Real.exp_pos (-(ε * (ι p).im / t₀))).le]
  have hT {τ : ℂ} (hτ : 1 / t₀ * normSq τ < ε * τ.im) (p : P) :
      ‖c p * cexp (-ι p / τ) * b (j p) τ‖ ≤ u p * ‖b (j p) τ‖ := by
    by_cases h0 : EqOn (b (j p)) 0 U
    · rw [h0 (hsub hτ)]
      simp
    · rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simp only [hu, hc', if_neg h0]
      by_cases h1 : c p = 0
      · simp [h1]
      · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [norm_exp, hre]
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ (hc p h1)
        have h2 : 0 < normSq τ := normSq_pos.2 fun h => by simp [h] at hτ
        rw [le_div_iff₀ h2]
        exact hτ.le
  have hQ : DifferentiableOn ℂ (fun τ => ∑' p, c p * cexp (-ι p / τ) * b (j p) τ)
      {τ | 1 / t₀ * normSq τ < ε * τ.im} := by
    intro τ₀ hτ₀
    obtain ⟨B, hB⟩ := (finite_range fun i => ‖b i τ₀‖).bddAbove
    have h1 (i : J) : ∀ᶠ τ in 𝓝 τ₀, ‖b i τ‖ < B + 1 :=
      (hbN i _ (hsub hτ₀)).continuousAt.norm.eventually_lt continuousAt_const
        ((hB (mem_range_self i)).trans_lt (lt_add_one B))
    have h0 : ∀ᶠ τ in 𝓝 τ₀, 1 / t₀ * normSq τ < ε * τ.im := (isOpen_horodisc _ _).mem_nhds hτ₀
    obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h0.and (eventually_all.2 h1))
    refine ((differentiableOn_tsum_of_summable_norm (hsum.mul_right (B + 1)) (fun p τ hτ => ?_)
      isOpen_ball fun p τ hτ => ?_).differentiableAt (ball_mem_nhds τ₀ hρ)).differentiableWithinAt
    · have h3 : τ ≠ 0 := fun h => by simpa [h] using (h2 τ hτ).1
      have h4 : DifferentiableAt ℂ (fun τ => -ι p / τ) τ :=
        (differentiableAt_const _).div differentiableAt_id h3
      exact ((h4.cexp.const_mul (c p)).mul
        (hbN _ _ (hsub (h2 τ hτ).1)).differentiableAt).differentiableWithinAt
    · exact (hT (h2 τ hτ).1 p).trans
        (mul_le_mul_of_nonneg_left ((h2 τ hτ).2 (j p)).le (by positivity))
  refine ⟨1 / t₀, hRt, fun τ hτ => ?_⟩
  have hsτ : Summable fun p => c p * cexp (-ι p / τ) * b (j p) τ := by
    obtain ⟨B, hB⟩ := (finite_range fun i => ‖b i τ‖).bddAbove
    exact .of_norm_bounded (hsum.mul_right B) fun p => (hT hτ p).trans
      (mul_le_mul_of_nonneg_left (hB (mem_range_self (j p))) (by positivity))
  have ht₀' : (0 : ℝ) < 1 / t₀ := one_div_pos.2 ht₀.1
  have hz : ((t₀ / 2 : ℝ) * (ε * I) : ℂ) ∈ {τ : ℂ | 1 / t₀ * normSq τ < ε * τ.im} :=
    (axis_mem_horodisc_iff hε (half_pos ht₀.1)).2 (by
      have := ht₀.1
      field_simp
      norm_num)
  have heq := (hQ.analyticOnNhd (isOpen_horodisc ε (1 / t₀))).eqOn_of_preconnected_of_frequently_eq
    ((ha.mono fun _ => hsub).analyticOnNhd (isOpen_horodisc ε (1 / t₀)))
    (convex_horodisc ht₀'.le).isPreconnected hz ((tendsto_axis hε _).frequently
      (Eventually.frequently ?_))
  · exact (heq hτ) ▸ hsτ.hasSum
  · refine nhdsWithin_le_nhds ?_
    filter_upwards [Ioo_mem_nhds (half_pos ht₀.1) (half_lt_self ht₀.1)] with t ht
    exact (h t ⟨ht.1, ht.2.trans ht₀r⟩).tsum_eq

end PowerSeries

namespace Resurgence.ExponentialFamily

open PowerSeries
open ComplementaryLemmas.StirlingStokes (hasLateralLimit_of_eventually)
open FurtherProofs.StokesIntegrality (eq_of_hasLateralLimit)

variable {J : Type*} (F : ExponentialFamily J)

open Classical in
/-- With all singular points on one line through the origin, no chain has two steps. -/
theorem stokesMatrix_of_re_eq_zero (hι : ∀ σ σ' k, (F.singularPoint σ σ' k).re = 0)
    (S : J → J → ℤ → ℂ) (H : Set ℂ) (σ σ' : J) (n : ℤ) :
    F.stokesMatrix S H σ σ' n = (if σ = σ' ∧ n = 0 then 1 else 0) +
      if F.singularPoint σ σ' n ∈ H then S σ σ' n else 0 := by
  have h1 : F.IsChain H σ σ' n [] ↔ σ = σ' ∧ n = 0 := by
    simp [ExponentialFamily.IsChain, eq_comm]
  have h2 (p : J × ℤ) :
      F.IsChain H σ σ' n [p] ↔ p = (σ', n) ∧ F.singularPoint σ p.1 p.2 ∈ H := by
    simp [ExponentialFamily.IsChain, Prod.ext_iff, and_assoc]
  have h3 (p q : J × ℤ) (c : List (J × ℤ)) : ¬ F.IsChain H σ σ' n (p :: q :: c) := fun h => by
    have h4 := List.rel_of_pairwise_cons h.2.2.2 List.mem_cons_self
    simp [hι] at h4
  have hsub : Function.support (indicator {c | F.IsChain H σ σ' n c} (chainProduct S σ)) ⊆
      (({[], [(σ', n)]} : Finset (List (J × ℤ))) : Set (List (J × ℤ))) := by
    intro c hc
    have hc := (indicator_apply_ne_zero.1 hc).1
    rcases c with - | ⟨p, - | ⟨q, c⟩⟩
    · simp
    · simp [((h2 p).1 hc).1]
    · exact absurd hc (h3 p q c)
  rw [stokesMatrix, finsum_mem_def, finsum_eq_sum_of_support_subset _ hsub,
    Finset.sum_pair (by simp)]
  simp only [indicator_apply, mem_ofPred_eq, h1, h2, chainProduct, true_and, mul_one]

variable {F} {S M : J → J → ℤ → ℂ} {ε : ℝ}

open Classical in
/-- The sum with the unit matrix. -/
theorem hasSum_one_add_iff {σ : J} {c : J → ℤ → ℂ}
    (hM : ∀ σ' n, M σ σ' n = (if σ = σ' ∧ n = 0 then 1 else 0) + c σ' n) {τ x : ℂ} {b : J → ℂ} :
    HasSum (fun p : J × ℤ => M σ p.1 p.2 * cexp (-F.singularPoint σ p.1 p.2 / τ) * b p.1) x ↔
      HasSum (fun p : J × ℤ => c p.1 p.2 * cexp (-F.singularPoint σ p.1 p.2 / τ) * b p.1)
        (x - b σ) := by
  have h1 := hasSum_ite_eq ((σ, 0) : J × ℤ) (b σ)
  have h2 (p : J × ℤ) : M σ p.1 p.2 * cexp (-F.singularPoint σ p.1 p.2 / τ) * b p.1 =
      (if p = (σ, 0) then b σ else 0) +
        c p.1 p.2 * cexp (-F.singularPoint σ p.1 p.2 / τ) * b p.1 := by
    rw [hM, add_mul, add_mul]
    congr 1
    by_cases h : p = (σ, 0)
    · subst h
      simp [singularPoint]
    · rw [if_neg h, if_neg fun h' => h (Prod.ext h'.1.symm h'.2), zero_mul, zero_mul]
  simp only [h2]
  exact ⟨fun h => by simpa using h.sub h1, fun h => by simpa using h1.add h⟩

/-- The sum over the singular points of a ray of the line. -/
theorem hasSum_onRay_iff (hι : ∀ σ σ' k, (F.singularPoint σ σ' k).re = 0) {σ : J} {θ : ℝ}
    (hθ : Real.cos θ = 0) {f : J × ℤ → ℂ} {x : ℂ} :
    HasSum (fun p : F.onRay σ θ => f p) x ↔ HasSum
      (fun p => if 0 < Real.sin θ * (F.singularPoint σ p.1 p.2).im then f p else 0) x := by
  have hs : Real.sin θ * Real.sin θ = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have h (p : J × ℤ) : p ∈ F.onRay σ θ ↔ 0 < Real.sin θ * (F.singularPoint σ p.1 p.2).im := by
    constructor
    · rintro ⟨t, ht, h⟩
      rw [h, im_ofReal_mul, LogLaplace.im_circle, mul_left_comm, hs, mul_one]
      exact ht
    · refine fun h => ⟨_, h, Complex.ext ?_ ?_⟩
      · rw [hι, re_ofReal_mul, LogLaplace.re_circle, hθ, mul_zero]
      · rw [im_ofReal_mul, LogLaplace.im_circle]
        linear_combination -(F.singularPoint σ p.1 p.2).im * hs
  classical
  refine hasSum_subtype_iff_indicator.trans (iff_of_eq (congrArg (HasSum · x) (funext fun p => ?_)))
  simp only [indicator_apply, h]

/-- The connection formula across a half-plane is a jump of the sums on its axis. -/
theorem exists_hasHalfPlaneJump_iff [Finite J] {A θ : ℝ} (hA0 : 0 ≤ A)
    (hι : ∀ σ σ' k, (F.singularPoint σ σ' k).re = 0)
    (hF : ∀ σ, ∀ s : ℝ, |s| = 1 → ∃ g : ℂ → ℂ, HasFPowerSeriesAt g (borelSeries (F.series σ)) 0 ∧
      ∀ b : ℝ, ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ b * (s * z.re) →
        AnalyticAt ℂ g z ∧ ‖g z‖ ≤ C * Real.exp (A * ‖z‖))
    (hε : |ε| = 1) (hθ : ∀ α ∈ Ioo (θ - π / 2) θ, 0 < ε * Real.cos α)
    (hθ' : ∀ α ∈ Ioo (θ + π - π / 2) (θ + π), 0 < -ε * Real.cos α)
    (hM : ∀ σ σ' n, M σ σ' n = (open Classical in if σ = σ' ∧ n = 0 then 1 else 0) +
      if 0 < ε * (F.singularPoint σ σ' n).im then S σ σ' n else 0) :
    (∃ R > 0, F.HasHalfPlaneJump M θ {τ | R * normSq τ < ε * τ.im}) ↔
      ∃ r > (0 : ℝ), ∀ t ∈ Ioo 0 r, ∃ upper lower : J → ℂ,
        (∀ σ, (F.series σ).HasLateralLimit (t * (ε * I)) (𝓝[>] 0) (upper σ) ∧
          (F.series σ).HasLateralLimit (t * (ε * I)) (𝓝[<] 0) (lower σ)) ∧
        ∀ σ, HasSum (fun p : J × ℤ =>
          (if 0 < ε * (F.singularPoint σ p.1 p.2).im then S σ p.1 p.2 else 0) *
            cexp (-F.singularPoint σ p.1 p.2 / (t * (ε * I))) * lower p.1) (upper σ - lower σ) := by
  have hε2 : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have hA1 : 0 < A + 1 := by linarith
  have hcos {α s : ℝ} (h : 0 < s * Real.cos α) : Real.cos α ≠ 0 := fun h' => by simp [h'] at h
  have hex (σ : J) (s : ℝ) (hs : |s| = 1) := exists_horodiscSum hA0 (hF σ s hs).choose_spec.2
    (hF σ s hs).choose_spec.1 hs hε (lt_add_one A).le
  choose B hBd hB using fun σ => hex σ ε hε
  choose N hNd hN using fun σ => hex σ (-ε) (by rwa [abs_neg])
  have hmono {R R' : ℝ} (h : R ≤ R') :
      {τ : ℂ | R' * normSq τ < ε * τ.im} ⊆ {τ : ℂ | R * normSq τ < ε * τ.im} := fun τ hτ =>
    (mul_le_mul_of_nonneg_right h (normSq_nonneg τ)).trans_lt hτ
  have hcm {f : PowerSeries ℂ} {θ : ℝ} {U V : Set ℂ} {G : ℂ → ℂ} (h : f.ContinuesSumsBelow θ U G)
      (hV : V ⊆ U) : f.ContinuesSumsBelow θ V G := by
    obtain ⟨h1, δ, hδ, h2⟩ := h
    refine ⟨h1.mono hV, δ, hδ, fun α hα η hη => ?_⟩
    obtain ⟨r, hr, h3⟩ := h2 α hα η hη
    exact ⟨r, hr, fun τ hτ => h3 τ (hV hτ)⟩
  have hBc (σ : J) := continuesSumsBelow_horodisc hA0 (hBd σ) (hB σ) hθ
  have hNc (σ : J) := continuesSumsBelow_horodisc hA0 (hNd σ) (hN σ) hθ'
  -- on the axis the two functions are the lateral limits
  have hlim {t : ℝ} (ht : t ∈ Ioo 0 (1 / (A + 1))) (σ : J) :
      (F.series σ).HasLateralLimit (t * (ε * I)) (𝓝[>] 0) (N σ (t * (ε * I))) ∧
        (F.series σ).HasLateralLimit (t * (ε * I)) (𝓝[<] 0) (B σ (t * (ε * I))) := by
    have h1 : (A + 1) * t < 1 := by
      have := (lt_div_iff₀ hA1).1 ht.2
      linarith
    have hU := (axis_mem_horodisc_iff hε ht.1).2 h1
    have h2 : ‖(t * (ε * I) : ℂ)‖ = t := by
      rw [norm_mul, norm_mul, norm_I, norm_real, norm_real, Real.norm_eq_abs ε, hε,
        Real.norm_of_nonneg ht.1.le, mul_one, mul_one]
    have h3 : ∀ᶠ x in 𝓝 (0 : ℝ), A * ‖(t * (ε * I) : ℂ)‖ < Real.cos x := by
      refine continuousAt_const.eventually_lt Real.continuous_cos.continuousAt ?_
      rw [h2, Real.cos_zero]
      linarith [ht.1]
    have h4 (x : ℝ) : ((Circle.exp x : ℂ) * (t * (ε * I))).re = -(ε * (t * Real.sin x)) := by
      simp only [mul_re, LogLaplace.re_circle, LogLaplace.im_circle, ofReal_re, ofReal_im, I_re,
        I_im, mul_im]
      ring
    constructor
    · refine hasLateralLimit_of_eventually ?_
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos, nhdsWithin_le_nhds h3] with x hx h5
      refine hN σ _ hU x ?_ h5
      rw [h4, neg_mul_neg, ← mul_assoc, hε2, one_mul]
      exact mul_pos ht.1 (Real.sin_pos_of_mem_Ioo hx)
    · refine hasLateralLimit_of_eventually ?_
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 Real.pi_pos), nhdsWithin_le_nhds h3]
        with x hx h5
      refine hB σ _ hU x ?_ h5
      rw [h4, mul_neg, ← mul_assoc, hε2, one_mul, neg_pos]
      exact mul_neg_of_pos_of_neg ht.1 (Real.sin_neg_of_neg_of_neg_pi_lt hx.2 hx.1)
  constructor
  · rintro ⟨R, hR, after, before, h1, h2⟩
    have hR2 : 0 < max R (A + 1) := lt_max_of_lt_left hR
    have hb (σ : J) := ContinuesSumsBelow.eqOn_horodisc hR2 hε (fun α hα => hcos (hθ α hα))
      (hcm (h1 σ).2 (hmono (le_max_left _ _))) (hcm (hBc σ) (hmono (le_max_right _ _)))
    have ha (σ : J) := ContinuesSumsBelow.eqOn_horodisc hR2 hε (fun α hα => hcos (hθ' α hα))
      (hcm (h1 σ).1 (hmono (le_max_left _ _))) (hcm (hNc σ) (hmono (le_max_right _ _)))
    refine ⟨1 / max R (A + 1), one_div_pos.2 hR2, fun t ht => ⟨_, _, hlim ⟨ht.1, ht.2.trans_le
      (one_div_le_one_div_of_le hA1 (le_max_right _ _))⟩, fun σ => ?_⟩⟩
    have hU := (axis_mem_horodisc_iff hε ht.1).2 (by
      have := (lt_div_iff₀ hR2).1 ht.2
      linarith : max R (A + 1) * t < 1)
    have h3 := h2 _ (hmono (le_max_left _ _) hU) σ
    rw [ha σ hU] at h3
    simp only [hb _ hU] at h3
    classical
    exact (hasSum_one_add_iff (b := fun σ => B σ (t * (ε * I))) (hM σ)).1 h3
  · rintro ⟨r, hr, h⟩
    have h1 (σ : J) := exists_hasSum_horodisc (j := Prod.fst) (b := B)
      (ι := fun p : J × ℤ => F.singularPoint σ p.1 p.2)
      (c := fun p => if 0 < ε * (F.singularPoint σ p.1 p.2).im then S σ p.1 p.2 else 0)
      (a := fun τ => N σ τ - B σ τ) hA1 hε (fun p => hι _ _ _)
      (fun p hp => le_of_lt (by_contra fun h => hp (if_neg h))) hBd ((hNd σ).sub (hBd σ))
      (lt_min hr (one_div_pos.2 hA1)) fun t ht => by
        obtain ⟨upper, lower, h2, h3⟩ := h t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
        have h4 := hlim ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
        have h5 := h3 σ
        rw [eq_of_hasLateralLimit (h2 σ).1 (h4 σ).1, eq_of_hasLateralLimit (h2 σ).2 (h4 σ).2] at h5
        simpa only [eq_of_hasLateralLimit (h2 _).2 (h4 _).2] using h5
    choose R hR hsum using h1
    obtain ⟨R', hR'⟩ := (finite_range R).bddAbove
    refine ⟨max R' (A + 1), lt_max_of_lt_right hA1, N, B, fun σ =>
      ⟨hcm (hNc σ) (hmono (le_max_right _ _)), hcm (hBc σ) (hmono (le_max_right _ _))⟩,
      fun τ hτ σ => ?_⟩
    classical
    exact (hasSum_one_add_iff (b := fun σ => B σ τ) (hM σ)).2
      (hsum σ τ (hmono ((hR' (mem_range_self σ)).trans (le_max_left _ _)) hτ))

/-- **The Stokes matrices are the automorphisms across the half-planes.**  Let the singular points
of a finite family lie on the imaginary axis, the case in which their rays do not accumulate, and
let its Borel transforms continue to the half-planes beside this axis and grow at most exponentially
there.  Then `S` are the Stokes constants of the family if and only if the Stokes matrices `S⁺` and
`S⁻` composed of them connect the Borel sums across the upper and across the lower half-plane. -/
theorem isStokesData_iff_hasHalfPlaneJump [Finite J] {A : ℝ}
    (hι : ∀ σ σ' k, (F.singularPoint σ σ' k).re = 0)
    (hF : ∀ σ, ∀ s : ℝ, |s| = 1 → ∃ g : ℂ → ℂ, HasFPowerSeriesAt g (borelSeries (F.series σ)) 0 ∧
      ∀ b : ℝ, ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ b * (s * z.re) →
        AnalyticAt ℂ g z ∧ ‖g z‖ ≤ C * Real.exp (A * ‖z‖))
    (hc : ∀ σ, (F.series σ).ContinuesOutside {ι | ∃ σ' k, F.singularPoint σ σ' k = ι})
    (hS : ∀ σ σ' k, F.singularPoint σ σ' k = 0 → S σ σ' k = 0) :
    F.IsStokesData S ↔ F.HasUpperHalfPlaneJump (F.upperStokesMatrix S) ∧
      F.HasLowerHalfPlaneJump (F.lowerStokesMatrix S) := by
  wlog hA0 : 0 ≤ A generalizing A
  · refine this (A := 0) (fun σ s hs => (hF σ s hs).imp fun g hg => ⟨hg.1, fun b =>
      (hg.2 b).imp fun C hC z hz => ⟨(hC z hz).1, (hC z hz).2.trans ?_⟩⟩) le_rfl
    have hC0 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC z hz).2) (Real.exp_pos _)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
    exact mul_le_mul_of_nonneg_right (not_le.1 hA0).le (norm_nonneg z)
  classical
  -- the jump of the sums on the half-axis of `ε i`
  let P (ε : ℝ) : Prop := ∃ r > (0 : ℝ), ∀ t ∈ Ioo 0 r, ∃ upper lower : J → ℂ,
    (∀ σ, (F.series σ).HasLateralLimit (t * (ε * I)) (𝓝[>] 0) (upper σ) ∧
      (F.series σ).HasLateralLimit (t * (ε * I)) (𝓝[<] 0) (lower σ)) ∧
    ∀ σ, HasSum (fun p : J × ℤ =>
      (if 0 < ε * (F.singularPoint σ p.1 p.2).im then S σ p.1 p.2 else 0) *
        cexp (-F.singularPoint σ p.1 p.2 / (t * (ε * I))) * lower p.1) (upper σ - lower σ)
  have hup : F.HasUpperHalfPlaneJump (F.upperStokesMatrix S) ↔ P 1 :=
    (exists_congr fun R => and_congr_right fun hR => by
      rw [show {τ : ℂ | R < (-1 / τ).im} = {τ : ℂ | R * normSq τ < (1 : ℝ) * τ.im} from
        ext fun τ => by
          rw [mem_ofPred_eq, ← one_mul (-1 / τ).im]
          exact lt_mul_im_iff hR.le τ]).trans
    (exists_hasHalfPlaneJump_iff (θ := 0) hA0 hι hF (by simp)
      (fun α hα => by
        rw [one_mul]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2, Real.pi_pos]⟩)
      (fun α hα => by
        rw [neg_one_mul, neg_pos]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hα.1])
          (by linarith [hα.2, Real.pi_pos]))
      fun σ σ' n => by
        rw [upperStokesMatrix, stokesMatrix_of_re_eq_zero F hι]
        simp [upperHalf, hι])
  have hlow : F.HasLowerHalfPlaneJump (F.lowerStokesMatrix S) ↔ P (-1) :=
    (exists_congr fun R => and_congr_right fun hR => by
      rw [show {τ : ℂ | (-1 / τ).im < -R} = {τ : ℂ | R * normSq τ < (-1 : ℝ) * τ.im} from
        ext fun τ => by
          rw [mem_ofPred_eq, lt_neg, ← neg_one_mul]
          exact lt_mul_im_iff hR.le τ]).trans
    (exists_hasHalfPlaneJump_iff (θ := π) hA0 hι hF (by simp)
      (fun α hα => by
        rw [neg_one_mul, neg_pos]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hα.1])
          (by linarith [hα.2, Real.pi_pos]))
      (fun α hα => by
        rw [neg_neg, one_mul, ← Real.cos_sub_two_pi]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2, Real.pi_pos]⟩)
      fun σ σ' n => by
        rw [lowerStokesMatrix, stokesMatrix_of_re_eq_zero F hι]
        simp [lowerHalf, hι])
  have hax {θ : ℝ} (hθ : Real.cos θ = 0) : (∃ r > (0 : ℝ), ∀ t ∈ Ioo 0 r, ∃ upper lower : J → ℂ,
      (∀ σ, (F.series σ).HasLateralLimit ((t : ℂ) * Circle.exp θ) (𝓝[>] 0) (upper σ) ∧
        (F.series σ).HasLateralLimit ((t : ℂ) * Circle.exp θ) (𝓝[<] 0) (lower σ)) ∧
      ∀ σ, HasSum (fun p : F.onRay σ θ => S σ p.1.1 p.1.2 *
        cexp (-F.singularPoint σ p.1.1 p.1.2 / ((t : ℂ) * Circle.exp θ)) * lower p.1.1)
          (upper σ - lower σ)) ↔ P (Real.sin θ) := by
    have hray : (Circle.exp θ : ℂ) = (Real.sin θ : ℝ) * I := by
      rw [Circle.coe_exp, exp_mul_I, ← ofReal_cos, ← ofReal_sin, hθ, ofReal_zero, zero_add]
    rw [hray]
    refine exists_congr fun r => and_congr_right fun _ => forall₂_congr fun t _ => exists_congr
      fun upper => exists_congr fun lower => and_congr_right fun _ => forall_congr' fun σ => ?_
    refine (hasSum_onRay_iff hι hθ (f := fun p : J × ℤ => S σ p.1 p.2 *
      cexp (-F.singularPoint σ p.1 p.2 / (t * ((Real.sin θ : ℝ) * I))) * lower p.1)).trans
        (iff_of_eq (congrArg (HasSum · _) (funext fun p => ?_)))
    split_ifs <;> simp
  rw [hup, hlow]
  constructor
  · rintro ⟨-, -, h⟩
    have h1 := (hax Real.cos_pi_div_two).1 (h (π / 2))
    have h2 := (hax (by rw [Real.cos_neg, Real.cos_pi_div_two])).1 (h (-(π / 2)))
    rw [Real.sin_neg] at h2
    rw [Real.sin_pi_div_two] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hc, hS, fun θ => ?_⟩
    by_cases hθ : Real.cos θ = 0
    · refine (hax hθ).2 ?_
      have h3 : Real.sin θ ^ 2 = 1 := by simpa [hθ] using Real.sin_sq_add_cos_sq θ
      rcases sq_eq_one_iff.1 h3 with h | h
      · exact h ▸ h1
      · exact h ▸ h2
    · -- off the axis the sums do not jump
      obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, |s| = 1 ∧ 0 < s * Real.cos θ := by
        rcases lt_or_gt_of_ne hθ with h | h
        · exact ⟨-1, by simp, by linarith⟩
        · exact ⟨1, by simp, by linarith⟩
      choose g hg hA using fun σ => hF σ s hs
      refine ⟨1 / (A + 1), by positivity, fun t ht => ?_⟩
      set τ : ℂ := t * Circle.exp θ with hτ
      have hτ1 : A * ‖τ‖ < 1 := by
        have h3 := (lt_div_iff₀ (by linarith : 0 < A + 1)).1 ht.2
        rw [hτ, norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_of_nonneg ht.1.le]
        linarith [ht.1]
      have hτ0 : 0 < s * τ.re := by
        rw [hτ, re_ofReal_mul, LogLaplace.re_circle, mul_left_comm]
        exact mul_pos ht.1 hs0
      have hτ2 : τ ≠ 0 := fun h => by simp [h] at hτ0
      have h3 (σ : J) : ∀ᶠ β in 𝓝 (0 : ℝ),
          HasBorelSumAlong (F.series σ) τ β (rayIntegral (g σ) τ τ) := by
        have h4 : ∀ᶠ β in 𝓝 (0 : ℝ), 0 < s * ((Circle.exp β : ℂ) * τ).re :=
          continuousAt_const.eventually_lt (by fun_prop) (by simpa using hτ0)
        have h5 : ∀ᶠ β in 𝓝 (0 : ℝ), A * ‖τ‖ < Real.cos β :=
          continuousAt_const.eventually_lt (by fun_prop) (by simpa using hτ1)
        filter_upwards [h4, h5] with β h4 h5
        exact hasBorelSumAlong_rayIntegral hA0 (hA σ) (hg σ) hτ0 (by simpa [hτ2] using hτ1) h4 h5
      refine ⟨_, _, fun σ => ⟨hasLateralLimit_of_eventually ((h3 σ).filter_mono nhdsWithin_le_nhds),
        hasLateralLimit_of_eventually ((h3 σ).filter_mono nhdsWithin_le_nhds)⟩, fun σ => ?_⟩
      have : IsEmpty (F.onRay σ θ) := ⟨fun ⟨p, x, hx, h⟩ => by
        have h4 := congrArg re h
        rw [hι, re_ofReal_mul, LogLaplace.re_circle] at h4
        exact mul_ne_zero hx.ne' hθ h4.symm⟩
      rw [sub_self]
      exact hasSum_empty

end Resurgence.ExponentialFamily
