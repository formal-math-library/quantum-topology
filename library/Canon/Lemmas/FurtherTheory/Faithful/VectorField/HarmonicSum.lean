/-
Quotients of holomorphic functions, and the maximum principle for square sums of harmonic functions.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Plane
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Families of harmonic functions

Two families of holomorphic functions that are proportional have a holomorphic quotient if the
common zeros of the second are simple and zeros of the first.  A family of harmonic functions with
bounded square sum, all of whose values are values on a compact set, consists of constants.

## Main results

* `FurtherTheory.Faithful.exists_holomorphic_quotient`
* `FurtherTheory.Faithful.deriv_eq_zero_of_sum_sq_le`: the maximum principle.
-/

open Complex MeasureTheory Set Filter Topology Metric Real
open StableMappingClass.Moduli
open scoped ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful

section Quotient

variable {J : Type*} {U : Set ℂ} {u w : J → ℂ → ℂ}

/-- Holomorphic functions that are proportional to others with at most simple common zeros, where
they vanish too, have a holomorphic quotient. -/
theorem exists_holomorphic_quotient (hU : IsOpen U) (hu : ∀ j, DifferentiableOn ℂ (u j) U)
    (hw : ∀ j, DifferentiableOn ℂ (w j) U) (huw : ∀ j k, ∀ z ∈ U, w j z * u k z = w k z * u j z)
    (h0 : ∀ z ∈ U, ∃ j, w j z ≠ 0 ∨ u j z = 0 ∧ deriv (w j) z ≠ 0) :
    ∃ C : ℂ → ℂ, DifferentiableOn ℂ C U ∧ ∀ j, ∀ z ∈ U, u j z = C z * w j z := by
  -- the quotient near a point
  have hloc : ∀ z ∈ U, ∃ (c : ℂ → ℂ) (j : J), DifferentiableAt ℂ c z ∧
      (∀ᶠ y in 𝓝 z, u j y = c y * w j y) ∧ ∀ᶠ y in 𝓝[≠] z, w j y ≠ 0 := by
    intro z hz
    have hUz := hU.mem_nhds hz
    obtain ⟨j, hj | ⟨hj0, hj⟩⟩ := h0 z hz
    · have h1 := ((hw j).differentiableAt hUz).continuousAt.eventually_ne hj
      exact ⟨fun y => u j y / w j y, j, ((hu j).differentiableAt hUz).div
        ((hw j).differentiableAt hUz) hj, h1.mono fun y hy => by simp only; field_simp,
        h1.filter_mono nhdsWithin_le_nhds⟩
    · by_cases hwz : w j z = 0
      · have d1 := (Complex.differentiableOn_dslope hUz).2 (hu j)
        have d2 := (Complex.differentiableOn_dslope hUz).2 (hw j)
        have h2 : dslope (w j) z z ≠ 0 := by rwa [dslope_same]
        have h3 := (d2.differentiableAt hUz).continuousAt.eventually_ne h2
        have e1 : ∀ y, u j y = (y - z) * dslope (u j) z y := fun y => by
          have := sub_smul_dslope (u j) z y
          rw [hj0, sub_zero] at this
          exact this.symm
        have e2 : ∀ y, w j y = (y - z) * dslope (w j) z y := fun y => by
          have := sub_smul_dslope (w j) z y
          rw [hwz, sub_zero] at this
          exact this.symm
        refine ⟨fun y => dslope (u j) z y / dslope (w j) z y, j, (d1.differentiableAt hUz).div
          (d2.differentiableAt hUz) h2, h3.mono fun y hy => ?_, ?_⟩
        · rw [e1 y, e2 y]
          field_simp
        · filter_upwards [h3.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyz
          rw [e2 y]
          exact mul_ne_zero (sub_ne_zero.2 hyz) hy
      · have h1 := ((hw j).differentiableAt hUz).continuousAt.eventually_ne hwz
        exact ⟨fun y => u j y / w j y, j, ((hu j).differentiableAt hUz).div
          ((hw j).differentiableAt hUz) hwz, h1.mono fun y hy => by simp only; field_simp,
          h1.filter_mono nhdsWithin_le_nhds⟩
  choose! c j hc hcu hcw using hloc
  have hval : ∀ z ∈ U, ∀ k, u k z = c z z * w k z := fun z hz k => by
    have hUz := hU.mem_nhds hz
    have h1 : u k =ᶠ[𝓝[≠] z] fun y => c z y * w k y := by
      filter_upwards [hcw z hz, (hcu z hz).filter_mono nhdsWithin_le_nhds,
        mem_nhdsWithin_of_mem_nhds hUz] with y h1 h2 h3
      refine mul_left_cancel₀ h1 ?_
      rw [huw _ _ y h3, h2]
      ring
    have h2 : Tendsto (u k) (𝓝[≠] z) (𝓝 (u k z)) :=
      ((hu k).differentiableAt hUz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun y => c z y * w k y) (𝓝[≠] z) (𝓝 (c z z * w k z)) :=
      ((hc z hz).continuousAt.mul
        ((hw k).differentiableAt hUz).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (h2.congr' h1) h3
  refine ⟨fun z => c z z, fun z hz => ?_, fun k z hz => hval z hz k⟩
  refine (DifferentiableAt.congr_of_eventuallyEq (hc z hz) ?_).differentiableWithinAt
  have h1 : ∀ᶠ y in 𝓝[≠] z, c y y = c z y := by
    filter_upwards [hcw z hz, (hcu z hz).filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)] with y h1 h2 h3
    refine mul_right_cancel₀ h1 ?_
    rw [← hval y h3, h2]
  filter_upwards [eventually_nhdsWithin_iff.1 h1] with y hy
  by_cases h : y = z
  · rw [h]
  · exact hy h

end Quotient

section SquareSum

variable {U : Set ℂ} {B C : ℂ → ℂ} {c : ℂ} {r : ℝ}

/-- The mean value property of holomorphic functions on a disc in an open set. -/
theorem circleAverage_eq_of_differentiableOn (hB : DifferentiableOn ℂ B U)
    (hr : closedBall c |r| ⊆ U) : circleAverage B c r = B c :=
  circleAverage_of_differentiable_on_off_countable countable_empty (hB.continuousOn.mono hr)
    fun z hz => (hB z (hr (ball_subset_closedBall hz.1))).differentiableAt
      (mem_of_superset (isOpen_ball.mem_nhds hz.1) (ball_subset_closedBall.trans hr))

/-- The mean square distance on a circle of a harmonic function to its value at the centre. -/
theorem circleAverage_norm_sub_sq (hB : DifferentiableOn ℂ B U) (hC : DifferentiableOn ℂ C U)
    (hr : closedBall c |r| ⊆ U) :
    circleAverage (fun w => ‖B w + conj (C w) - (B c + conj (C c))‖ ^ 2) c r =
      circleAverage (fun w => ‖B w + conj (C w)‖ ^ 2) c r - ‖B c + conj (C c)‖ ^ 2 := by
  have hs : sphere c |r| ⊆ U := sphere_subset_closedBall.trans hr
  have hcB : ContinuousOn B (sphere c |r|) := hB.continuousOn.mono hs
  have hcC : ContinuousOn (fun w => conj (C w)) (sphere c |r|) :=
    continuous_conj.comp_continuousOn (hC.continuousOn.mono hs)
  have hav : circleAverage (fun w => B w + conj (C w)) c r = B c + conj (C c) := by
    have e3 := conjCLE.toContinuousLinearMap.circleAverage_comp_comm
      (hC.continuousOn.mono hs).circleIntegrable'
    rw [circleAverage_fun_add hcB.circleIntegrable' hcC.circleIntegrable',
      circleAverage_eq_of_differentiableOn hB hr]
    exact congrArg _ (e3.trans (by rw [circleAverage_eq_of_differentiableOn hC hr]; rfl))
  set h : ℂ → ℂ := fun w => B w + conj (C w) with hh
  have hch : ContinuousOn h (sphere c |r|) := hcB.add hcC
  set L : ℂ →L[ℝ] ℝ := reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip (conj (h c))) with hL
  have e4 : (fun w => ‖h w - h c‖ ^ 2) =
      fun w => ‖h w‖ ^ 2 + (‖h c‖ ^ 2 - (2 : ℝ) • L (h w)) := by
    funext w
    rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq]
    simp only [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', reCLM_apply, smul_eq_mul]
    ring
  have e5 : circleAverage (fun w => L (h w)) c r = ‖h c‖ ^ 2 := by
    refine (L.circleAverage_comp_comm hch.circleIntegrable').trans ?_
    rw [hav, hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', mul_conj, reCLM_apply, ofReal_re, normSq_eq_norm_sq]
  have i1 : CircleIntegrable (fun w => ‖h w‖ ^ 2) c r := (hch.norm.pow 2).circleIntegrable'
  have i2 : CircleIntegrable (fun w => (2 : ℝ) • L (h w)) c r :=
    ((L.continuous.comp_continuousOn hch).const_smul (2 : ℝ)).circleIntegrable'
  have i3 : CircleIntegrable (fun _ => ‖h c‖ ^ 2) c r := circleIntegrable_const _ _ _
  have i4 : CircleIntegrable (fun w => ‖h c‖ ^ 2 - (2 : ℝ) • L (h w)) c r := i3.sub i2
  change circleAverage (fun w => ‖h w - h c‖ ^ 2) c r =
    circleAverage (fun w => ‖h w‖ ^ 2) c r - ‖h c‖ ^ 2
  rw [e4, circleAverage_fun_add i1 i4, circleAverage_fun_sub i3 i2, circleAverage_const,
    circleAverage_fun_smul, e5, smul_eq_mul]
  ring

/-- **The maximum principle for square sums of harmonic functions.**  If the sum of the squares of a
family of harmonic functions is bounded and all its values are values on a compact set, the
functions are constant. -/
theorem deriv_eq_zero_of_sum_sq_le {Ξ : Type*} {B C : Ξ → ℂ → ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hB : ∀ ξ, DifferentiableOn ℂ (B ξ) U)
    (hC : ∀ ξ, DifferentiableOn ℂ (C ξ) U) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U)
    (hUK : ∀ z ∈ U, ∃ z' ∈ K, ∃ σ : Ξ ≃ Ξ, ∀ ξ,
      ‖B (σ ξ) z' + conj (C (σ ξ) z')‖ = ‖B ξ z + conj (C ξ z)‖) {M : ℝ}
    (hM : ∀ z ∈ K, ∀ F : Finset Ξ, ∑ ξ ∈ F, ‖B ξ z + conj (C ξ z)‖ ^ 2 ≤ M) (ξ : Ξ) {z : ℂ}
    (hz : z ∈ U) : deriv (B ξ) z = 0 := by
  set h : Ξ → ℂ → ℂ := fun ξ w => B ξ w + conj (C ξ w) with hh
  have hhc : ∀ ξ, ContinuousOn (h ξ) U := fun ξ =>
    (hB ξ).continuousOn.add (continuous_conj.comp_continuousOn (hC ξ).continuousOn)
  set N : ℂ → ℝ := fun w => ∑' ξ, ‖h ξ w‖ ^ 2 with hN
  have hsK : ∀ w ∈ K, Summable fun ξ => ‖h ξ w‖ ^ 2 := fun w hw =>
    summable_of_sum_le (fun _ => by positivity) (hM w hw)
  have hsU : ∀ w ∈ U, (Summable fun ξ => ‖h ξ w‖ ^ 2) ∧ ∃ w' ∈ K, N w' = N w := fun w hw => by
    obtain ⟨w', hw', σ, hσ⟩ := hUK w hw
    have e : (fun ξ => ‖h ξ w‖ ^ 2) = (fun ξ => ‖h ξ w'‖ ^ 2) ∘ σ := funext fun ξ => by
      simp only [Function.comp_apply, hh, hσ]
    exact ⟨e ▸ (σ.summable_iff.2 (hsK w' hw')), w', hw', by
      rw [hN]; simp only; rw [e]; exact (σ.tsum_eq fun ξ => ‖h ξ w'‖ ^ 2).symm⟩
  have hbdd : BddAbove (N '' K) := ⟨M, by
    rintro _ ⟨w, hw, rfl⟩
    exact (hsK w hw).tsum_le_of_sum_le (hM w hw)⟩
  set m := sSup (N '' K) with hm
  have hNm : ∀ w ∈ U, N w ≤ m := fun w hw => by
    obtain ⟨-, w', hw', e⟩ := hsU w hw
    exact e ▸ le_csSup hbdd (mem_image_of_mem N hw')
  obtain ⟨r₀, hr₀, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hball : ∀ w ∈ K, ∀ r ∈ Ioc 0 r₀, closedBall w |r| ⊆ U := fun w hw r hr => by
    rw [abs_of_pos hr.1]
    exact (closedBall_subset_closedBall hr.2).trans
      ((closedBall_subset_cthickening hw r₀).trans hrU)
  -- the mean square distance is small where the sum is nearly maximal
  have hD : ∀ w ∈ K, ∀ r ∈ Ioc 0 r₀, ∀ ξ,
      circleAverage (fun y => ‖h ξ y - h ξ w‖ ^ 2) w r ≤ m - N w := fun w hw r hr ξ => by
    rw [le_sub_comm]
    refine (hsK w hw).tsum_le_of_sum_le fun F => ?_
    classical
    have h1 : ∀ η, circleAverage (fun y => ‖h η y - h η w‖ ^ 2) w r =
        circleAverage (fun y => ‖h η y‖ ^ 2) w r - ‖h η w‖ ^ 2 := fun η =>
      circleAverage_norm_sub_sq (hB η) (hC η) (hball w hw r hr)
    have h2 : ∑ η ∈ insert ξ F, circleAverage (fun y => ‖h η y‖ ^ 2) w r ≤ m := by
      have h3 : ∀ η, CircleIntegrable (fun y => ‖h η y‖ ^ 2) w r := fun η =>
        (((hhc η).mono (sphere_subset_closedBall.trans (hball w hw r hr))).norm.pow
          2).circleIntegrable'
      rw [← circleAverage_fun_sum fun η _ => h3 η]
      refine circleAverage_mono_on_of_le_circle (CircleIntegrable.fun_sum _ fun η _ => h3 η)
        fun y hy => ?_
      have hyU := hball w hw r hr (sphere_subset_closedBall hy)
      exact ((hsU y hyU).1.sum_le_tsum _ fun _ _ => by positivity).trans (hNm y hyU)
    have h4 : circleAverage (fun y => ‖h ξ y - h ξ w‖ ^ 2) w r ≤
        ∑ η ∈ insert ξ F, circleAverage (fun y => ‖h η y - h η w‖ ^ 2) w r :=
      Finset.single_le_sum (f := fun η => circleAverage (fun y => ‖h η y - h η w‖ ^ 2) w r)
        (fun η _ => circleAverage_nonneg_of_nonneg fun y _ => by positivity)
        (Finset.mem_insert_self ξ F)
    have h5 : ∑ η ∈ F, ‖h η w‖ ^ 2 ≤ ∑ η ∈ insert ξ F, ‖h η w‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert ξ F) fun _ _ _ => by positivity
    simp only [h1, Finset.sum_sub_distrib] at h4
    rw [h1]
    linarith
  -- a point where all the distances vanish
  have hne : (N '' K).Nonempty := by
    obtain ⟨z', hz', -⟩ := hUK z hz
    exact ⟨_, mem_image_of_mem N hz'⟩
  have hseq : ∀ n : ℕ, ∃ w ∈ K, m - 1 / ((n : ℝ) + 1) < N w := fun n => by
    obtain ⟨_, ⟨w, hw, rfl⟩, h1⟩ := exists_lt_of_lt_csSup hne
      (show m - 1 / ((n : ℝ) + 1) < m from sub_lt_self _ (by positivity))
    exact ⟨w, hw, h1⟩
  choose x hxK hx using hseq
  obtain ⟨w, hw, φ, hφ, hlim⟩ := hK.tendsto_subseq hxK
  have hzero : ∀ r ∈ Ioc 0 r₀, ∀ ξ, ∫ θ in 0..2 * π, ‖h ξ (circleMap w r θ) - h ξ w‖ ^ 2 = 0 := by
    intro r hr ξ
    set f : K → ℝ → ℝ := fun y θ => ‖h ξ (circleMap y r θ) - h ξ y‖ ^ 2 with hf
    have hfc : Continuous (Function.uncurry f) := by
      have h1 : Continuous fun p : K × ℝ => h ξ (circleMap p.1 r p.2) :=
        (hhc ξ).comp_continuous (by unfold circleMap; fun_prop) fun p =>
          hball p.1 p.1.2 r hr (sphere_subset_closedBall (circleMap_mem_sphere' _ _ _))
      have h2 : Continuous fun p : K × ℝ => h ξ p.1 :=
        (hhc ξ).comp_continuous (by fun_prop) fun p => hKU p.1.2
      exact (h1.sub h2).norm.pow 2
    have hG := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      hfc 0 (2 * π)
    have hlim' : Tendsto (fun n => (⟨x (φ n), hxK _⟩ : K)) atTop (𝓝 ⟨w, hw⟩) :=
      tendsto_subtype_rng.2 hlim
    refine le_antisymm ?_
      (intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity)
    refine le_of_tendsto_of_tendsto ((hG.tendsto ⟨w, hw⟩).comp hlim')
      (g := fun n : ℕ => 2 * π * (1 / ((φ n : ℝ) + 1))) ?_ (Eventually.of_forall fun n => ?_)
    · have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      simpa using h3.const_mul (2 * π)
    · have h4 := (hD _ (hxK (φ n)) r hr ξ).trans (by linarith [hx (φ n)] :
        m - N (x (φ n)) ≤ 1 / ((φ n : ℝ) + 1))
      rw [circleAverage_def, smul_eq_mul, inv_mul_le_iff₀ (by positivity)] at h4
      exact h4
  have hconst : ∀ ξ, ∀ y ∈ ball w r₀, h ξ y = h ξ w := fun ξ y hy => by
    rcases eq_or_ne y w with rfl | hyw
    · rfl
    have hr : dist y w ∈ Ioc 0 r₀ := ⟨dist_pos.2 hyw, (mem_ball.1 hy).le⟩
    have hy' : y ∈ circleMap w (dist y w) '' Ioc 0 (2 * π) := by
      rw [image_circleMap_Ioc, abs_of_pos hr.1]
      exact rfl
    obtain ⟨θ, hθ, hθy⟩ := hy'
    have hcont : Continuous fun θ => ‖h ξ (circleMap w (dist y w) θ) - h ξ w‖ ^ 2 :=
      (((hhc ξ).comp_continuous (continuous_circleMap _ _) fun θ =>
        hball w hw _ hr (sphere_subset_closedBall (circleMap_mem_sphere' _ _ _))).sub
          continuous_const).norm.pow 2
    have h1 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by positivity)
      (Eventually.of_forall fun θ => by positivity) (hcont.intervalIntegrable 0 (2 * π))).1
      (hzero _ hr ξ)
    have h2 := Measure.eqOn_Ioc_of_ae_eq volume h1 hcont.continuousOn continuousOn_const hθ
    simp only [Pi.zero_apply, hθy] at h2
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
  have hwU := hKU hw
  have hder : deriv (B ξ) =ᶠ[𝓝 w] 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₀), hU.mem_nhds hwU] with y hy hyU
    have h1 : h ξ =ᶠ[𝓝 y] fun _ => h ξ w :=
      eventually_of_mem (isOpen_ball.mem_nhds hy) (hconst ξ)
    have h2 := (hB ξ).differentiableAt (hU.mem_nhds hyU)
    have h3 := (hC ξ).differentiableAt (hU.mem_nhds hyU)
    have h4 := (wirtinger_add (h2.restrictScalars ℝ)
      (conjCLE.differentiableAt.comp y (h3.restrictScalars ℝ))).1
    have h5 : wirtinger (fun y => conj (C ξ y)) y = 0 := by
      rw [(wirtinger_conj (h3.restrictScalars ℝ)).1, (wirtinger_of_differentiableAt h3).2, map_zero]
    rw [← (wirtinger_of_differentiableAt h2).1]
    refine (eq_sub_of_add_eq h4.symm).trans ?_
    refine (congrArg₂ _ ((wirtinger_congr h1).1.trans ?_) h5).trans (sub_zero _)
    simp [wirtinger]
  have han : AnalyticOnNhd ℂ (deriv (B ξ)) U := ((hB ξ).analyticOnNhd hU).deriv
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hwU hder hz

end SquareSum

end FurtherTheory.Faithful
