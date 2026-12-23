/-
Taylor coefficients of smooth families of holomorphic functions.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.FurtherProofs.LaszloLoops.Expansions
import Canon.Lemmas.FurtherProofs.LaszloSection.MatrixFamily

/-!
# Taylor coefficients of smooth families of holomorphic functions

The Taylor coefficients at zero of a smooth family of holomorphic functions are circle integrals, so
that all of them are of class `C^n` on one neighbourhood of a parameter.

## Main results

* `FurtherProofs.LaszloSection.exists_taylorFamily`.
-/

open FarTopology.ConformalBlocks LaszloLoops Filter Topology Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace FurtherProofs.LaszloSection

/-- The Laurent series with the coefficients of a power series. -/
def powerSeries (p : FormalMultilinearSeries ℂ ℂ ℂ) : LaurentSeries ℂ :=
  HahnSeries.ofSuppBddBelow (fun n => if 0 ≤ n then p.coeff n.toNat else 0)
    ⟨0, fun _ hn => le_of_not_gt fun hlt => hn (if_neg (not_le.2 hlt))⟩

theorem powerSeries_coeff (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℤ) :
    (powerSeries p).coeff n = if 0 ≤ n then p.coeff n.toNat else 0 :=
  rfl

/-- A function is expanded by its power series. -/
theorem isExpansionAtZero_powerSeries {p : FormalMultilinearSeries ℂ ℂ ℂ} {F : ℂ → ℂ}
    (hp : HasFPowerSeriesAt F p 0) : (powerSeries p).IsExpansionAtZero F := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hasFPowerSeriesAt_iff.1 hp)] with s hs
  refine ((Nat.cast_injective (R := ℤ)).hasSum_iff fun n hn => ?_).mp ?_
  · rw [powerSeries_coeff, if_neg fun h => hn ⟨n.toNat, Int.toNat_of_nonneg h⟩, zero_mul]
  · rw [zero_add] at hs
    refine hs.congr_fun fun m => ?_
    simp [powerSeries_coeff, mul_comm]

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

/-- An integral over an interval of a family of class `C^(m+1)` is of class `C^m`. -/
theorem contDiffOn_intervalIntegral {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set T}
    (hU : IsOpen U) {a b : ℝ} {m : ℕ} {f : T × ℝ → V} (hf : ContDiffOn ℝ (m + 1) f (U ×ˢ univ)) :
    ContDiffOn ℝ m (fun x => ∫ t in a..b, f (x, t)) U := by
  induction m generalizing V with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (ParametricInterval.hasFDerivAt_integral hU (by simpa using hf)
      hx).continuousAt.continuousWithinAt
  | succ m ih =>
    have hf1 : ContDiffOn ℝ 1 f (U ×ˢ univ) := hf.of_le (by simp)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (ParametricInterval.hasFDerivAt_integral hU hf1
      hx).differentiableAt.differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    have h1 : ContDiffOn ℝ (m + 1)
        (fun y => (fderiv ℝ f y).comp (ContinuousLinearMap.inl ℝ T ℝ)) (U ×ˢ univ) :=
      (hf.fderiv_of_isOpen (hU.prod isOpen_univ) (by push_cast; exact le_rfl)).clm_comp
        contDiffOn_const
    exact (ih h1).congr fun x hx => (ParametricInterval.hasFDerivAt_integral hU hf1 hx).fderiv

variable {J : Set T} {f : T → ℂ → ℂ} {ρ : ℝ}

omit [FiniteDimensional ℝ T] in
/-- The derivative in the parameter. -/
theorem hasFDerivAt_param {t : T} {s : ℂ}
    (h : DifferentiableAt ℝ (fun q : T × ℂ => f q.1 q.2) (t, s)) :
    HasFDerivAt (fun t => f t s) ((fderiv ℝ (fun q : T × ℂ => f q.1 q.2) (t, s)).comp
      (ContinuousLinearMap.inl ℝ T ℂ)) t :=
  HasFDerivAt.comp (f := fun t => (t, s)) t h.hasFDerivAt (hasFDerivAt_prodMk_left t s)

/-- **Circle integrals of families** with a smooth weight, and their derivatives. -/
theorem contDiffOn_circleIntegral (hJ : IsOpen J) {m : ℕ}
    (hf : ∀ t ∈ J, ∀ θ : ℝ, ContDiffAt ℝ (m + 1) (fun q : T × ℂ => f q.1 q.2) (t, circleMap 0 ρ θ))
    {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ fun θ => φ (circleMap 0 ρ θ)) :
    ContDiffOn ℝ m (fun t => ∮ z in C(0, ρ), φ z * f t z) J ∧ ∀ t ∈ J, ∀ e,
      HasLineDerivAt ℝ (fun t => ∮ z in C(0, ρ), φ z * f t z)
        (∮ z in C(0, ρ), φ z * fderiv ℝ (fun t => f t z) t e) t e := by
  have hG : ContDiffOn ℝ (m + 1) (fun q : T × ℝ => deriv (circleMap 0 ρ) q.2 •
      (φ (circleMap 0 ρ q.2) * f q.1 (circleMap 0 ρ q.2))) (J ×ˢ univ) := by
    rintro ⟨t, θ⟩ ⟨ht, -⟩
    have h1 : ContDiff ℝ (m + 1) fun q : T × ℝ => (q.1, circleMap 0 ρ q.2) :=
      contDiff_fst.prodMk ((contDiff_circleMap 0 ρ).comp contDiff_snd)
    have h2 : ContDiffAt ℝ (m + 1) (fun q : T × ℝ => f q.1 (circleMap 0 ρ q.2)) (t, θ) :=
      ContDiffAt.comp (g := fun q : T × ℂ => f q.1 q.2) (t, θ) (hf t ht θ) h1.contDiffAt
    have h3 : ContDiff ℝ (m + 1) fun q : T × ℝ => φ (circleMap 0 ρ q.2) :=
      (hφ.of_le (by exact_mod_cast le_top)).comp contDiff_snd
    have h4 : ContDiff ℝ (m + 1) fun q : T × ℝ => deriv (circleMap 0 ρ) q.2 := by
      simp only [deriv_circleMap]
      exact ((contDiff_circleMap 0 ρ).comp contDiff_snd).mul contDiff_const
    exact (h4.contDiffAt.smul (h3.contDiffAt.mul h2)).contDiffWithinAt
  refine ⟨contDiffOn_intervalIntegral hJ hG, fun t ht e => ?_⟩
  have hO : IsOpen (J ×ˢ (univ : Set ℝ)) := hJ.prod isOpen_univ
  have hG1 := hG.of_le (show (1 : WithTop ℕ∞) ≤ m + 1 by simp)
  have key := (ParametricInterval.hasFDerivAt_integral (a := 0) (b := 2 * Real.pi) hJ
    hG1 ht).hasLineDerivAt e
  have hcont : Continuous fun θ : ℝ => (fderiv ℝ (fun q : T × ℝ => deriv (circleMap 0 ρ) q.2 •
      (φ (circleMap 0 ρ q.2) * f q.1 (circleMap 0 ρ q.2))) (t, θ)).comp
        (ContinuousLinearMap.inl ℝ T ℝ) :=
    ((hG1.continuousOn_fderiv_of_isOpen hO le_rfl).clm_comp continuousOn_const).comp_continuous
      (Continuous.prodMk_right t) fun θ => ⟨ht, mem_univ θ⟩
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable _ _)] at key
  refine key.congr_deriv ?_
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h1 := (((hG1.differentiableOn one_ne_zero).differentiableAt
    (hO.mem_nhds ⟨ht, mem_univ θ⟩)).hasFDerivAt.comp t (hasFDerivAt_prodMk_left t θ))
  have h2 := (hasFDerivAt_param ((hf t ht θ).differentiableAt (by simp))).differentiableAt
  have h3 := (h2.hasFDerivAt.const_mul (φ (circleMap 0 ρ θ))).const_smul (deriv (circleMap 0 ρ) θ)
  have h4 := congrArg (fun L => L e) (h1.unique h3)
  simpa using h4

/-- The coefficients of the Cauchy power series are circle integrals. -/
theorem coeff_cauchyPowerSeries (f : ℂ → ℂ) (ρ : ℝ) (k : ℕ) : (cauchyPowerSeries f 0 ρ).coeff k =
    (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, ρ), z⁻¹ ^ k * z⁻¹ * f z := by
  have h := cauchyPowerSeries_apply f 0 ρ k 1
  simp only [sub_zero, one_div, smul_eq_mul, ← mul_assoc] at h
  exact h

/-- The inverse distance of the points of a circle from a point inside is smooth. -/
theorem contDiff_inv_circleMap_sub {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) ρ) :
    ContDiff ℝ ∞ fun θ => (circleMap 0 ρ θ - w)⁻¹ := by
  refine ((contDiff_circleMap 0 ρ).sub contDiff_const).inv fun θ h => ?_
  rw [sub_eq_zero] at h
  rw [← h, mem_ball_zero_iff, norm_circleMap_zero] at hw
  exact absurd hw (not_lt.2 (le_abs_self ρ))

/-- The weights of the coefficients of the Cauchy power series are smooth. -/
theorem contDiff_inv_circleMap_pow_mul (hρ : 0 < ρ) (k : ℕ) :
    ContDiff ℝ ∞ fun θ => (circleMap 0 ρ θ)⁻¹ ^ k * (circleMap 0 ρ θ)⁻¹ := by
  have h := contDiff_inv_circleMap_sub (Metric.mem_ball_self hρ)
  simp only [sub_zero] at h
  exact (h.pow k).mul h

/-- The Cauchy power series of the functions of a smooth family are a family of series. -/
theorem isSeriesFamily_cauchyPowerSeries (hJ : IsOpen J) (hρ : 0 < ρ) {m : ℕ}
    (hf : ∀ t ∈ J, ∀ θ : ℝ,
      ContDiffAt ℝ (m + 1) (fun q : T × ℂ => f q.1 q.2) (t, circleMap 0 ρ θ)) :
    IsSeriesFamily m J fun t => powerSeries (cauchyPowerSeries (f t) 0 ρ) := by
  refine ⟨fun k => ?_, 0, fun t k hk => if_neg (not_le.2 hk)⟩
  simp only [powerSeries_coeff, coeff_cauchyPowerSeries]
  split_ifs
  · exact contDiffOn_const.mul (contDiffOn_circleIntegral hJ hf
      (φ := fun z => z⁻¹ ^ k.toNat * z⁻¹) (contDiff_inv_circleMap_pow_mul hρ _)).1
  · exact contDiffOn_const

/-- **The Taylor coefficients of a smooth family of holomorphic functions** are of class `C^(n+1)`
on one neighbourhood, and their derivatives are the coefficients of the derivative. -/
theorem exists_taylorFamily {t₀ : T} {r : ℝ} (hr : 0 < r) {f : T → ℂ → ℂ}
    (hf : ∀ s ∈ Metric.ball (0 : ℂ) r, ContDiffAt ℝ ∞ (fun q : T × ℂ => f q.1 q.2) (t₀, s))
    (hd : ∀ᶠ t in 𝓝 t₀, DifferentiableOn ℂ (f t) (Metric.ball 0 r)) (n : ℕ) :
    ∃ J : Set T, IsOpen J ∧ t₀ ∈ J ∧ ∃ c : T → LaurentSeries ℂ, IsSeriesFamily (n + 1) J c ∧
      (∀ t, ∀ k < 0, (c t).coeff k = 0) ∧ (∀ t ∈ J, (c t).IsExpansionAtZero (f t)) ∧
      ∀ e, ∃ c' : LaurentSeries ℂ,
        (∀ k, HasLineDerivAt ℝ (fun t => (c t).coeff k) (c'.coeff k) t₀ e) ∧
          c'.IsExpansionAtZero fun s => fderiv ℝ (fun t => f t s) t₀ e := by
  lift r to NNReal using hr.le
  set ρ : NNReal := r / 2 with hρ
  have hρ0 : 0 < ρ := half_pos (NNReal.coe_pos.1 hr)
  have hρr : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (by
      rw [hρ, NNReal.coe_div, NNReal.coe_ofNat]
      linarith)
  have hnear : ∀ᶠ t in 𝓝 t₀, ∀ s ∈ Metric.closedBall (0 : ℂ) ρ,
      ContDiffAt ℝ ((n + 1 : ℕ) + 1) (fun q : T × ℂ => f q.1 q.2) (t, s) :=
    (isCompact_closedBall (0 : ℂ) (ρ : ℝ)).eventually_forall_of_forall_eventually fun s hs =>
      ((hf s (hρr hs)).of_le (by exact_mod_cast le_top)).eventually (by
        exact_mod_cast WithTop.coe_ne_top)
  obtain ⟨J, hJ, hJo, ht₀⟩ := eventually_nhds_iff.1 (hnear.and hd)
  have hmem : ∀ θ, circleMap 0 ρ θ ∈ Metric.closedBall (0 : ℂ) ρ := fun θ =>
    circleMap_mem_closedBall 0 ρ.2 θ
  have hcircle : ∀ t ∈ J, ∀ θ : ℝ, ContDiffAt ℝ ((n + 1 : ℕ) + 1) (fun q : T × ℂ => f q.1 q.2)
      (t, circleMap 0 ρ θ) := fun t ht θ => (hJ t ht).1 _ (hmem θ)
  refine ⟨J, hJo, ht₀, fun t => powerSeries (cauchyPowerSeries (f t) 0 ρ), ?_,
    fun t k hk => if_neg (not_le.2 hk), fun t ht => ?_, fun e => ?_⟩
  · exact_mod_cast isSeriesFamily_cauchyPowerSeries hJo (NNReal.coe_pos.2 hρ0) hcircle
  · exact isExpansionAtZero_powerSeries
      (((hJ t ht).2.mono hρr).hasFPowerSeriesOnBall hρ0).hasFPowerSeriesAt
  · refine ⟨powerSeries (cauchyPowerSeries (fun s => fderiv ℝ (fun t => f t s) t₀ e) 0 ρ),
      fun k => ?_, ?_⟩
    · simp only [powerSeries_coeff, coeff_cauchyPowerSeries]
      split_ifs
      · exact ((contDiffOn_circleIntegral hJo hcircle (φ := fun z => z⁻¹ ^ k.toNat * z⁻¹)
          (contDiff_inv_circleMap_pow_mul hρ0 _)).2 t₀ ht₀ e).const_mul _
      · exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
    · have hparam : ∀ s ∈ Metric.closedBall (0 : ℂ) ρ, HasFDerivAt (fun t => f t s)
          ((fderiv ℝ (fun q : T × ℂ => f q.1 q.2) (t₀, s)).comp (ContinuousLinearMap.inl ℝ T ℂ))
          t₀ := fun s hs => hasFDerivAt_param ((hf s (hρr hs)).differentiableAt (by simp))
      have hint : CircleIntegrable (fun s => fderiv ℝ (fun t => f t s) t₀ e) 0 ρ := by
        refine ContinuousOn.circleIntegrable ρ.2 fun s hs => ?_
        have h1 : ContinuousAt (fderiv ℝ fun q : T × ℂ => f q.1 q.2) (t₀, s) :=
          ((hf s (hρr (Metric.sphere_subset_closedBall hs))).fderiv_right (m := 0)
            (by simp)).continuousAt
        have h2 : ContinuousAt (fun s => fderiv ℝ (fun q : T × ℂ => f q.1 q.2) (t₀, s) (e, 0)) s :=
          (ContinuousAt.comp (f := fun s => (t₀, s)) h1 (by fun_prop)).clm_apply continuousAt_const
        have h3 : ∀ s ∈ Metric.sphere (0 : ℂ) ρ, fderiv ℝ (fun t => f t s) t₀ e =
            fderiv ℝ (fun q : T × ℂ => f q.1 q.2) (t₀, s) (e, 0) := fun s hs => by
          rw [(hparam s (Metric.sphere_subset_closedBall hs)).fderiv]
          rfl
        exact h2.continuousWithinAt.congr h3 (h3 s hs)
      refine isExpansionAtZero_powerSeries
        ((hasFPowerSeriesOn_cauchy_integral hint hρ0).hasFPowerSeriesAt.congr ?_)
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ0] with s hs
      have h1 := ((contDiffOn_circleIntegral hJo hcircle (φ := fun z => (z - s)⁻¹)
        (contDiff_inv_circleMap_sub hs)).2 t₀ ht₀ e).const_mul (2 * Real.pi * Complex.I)⁻¹
      have h2 := (hparam s (Metric.ball_subset_closedBall hs)).differentiableAt.hasFDerivAt
      have h3 : HasLineDerivAt ℝ (fun t => (2 * Real.pi * Complex.I)⁻¹ *
          ∮ z in C(0, ρ), (z - s)⁻¹ * f t z) (fderiv ℝ (fun t => f t s) t₀ e) t₀ e := by
        refine (h2.hasLineDerivAt e).congr_of_eventuallyEq ?_
        filter_upwards [hJo.mem_nhds ht₀] with t ht
        exact DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
          (((hJ t ht).2.mono hρr).mono Metric.closure_ball_subset_closedBall).diffContOnCl hs
      exact HasDerivAt.unique h1 h3

end FurtherProofs.LaszloSection
