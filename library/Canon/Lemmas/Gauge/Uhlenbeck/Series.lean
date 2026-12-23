/-
Fourier series on the four-torus of functions with values in a finite-dimensional complex space.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.Basic
import Canon.Lemmas.Gauge.Uhlenbeck.CoeffMass
import Mathlib.Algebra.Order.Chebyshev

/-!
# Fourier series of periodic functions with values in a finite-dimensional space

For a function `u` on `ℝ⁴` with periods `ℤ⁴` and values in a finite-dimensional complex normed
space the coefficient `Gauge.Uhlenbeck.fcoeff u n` is the integral of `e⁻²ᵖⁱⁿˣ u x` over the unit
cube, and `Gauge.Uhlenbeck.series c` is the sum of the series with coefficients `c`.

## Main results

* `Gauge.Uhlenbeck.fcoeff_series`: an absolutely summable series has its coefficients.
* `Gauge.Uhlenbeck.series_conv`: the series of a convolution is the product of the series.
* `Gauge.Uhlenbeck.series_fcoeff`, `Gauge.Uhlenbeck.mass_fcoeff_ne_top`: a smooth periodic
  function is the sum of its series, and all weighted masses of its coefficients are finite.
* `Gauge.Uhlenbeck.fcoeff_pd`, `Gauge.Uhlenbeck.smoothPeriodic_series`,
  `Gauge.Uhlenbeck.pd_series`: partial derivatives on the side of the coefficients.
* `Gauge.Uhlenbeck.exists_parseval`: Parseval's identity up to constants.
-/

open MeasureTheory
open scoped ContDiff NNReal Real

noncomputable section

attribute [local instance] instMeasureSpaceUnitAddCircle
  instIsAddHaarMeasureUnitAddCircleVolume instIsProbabilityMeasureUnitAddCircleVolume

namespace Gauge.Uhlenbeck

open FloerAnalysis.Beltrami (phase norm_phase phase_add dot dot_apply proj descend descend_proj)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- The Fourier coefficient of a periodic function, an integral over the unit cube. -/
def fcoeff (u : (Fin 4 → ℝ) → E) (n : Fin 4 → ℤ) : E :=
  ∫ x in cube, phase (-n) x • u x

/-- The sum of the Fourier series with coefficients `c`. -/
def series (c : (Fin 4 → ℤ) → E) (x : Fin 4 → ℝ) : E :=
  ∑' n, phase n x • c n

/-- The unit cube is compact. -/
theorem isCompact_cube : IsCompact cube :=
  isCompact_Icc

/-- The unit cube has volume one. -/
theorem volume_cube : volume cube = 1 := by
  simp [cube, Real.volume_Icc_pi]

/-- A continuous function is integrable over the unit cube. -/
theorem integrableOn_cube {F : Type*} [NormedAddCommGroup F] {f : (Fin 4 → ℝ) → F}
    (hf : Continuous f) : IntegrableOn f cube :=
  hf.continuousOn.integrableOn_compact isCompact_cube

/-- The product of two characters is the character of the sum. -/
theorem phase_smul_phase (n m : Fin 4 → ℤ) (x : Fin 4 → ℝ) (v : E) :
    phase n x • phase m x • v = phase (n + m) x • v := by
  rw [smul_smul, phase_add]

/-- A character has periods `ℤ⁴`. -/
theorem periodic_phase (n : Fin 4 → ℤ) : Periodic (phase n) := by
  intro x m
  have h : dot n (x + fun j => (m j : ℝ)) = dot n x + ((∑ j, n j * m j : ℤ) : ℝ) := by
    simp [dot_apply, mul_add, Finset.sum_add_distrib]
  rw [phase, phase, h, Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_intCast,
    mul_comm (2 * (π : ℂ) * Complex.I) ((∑ j, n j * m j : ℤ) : ℂ),
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A character is continuous. -/
theorem continuous_phase (n : Fin 4 → ℤ) : Continuous (phase n) :=
  (FloerAnalysis.Beltrami.contDiff_phase n (N := 0)).continuous

/-- A continuous linear map commutes with the coefficients. -/
theorem map_fcoeff [CompleteSpace E] [CompleteSpace E'] (ℓ : E →L[ℂ] E')
    {u : (Fin 4 → ℝ) → E} (hu : Continuous u) (n : Fin 4 → ℤ) :
    ℓ (fcoeff u n) = fcoeff (fun x => ℓ (u x)) n := by
  have h := ℓ.integral_comp_comm (integrableOn_cube (f := fun x => phase (-n) x • u x)
    ((continuous_phase _).smul hu))
  simp only [map_smul] at h
  exact h.symm

/-- The coefficients of a scalar periodic function are those of the function on the torus. -/
theorem fcoeff_eq_coeff {v : (Fin 4 → ℝ) → ℂ} (hv : Periodic v) (n : Fin 4 → ℤ) :
    fcoeff v n = FloerAnalysis.Beltrami.coeff v n := by
  rw [FloerAnalysis.Beltrami.coeff, UnitAddTorus.mFourierCoeff_eq_integral _ _ (0 : Fin 4 → ℝ),
    fcoeff]
  have hset : (cube : Set (Fin 4 → ℝ)) =ᵐ[volume]
      {x : Fin 4 → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin 4 → ℝ) i) ((0 : Fin 4 → ℝ) i + 1)} := by
    rw [show {x : Fin 4 → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin 4 → ℝ) i) ((0 : Fin 4 → ℝ) i + 1)} =
      Set.univ.pi fun i => Set.Ioc ((0 : Fin 4 → ℝ) i) (1 : ℝ) by ext x; simp [Set.mem_pi]]
    exact (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 4 => (volume : Measure ℝ))
      (f := (0 : Fin 4 → ℝ)) (g := (1 : Fin 4 → ℝ))).symm
  rw [setIntegral_congr_set hset]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show phase (-n) x • v x = UnitAddTorus.mFourier (-n) (proj x) • descend v (proj x)
  rw [FloerAnalysis.Beltrami.mFourier_proj, descend_proj hv]

/-- The integral of a character over the unit cube. -/
theorem integral_phase (k : Fin 4 → ℤ) :
    (∫ x in cube, phase k x) = if k = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [phase, dot_apply, Measure.real, volume_cube]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    have hper : Periodic fun _ : Fin 4 → ℝ => (1 : ℂ) := fun _ _ => rfl
    have h1 := FloerAnalysis.Beltrami.coeff_partialDeriv (u := fun _ : Fin 4 → ℝ => (1 : ℂ))
      hper contDiff_const j (-k)
    have h2 : FloerAnalysis.Beltrami.partialDeriv j (fun _ : Fin 4 → ℝ => (1 : ℂ)) =
        fun _ => 0 := by
      funext x; simp [FloerAnalysis.Beltrami.partialDeriv]
    rw [h2, ← fcoeff_eq_coeff hper, ← fcoeff_eq_coeff (fun _ _ => rfl)] at h1
    have hj' : (2 * π * Complex.I * ((-k) j : ℂ) : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
      simpa using hj
    have := (mul_eq_zero.1 (h1.symm.trans (by simp [fcoeff]))).resolve_left hj'
    simpa [fcoeff] using this

/-- The terms of an absolutely summable series are summable in norm at every point. -/
theorem summable_norm_smul_phase {c : (Fin 4 → ℤ) → E} (hc : Summable fun n => ‖c n‖)
    (x : Fin 4 → ℝ) : Summable fun n => ‖phase n x • c n‖ := by
  simpa [norm_smul, norm_phase] using hc

/-- An absolutely summable series is continuous. -/
theorem continuous_series {c : (Fin 4 → ℤ) → E} [CompleteSpace E]
    (hc : Summable fun n => ‖c n‖) : Continuous (series c) :=
  continuous_tsum (fun n => (continuous_phase n).smul continuous_const) hc fun n x => by
    simp [norm_smul, norm_phase]

/-- A series has periods `ℤ⁴`. -/
theorem periodic_series (c : (Fin 4 → ℤ) → E) : Periodic (series c) := fun x m => by
  simp only [series, periodic_phase _ x m]

/-- A continuous linear map commutes with an absolutely summable series. -/
theorem map_series [CompleteSpace E] [CompleteSpace E'] (ℓ : E →L[ℂ] E')
    {c : (Fin 4 → ℤ) → E} (hc : Summable fun n => ‖c n‖) (x : Fin 4 → ℝ) :
    ℓ (series c x) = series (fun n => ℓ (c n)) x := by
  rw [series, ℓ.map_tsum (summable_norm_smul_phase hc x).of_norm]
  simp only [map_smul, series]

/-- **An absolutely summable series has its coefficients.** -/
theorem fcoeff_series [CompleteSpace E] {c : (Fin 4 → ℤ) → E}
    (hc : Summable fun n => ‖c n‖) (m : Fin 4 → ℤ) : fcoeff (series c) m = c m := by
  have hterm : ∀ n : Fin 4 → ℤ, (∫ x in cube, phase (n - m) x • c n) =
      if n = m then c n else 0 := fun n => by
    rw [integral_smul_const, integral_phase]
    by_cases h : n = m
    · simp [h]
    · simp [h, sub_eq_zero]
  have hint : ∀ n, IntegrableOn (fun x => phase (n - m) x • c n) cube := fun n =>
    integrableOn_cube ((continuous_phase _).smul continuous_const)
  have hsum : Summable fun n => ∫ x in cube, ‖phase (n - m) x • c n‖ := by
    simpa [norm_smul, norm_phase, Measure.real, volume_cube] using hc
  calc fcoeff (series c) m = ∫ x in cube, ∑' n, phase (n - m) x • c n := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        show phase (-m) x • series c x = _
        rw [series, ← (summable_norm_smul_phase hc x).of_norm.tsum_const_smul]
        exact tsum_congr fun n => by rw [phase_smul_phase, neg_add_eq_sub]
    _ = ∑' n, ∫ x in cube, phase (n - m) x • c n :=
        (integral_tsum_of_summable_integral_norm hint hsum).symm
    _ = c m := by simp [hterm, tsum_ite_eq]

/-- Two absolutely summable families with the same series are equal. -/
theorem series_injective [CompleteSpace E] {c c' : (Fin 4 → ℤ) → E}
    (hc : Summable fun n => ‖c n‖) (hc' : Summable fun n => ‖c' n‖)
    (h : series c = series c') : c = c' :=
  funext fun m => by rw [← fcoeff_series hc, h, fcoeff_series hc']

/-- The series of a convolution is the product of the series. -/
theorem series_conv {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {f g : (Fin 4 → ℤ) → R} (hf : Summable fun n => ‖f n‖) (hg : Summable fun n => ‖g n‖)
    (x : Fin 4 → ℝ) : series (conv f g) x = series f x * series g x := by
  have hF := summable_norm_smul_phase hf x
  have hG := summable_norm_smul_phase hg x
  let e : (Fin 4 → ℤ) × (Fin 4 → ℤ) ≃ (Fin 4 → ℤ) × (Fin 4 → ℤ) :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun p => (p.1 + p.2, p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hFG : Summable fun z : (Fin 4 → ℤ) × (Fin 4 → ℤ) =>
      (phase z.1 x • f z.1) * (phase z.2 x • g z.2) :=
    summable_mul_of_summable_norm (f := fun n => phase n x • f n) (g := fun n => phase n x • g n)
      hF hG
  rw [series, series, series, tsum_mul_tsum_of_summable_norm hF hG,
    ← e.tsum_eq (fun z => (phase z.1 x • f z.1) * (phase z.2 x • g z.2))]
  have hp : Summable fun z => (phase (e z).1 x • f (e z).1) * (phase (e z).2 x • g (e z).2) :=
    e.summable_iff.2 hFG
  rw [hp.tsum_prod]
  refine tsum_congr fun n => ?_
  rw [conv, ← tsum_const_smul'']
  refine tsum_congr fun a => ?_
  show phase n x • (f a * g (n - a)) = (phase a x • f a) * (phase (n - a) x • g (n - a))
  rw [smul_mul_smul_comm, ← phase_add, add_sub_cancel]

/-- Finitely many functionals which together are equivalent to the norm. -/
theorem exists_functionals (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] :
    ∃ (N : ℕ) (e : E ≃L[ℂ] (Fin N → ℂ)) (C : ℝ), 0 < C ∧
      (∀ x, ‖x‖ ≤ C * ∑ k, ‖e x k‖) ∧ ∀ x k, ‖e x k‖ ≤ C * ‖x‖ := by
  let e := (Module.finBasis ℂ E).equivFunL
  refine ⟨_, e, ‖e.toContinuousLinearMap‖ + ‖e.symm.toContinuousLinearMap‖ + 1, by positivity,
    fun x => ?_, fun x k => ?_⟩
  · calc ‖x‖ = ‖e.symm.toContinuousLinearMap (e x)‖ := by simp
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by
        refine mul_le_mul ?_ ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
          Finset.single_le_sum (f := fun k => ‖e x k‖) (fun k _ => norm_nonneg _)
            (Finset.mem_univ k)) (norm_nonneg _) (by positivity)
        linarith [norm_nonneg e.toContinuousLinearMap]
  · calc ‖e x k‖ ≤ ‖e.toContinuousLinearMap x‖ := norm_le_pi_norm (e x) k
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by gcongr; linarith [norm_nonneg e.symm.toContinuousLinearMap]

section Smooth

variable [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
/-- The composition of a smooth periodic function with a complex linear map is smooth and
periodic. -/
theorem SmoothPeriodic.clm_comp {u : (Fin 4 → ℝ) → E} (hu : SmoothPeriodic u) (ℓ : E →L[ℂ] E') :
    SmoothPeriodic fun x => ℓ (u x) :=
  ⟨(ℓ.restrictScalars ℝ).contDiff.comp hu.1, fun x m => congrArg ℓ (hu.2 x m)⟩

/-- All weighted masses of the coefficients of a smooth periodic function are finite. -/
theorem mass_fcoeff_ne_top {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [FiniteDimensional ℂ R] {u : (Fin 4 → ℝ) → R} (hu : SmoothPeriodic u) (z : ℤ) :
    mass z (fcoeff u) ≠ ⊤ := by
  have := FiniteDimensional.complete ℂ R
  obtain ⟨N, e, C, hC, h₁, -⟩ := exists_functionals R
  have hcoord : ∀ k, Summable fun n : Fin 4 → ℤ => (1 + ‖n‖) ^ z.toNat * ‖e (fcoeff u n) k‖ := by
    intro k
    let ℓ : R →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (φ := fun _ : Fin N => ℂ) k).comp e.toContinuousLinearMap
    have hv := hu.clm_comp ℓ
    refine (FloerAnalysis.Beltrami.rapidDecay_coeff (u := fun x => ℓ (u x)) hv.2 hv.1 z.toNat).congr fun n => ?_
    rw [← fcoeff_eq_coeff hv.2, ← map_fcoeff _ hu.1.continuous]
    rfl
  have hsum : Summable fun n : Fin 4 → ℤ => (((wt n ^ z : ℝ≥0)) : ℝ) * ‖fcoeff u n‖ := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_sum (s := Finset.univ) fun k _ => hcoord k).mul_left C)
    calc ((wt n ^ z : ℝ≥0) : ℝ) * ‖fcoeff u n‖
        ≤ (1 + ‖n‖) ^ z.toNat * (C * ∑ k, ‖e (fcoeff u n) k‖) := by
          refine mul_le_mul ?_ (h₁ _) (norm_nonneg _) (by positivity)
          rw [NNReal.coe_zpow, show ((wt n : ℝ≥0) : ℝ) = 1 + ‖n‖ by simp [wt], ← zpow_natCast]
          exact zpow_le_zpow_right₀ (by linarith [norm_nonneg n]) (Int.self_le_toNat z)
      _ = _ := by simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have := hsum.tsum_ofReal_ne_top
  rw [mass]
  convert this using 4 with n
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ofReal_norm]

/-- A finite weighted mass of nonnegative weight gives absolute summability. -/
theorem summable_norm_of_mass_ne_top {R : Type*} [NormedRing R] {c : (Fin 4 → ℤ) → R} {z : ℤ}
    (hz : 0 ≤ z) (h : mass z c ≠ ⊤) : Summable fun n => ‖c n‖ := by
  refine tsum_enorm_ne_top_iff_summable_norm.1 (ne_top_of_le_ne_top h ?_)
  refine ENNReal.tsum_le_tsum fun n => le_mul_of_one_le_left zero_le ?_
  exact_mod_cast one_le_zpow₀ (one_le_wt n) hz

/-- The coefficients of a partial derivative. -/
theorem fcoeff_pd {u : (Fin 4 → ℝ) → E} (hu : SmoothPeriodic u) (j : Fin 4) (n : Fin 4 → ℤ) :
    fcoeff (pd j u) n = (2 * π * Complex.I * (n j : ℂ)) • fcoeff u n := by
  have := FiniteDimensional.complete ℂ E
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun ℓ => ?_
  have hv := hu.clm_comp ℓ
  have hp : ∀ x, ℓ (pd j u x) = FloerAnalysis.Beltrami.partialDeriv j (fun y => ℓ (u y)) x :=
    fun x => by
      have h := ((ℓ.restrictScalars ℝ).hasFDerivAt.comp x
        ((hu.1.differentiable (by simp)) x).hasFDerivAt).fderiv
      simp only [ContinuousLinearMap.coe_restrictScalars', Function.comp_def] at h
      rw [FloerAnalysis.Beltrami.partialDeriv, h]
      rfl
  rw [map_fcoeff ℓ (u := pd j u)
      (((hu.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous),
    map_smul, map_fcoeff ℓ hu.1.continuous, funext hp,
    fcoeff_eq_coeff (FloerAnalysis.Beltrami.IsPeriodic.partialDeriv (u := fun y => ℓ (u y)) hv.2 j),
    FloerAnalysis.Beltrami.coeff_partialDeriv (u := fun y => ℓ (u y)) hv.2 hv.1 j n, fcoeff_eq_coeff hv.2, smul_eq_mul]

/-- **A smooth periodic function is the sum of its series.** -/
theorem series_fcoeff {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R]
    {u : (Fin 4 → ℝ) → R} (hu : SmoothPeriodic u) : series (fcoeff u) = u := by
  have := FiniteDimensional.complete ℂ R
  funext x
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun ℓ => ?_
  have hv := hu.clm_comp ℓ
  rw [map_series ℓ (summable_norm_of_mass_ne_top le_rfl (mass_fcoeff_ne_top hu 0)),
    ← FloerAnalysis.Beltrami.series_coeff (u := fun x => ℓ (u x)) hv.2 hv.1 x]
  refine tsum_congr fun n => ?_
  show phase n x • ℓ (fcoeff u n) = _
  rw [map_fcoeff ℓ hu.1.continuous, fcoeff_eq_coeff hv.2, smul_eq_mul, mul_comm]

/-- A series with all weighted masses finite is smooth and periodic. -/
theorem smoothPeriodic_series {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [FiniteDimensional ℂ R] {c : (Fin 4 → ℤ) → R} (hc : ∀ s : ℕ, mass s c ≠ ⊤) :
    SmoothPeriodic (series c) := by
  have := FiniteDimensional.complete ℂ R
  obtain ⟨N, e, C, hC, -, h₂⟩ := exists_functionals R
  refine ⟨?_, periodic_series c⟩
  have hk : ∀ k, ContDiff ℝ ∞ fun x => e (series c x) k := by
    intro k
    have hrd : FloerAnalysis.Beltrami.RapidDecay fun n => e (c n) k := by
      intro s
      have hs : Summable fun n : Fin 4 → ℤ => ((wt n ^ (s : ℤ) : ℝ≥0) : ℝ) * ‖c n‖ := by
        refine (ENNReal.summable_toReal (hc s)).congr fun n => ?_
        simp [ENNReal.toReal_mul]
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hs.mul_left C)
      rw [zpow_natCast, NNReal.coe_pow, show ((wt n : ℝ≥0) : ℝ) = 1 + ‖n‖ by simp [wt]]
      calc (1 + ‖n‖) ^ s * ‖e (c n) k‖ ≤ (1 + ‖n‖) ^ s * (C * ‖c n‖) := by gcongr; exact h₂ _ _
        _ = _ := by ring
    suffices heq : (fun x => e (series c x) k) =
        FloerAnalysis.Beltrami.series fun n => e (c n) k from
      heq ▸ FloerAnalysis.Beltrami.contDiff_series hrd
    funext x
    let ℓ : R →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (φ := fun _ : Fin N => ℂ) k).comp e.toContinuousLinearMap
    have hsum : Summable fun n => ‖c n‖ :=
      summable_norm_of_mass_ne_top (z := ((0 : ℕ) : ℤ)) le_rfl (hc 0)
    refine (map_series ℓ hsum x).trans ?_
    exact tsum_congr fun n => mul_comm _ _
  have he : ContDiff ℝ ∞ fun x => (e (series c x) : Fin N → ℂ) := contDiff_pi.2 hk
  have h := (e.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp he
  simpa [Function.comp_def] using h

/-- The coefficients of a partial derivative of a series. -/
theorem pd_series {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R]
    {c : (Fin 4 → ℤ) → R} (hc : ∀ s : ℕ, mass s c ≠ ⊤) (j : Fin 4) :
    pd j (series c) = series fun n => (2 * π * Complex.I * (n j : ℂ)) • c n := by
  have := FiniteDimensional.complete ℂ R
  have hu := smoothPeriodic_series hc
  have hp : SmoothPeriodic (pd j (series c)) := by
    refine ⟨(hu.1.fderiv_right (by simp)).clm_apply contDiff_const, fun x m => ?_⟩
    rw [pd, pd, ← fderiv_comp_add_right (fun i => (m i : ℝ)), funext fun y => hu.2 y m]
  rw [← series_fcoeff hp]
  refine congrArg series (funext fun n => ?_)
  have hsum : Summable fun n => ‖c n‖ :=
    summable_norm_of_mass_ne_top (z := ((0 : ℕ) : ℤ)) le_rfl (hc 0)
  rw [fcoeff_pd hu, fcoeff_series hsum]

end Smooth

/-- **Parseval's identity up to constants.** -/
theorem exists_parseval (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] :
    ∃ C : ℝ, 0 < C ∧ ∀ u : (Fin 4 → ℝ) → E, Continuous u → Periodic u →
      Summable (fun n => ‖fcoeff u n‖ ^ 2) ∧
        energy u ≤ C * (∑' n, ‖fcoeff u n‖ ^ 2) ∧ (∑' n, ‖fcoeff u n‖ ^ 2) ≤ C * energy u := by
  have := FiniteDimensional.complete ℂ E
  obtain ⟨N, e, C, hC, h₁, h₂⟩ := exists_functionals E
  have hscalar : ∀ v : (Fin 4 → ℝ) → ℂ, Continuous v → Periodic v →
      HasSum (fun n => ‖fcoeff v n‖ ^ 2) (energy v) := by
    intro v hvc hvp
    let f : C(UnitAddTorus (Fin 4), ℂ) :=
      ⟨descend v, FloerAnalysis.Beltrami.continuous_descend hvp hvc⟩
    have h := UnitAddTorus.hasSum_sq_mFourierCoeff (ContinuousMap.toLp 2 volume ℂ f)
    convert h using 1
    · funext n
      rw [UnitAddTorus.mFourierCoeff_toLp, fcoeff_eq_coeff hvp]
      rfl
    · rw [integral_congr_ae ((f.coeFn_toLp volume).mono fun t ht => congrArg (‖·‖ ^ 2) ht),
        UnitAddTorus.integral_preimage (fun t => ‖f t‖ ^ 2) (0 : Fin 4 → ℝ), energy]
      rw [show {x : Fin 4 → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin 4 → ℝ) i) ((0 : Fin 4 → ℝ) i + 1)} =
        Set.univ.pi fun i => Set.Ioc ((0 : Fin 4 → ℝ) i) ((1 : Fin 4 → ℝ) i) by
          ext x; simp [Set.mem_pi]]
      refine (setIntegral_congr_set (Measure.univ_pi_Ioc_ae_eq_Icc
        (μ := fun _ : Fin 4 => (volume : Measure ℝ)))).trans ?_ |>.symm
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show ‖descend v (proj x)‖ ^ 2 = ‖v x‖ ^ 2
      rw [descend_proj hvp]
  refine ⟨(C ^ 2 * (N + 1)) ^ 2 + C ^ 2 * (N + 1), by positivity, fun u huc hup => ?_⟩
  let v : Fin N → (Fin 4 → ℝ) → ℂ := fun k x => e (u x) k
  have hv : ∀ k, Continuous (v k) := fun k =>
    (continuous_apply k).comp (e.continuous.comp huc)
  have hvp : ∀ k, Periodic (v k) := fun k x m => by simp [v, hup x m]
  have hcoef : ∀ k n, fcoeff (v k) n = e (fcoeff u n) k := fun k n =>
    (map_fcoeff ((ContinuousLinearMap.proj (φ := fun _ : Fin N => ℂ) k).comp
      e.toContinuousLinearMap) huc n).symm
  have hk : ∀ k, HasSum (fun n => ‖e (fcoeff u n) k‖ ^ 2) (energy (v k)) := fun k => by
    simpa only [hcoef] using hscalar _ (hv k) (hvp k)
  have hpt : ∀ w : E, ‖w‖ ^ 2 ≤ C ^ 2 * (N + 1) * ∑ k, ‖e w k‖ ^ 2 := fun w => by
    have h := pow_le_pow_left₀ (norm_nonneg w) (h₁ w) 2
    have h' := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => ‖e w k‖)
    simp only [Finset.card_univ, Fintype.card_fin] at h'
    rw [mul_pow] at h
    refine h.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h'.trans ?_) (sq_nonneg C)
    gcongr
    linarith
  have hsum : HasSum (fun n => ∑ k, ‖e (fcoeff u n) k‖ ^ 2) (∑ k, energy (v k)) :=
    hasSum_sum fun k _ => hk k
  have hs : Summable fun n => ‖fcoeff u n‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => hpt _) (hsum.summable.mul_left _)
  have hE : 0 ≤ energy u := integral_nonneg fun x => sq_nonneg _
  have hptle : ∀ w : E, ∑ k, ‖e w k‖ ^ 2 ≤ C ^ 2 * N * ‖w‖ ^ 2 := fun w => by
    calc ∑ k, ‖e w k‖ ^ 2 ≤ ∑ _k : Fin N, (C * ‖w‖) ^ 2 :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (h₂ _ k) 2
      _ = _ := by simp; ring
  have hle : (∑' n, ∑ k, ‖e (fcoeff u n) k‖ ^ 2) ≤ C ^ 2 * N * ∑' n, ‖fcoeff u n‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact hsum.summable.tsum_le_tsum (fun n => hptle _) (hs.mul_left _)
  have hev : ∑ k, energy (v k) ≤ C ^ 2 * N * energy u := by
    simp only [energy]
    rw [← integral_finsetSum _ fun k _ =>
      integrableOn_cube (f := fun x => ‖v k x‖ ^ 2) ((hv k).norm.pow 2), ← integral_const_mul]
    exact setIntegral_mono_on
      (integrableOn_cube (continuous_finsetSum _ fun k _ => (hv k).norm.pow 2))
      (integrableOn_cube ((huc.norm.pow 2).const_mul _)) measurableSet_Icc fun x _ => hptle (u x)
  refine ⟨hs, ?_, ?_⟩
  · calc energy u ≤ ∫ x in cube, C ^ 2 * (N + 1) * ∑ k, ‖v k x‖ ^ 2 := by
          refine setIntegral_mono_on (integrableOn_cube (huc.norm.pow 2))
            (integrableOn_cube ?_) measurableSet_Icc fun x _ => hpt (u x)
          exact continuous_const.mul (continuous_finsetSum _ fun k _ => (hv k).norm.pow 2)
      _ = ∑ k, C ^ 2 * (N + 1) * energy (v k) := by
          simp only [Finset.mul_sum]
          rw [integral_finsetSum _ fun k _ => integrableOn_cube
            (f := fun x => C ^ 2 * (N + 1) * ‖v k x‖ ^ 2) (((hv k).norm.pow 2).const_mul _)]
          simp [energy, integral_const_mul]
      _ ≤ _ := by
          rw [← Finset.mul_sum, ← hsum.tsum_eq]
          refine le_trans (mul_le_mul_of_nonneg_left hle (by positivity)) ?_
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (tsum_nonneg fun _ => sq_nonneg _)
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg C) (N.cast_nonneg (α := ℝ)))
            (sq_nonneg C), sq_nonneg (C ^ 2), sq_nonneg C,
            mul_nonneg (sq_nonneg C) (N.cast_nonneg (α := ℝ))]
  · calc (∑' n, ‖fcoeff u n‖ ^ 2) ≤ ∑' n, C ^ 2 * (N + 1) * ∑ k, ‖e (fcoeff u n) k‖ ^ 2 :=
          hs.tsum_le_tsum (fun n => hpt _) (hsum.summable.mul_left _)
      _ = C ^ 2 * (N + 1) * ∑ k, energy (v k) := by rw [tsum_mul_left, hsum.tsum_eq]
      _ ≤ C ^ 2 * (N + 1) * (C ^ 2 * N * energy u) :=
          mul_le_mul_of_nonneg_left hev (by positivity)
      _ ≤ _ := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hE
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg C) (N.cast_nonneg (α := ℝ)))
            (sq_nonneg C), sq_nonneg (C ^ 2), sq_nonneg C,
            mul_nonneg (sq_nonneg C) (N.cast_nonneg (α := ℝ))]

end Gauge.Uhlenbeck
