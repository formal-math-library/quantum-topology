/-
Integrals over the unit cube of periodic functions of four variables and the Sobolev inequality
`L²₁ ⊆ L⁴` on the four-torus.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.Series
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Integrals over the unit cube

Basic properties of the integral norms `energy`, `quartic`, `pdEnergy` and `sobolev`, and the
inequality of Gagliardo, Nirenberg and Sobolev for periodic functions, obtained from the one for
functions of compact support by a cutoff.

## Main results

* `Gauge.Uhlenbeck.setIntegral_le_integral_cube`: the integral of a periodic nonnegative function
  over a box of side four is at most `256` times the one over the unit cube.
* `Gauge.Uhlenbeck.sq_energy_le_quartic`: the Cauchy-Schwarz inequality on the cube.
* `Gauge.Uhlenbeck.exists_quartic_le`: the fourth powers are controlled by the norm `L²₁`.
-/

open MeasureTheory Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace Gauge.Uhlenbeck

variable {V : Type*} [NormedAddCommGroup V]

/-- The unit cube is measurable. -/
theorem measurableSet_cube : MeasurableSet cube :=
  measurableSet_Icc

/-- The unit cube has volume one. -/
theorem volume_real_cube : (volume : Measure (Fin 4 → ℝ)).real cube = 1 := by
  simp [measureReal_def, volume_cube]

/-- The integral of a continuous nonnegative function over a part of the cube is at most the one
over the cube. -/
theorem setIntegral_le_cube {h : (Fin 4 → ℝ) → ℝ} (hc : Continuous h) (h0 : ∀ x, 0 ≤ h x)
    {s : Set (Fin 4 → ℝ)} (hs : s ⊆ cube) : ∫ x in s, h x ≤ ∫ x in cube, h x :=
  setIntegral_mono_set (integrableOn_cube hc) (ae_of_all _ h0) hs.eventuallyLE

/-- The energy is not negative. -/
theorem energy_nonneg (f : (Fin 4 → ℝ) → V) : 0 ≤ energy f :=
  integral_nonneg fun _ => sq_nonneg _

/-- The integral of fourth powers is not negative. -/
theorem quartic_nonneg (f : (Fin 4 → ℝ) → V) : 0 ≤ quartic f :=
  integral_nonneg fun _ => by positivity

/-- The square of the integral of a nonnegative function over the cube is at most the integral of
its square. -/
theorem sq_integral_cube_le {h : (Fin 4 → ℝ) → ℝ} (hc : Continuous h) :
    (∫ x in cube, h x) ^ 2 ≤ ∫ x in cube, h x ^ 2 := by
  set c : ℝ := ∫ x in cube, h x with hcdef
  have h2 : ∫ x in cube, 2 * c * h x ≤ ∫ x in cube, (h x ^ 2 + c ^ 2) :=
    setIntegral_mono (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop))
      fun x => by nlinarith [sq_nonneg (h x - c)]
  rw [integral_const_mul, integral_add (integrableOn_cube (by fun_prop))
    (integrableOn_cube (by fun_prop)), setIntegral_const, volume_real_cube, one_smul, ← hcdef] at h2
  linarith

/-- The square of the energy is at most the integral of fourth powers. -/
theorem sq_energy_le_quartic {f : (Fin 4 → ℝ) → V} (hf : Continuous f) :
    energy f ^ 2 ≤ quartic f := by
  refine (sq_integral_cube_le (hf.norm.pow 2)).trans (le_of_eq ?_)
  simp only [quartic, Pi.pow_apply, ← pow_mul]

/-- The square of the integral of the norm over the cube is at most the energy. -/
theorem sq_integral_norm_le_energy {f : (Fin 4 → ℝ) → V} (hf : Continuous f) :
    (∫ x in cube, ‖f x‖) ^ 2 ≤ energy f :=
  sq_integral_cube_le hf.norm

/-- The energy of a sum is at most twice the sum of the energies. -/
theorem energy_add_le {f g : (Fin 4 → ℝ) → V} (hf : Continuous f) (hg : Continuous g) :
    energy (fun x => f x + g x) ≤ 2 * (energy f + energy g) := by
  rw [energy, energy, energy, ← integral_add (integrableOn_cube (by fun_prop))
    (integrableOn_cube (by fun_prop)), ← integral_const_mul]
  refine setIntegral_mono (integrableOn_cube (by fun_prop)) (integrableOn_cube (by fun_prop))
    fun x => ?_
  have h1 := norm_add_le (f x) (g x)
  have h2 := norm_nonneg (f x + g x)
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

/-- The energy of a constant is the square of its norm. -/
theorem energy_const (v : V) : energy (fun _ : Fin 4 → ℝ => v) = ‖v‖ ^ 2 := by
  simp [energy, volume_real_cube]

variable [NormedSpace ℝ V]

/-- A smooth periodic function is continuous. -/
theorem SmoothPeriodic.continuous {f : (Fin 4 → ℝ) → V} (hf : SmoothPeriodic f) : Continuous f :=
  hf.1.continuous

/-- A smooth periodic function is differentiable. -/
theorem SmoothPeriodic.differentiable {f : (Fin 4 → ℝ) → V} (hf : SmoothPeriodic f) :
    Differentiable ℝ f :=
  hf.1.differentiable (by simp)

/-- A partial derivative of a smooth periodic function is smooth and periodic. -/
theorem SmoothPeriodic.pd {f : (Fin 4 → ℝ) → V} (hf : SmoothPeriodic f) (i : Fin 4) :
    SmoothPeriodic (Uhlenbeck.pd i f) := by
  refine ⟨(hf.1.fderiv_right (by simp)).clm_apply contDiff_const, fun x m => ?_⟩
  rw [Uhlenbeck.pd, Uhlenbeck.pd, ← fderiv_comp_add_right (fun j => (m j : ℝ)),
    funext fun y => hf.2 y m]

/-- The energies of derivatives are not negative. -/
theorem pdEnergy_nonneg (k : ℕ) (f : (Fin 4 → ℝ) → V) : 0 ≤ pdEnergy k f := by
  induction k generalizing f with
  | zero => exact energy_nonneg f
  | succ k ih => exact Finset.sum_nonneg fun i _ => ih _

/-- The squared Sobolev norm is not negative. -/
theorem sobolev_nonneg (k : ℕ) (f : (Fin 4 → ℝ) → V) : 0 ≤ sobolev k f :=
  Finset.sum_nonneg fun _ _ => pdEnergy_nonneg _ _

/-- The squared norm `L²₁` is the energy plus the energies of the partial derivatives. -/
theorem sobolev_one (f : (Fin 4 → ℝ) → V) : sobolev 1 f = energy f + ∑ i, energy (pd i f) := by
  simp [sobolev, Finset.sum_range_succ, pdEnergy]

/-- The integral of a periodic nonnegative function over the box `[-2, 2]⁴` is at most `256` times
the one over the unit cube. -/
theorem setIntegral_le_integral_cube {h : (Fin 4 → ℝ) → ℝ} (hc : Continuous h) (h0 : ∀ x, 0 ≤ h x)
    (hp : Periodic h) : ∫ x in closedBall 0 2, h x ≤ 256 * ∫ x in cube, h x := by
  let s : (Fin 4 → Fin 4) → (Fin 4 → ℝ) := fun m j => (((m j : ℕ) : ℤ) - 2 : ℤ)
  have hint : ∀ m, Integrable fun x => cube.indicator h (x - s m) := fun m =>
    (Integrable.comp_sub_right ((integrableOn_cube hc).integrable_indicator
      measurableSet_cube) (s m))
  have hle : ∀ x, (closedBall 0 2).indicator h x ≤ ∑ m, cube.indicator h (x - s m) := by
    intro x
    have hn : ∀ m, 0 ≤ cube.indicator h (x - s m) := fun m =>
      Set.indicator_nonneg (fun y _ => h0 y) _
    by_cases hx : x ∈ closedBall (0 : Fin 4 → ℝ) 2
    · rw [Set.indicator_of_mem hx]
      have hb : ∀ j, |x j| ≤ 2 := fun j => by
        have := (norm_le_pi_norm x j).trans (mem_closedBall_zero_iff.1 hx)
        simpa using this
      have hm : ∀ j, ∃ k : Fin 4, x j - (((k : ℕ) : ℤ) - 2 : ℤ) ∈ Set.Icc (0 : ℝ) 1 := by
        intro j
        obtain ⟨h1, h2⟩ := abs_le.1 (hb j)
        rcases le_or_gt (x j) (-1) with h3 | h3
        · exact ⟨0, by push_cast; constructor <;> simp <;> linarith⟩
        rcases le_or_gt (x j) 0 with h4 | h4
        · exact ⟨1, by push_cast; constructor <;> simp <;> linarith⟩
        rcases le_or_gt (x j) 1 with h5 | h5
        · exact ⟨2, by push_cast; constructor <;> simp <;> linarith⟩
        · exact ⟨3, by push_cast; constructor <;> simp <;> linarith⟩
      choose m hm using hm
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun m _ => hn m) (Finset.mem_univ m))
      rw [Set.indicator_of_mem (show x - s m ∈ cube from
        ⟨fun j => (hm j).1, fun j => (hm j).2⟩)]
      have := hp (x - s m) fun j => ((m j : ℕ) : ℤ) - 2
      rwa [sub_add_cancel] at this
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg fun m _ => hn m
  calc ∫ x in closedBall 0 2, h x = ∫ x, (closedBall 0 2).indicator h x :=
        (integral_indicator measurableSet_closedBall).symm
    _ ≤ ∫ x, ∑ m, cube.indicator h (x - s m) :=
        integral_mono ((hc.continuousOn.integrableOn_compact
          (isCompact_closedBall 0 2)).integrable_indicator measurableSet_closedBall)
          (integrable_finsetSum _ fun m _ => hint m) hle
    _ = 256 * ∫ x in cube, h x := by
        rw [integral_finsetSum _ fun m _ => hint m]
        simp only [integral_sub_right_eq_self (fun x => cube.indicator h x),
          Finset.sum_const,
          Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, nsmul_eq_mul]
        rw [integral_indicator measurableSet_cube]
        norm_num

/-- The derivative is bounded by the sum of the partial derivatives. -/
theorem norm_fderiv_le_sum_pd (f : (Fin 4 → ℝ) → V) (x : Fin 4 → ℝ) :
    ‖fderiv ℝ f x‖ ≤ ∑ i, ‖pd i f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)

variable (V) in
/-- The inequality of Gagliardo, Nirenberg and Sobolev for compact support, for `p = 2` in
dimension four, in terms of integrals. -/
theorem exists_integral_pow_four_le [FiniteDimensional ℝ V] :
    ∃ C : ℝ, 0 < C ∧ ∀ g : (Fin 4 → ℝ) → V, ContDiff ℝ 1 g → HasCompactSupport g →
      ∫ x, ‖g x‖ ^ 4 ≤ C * (∫ x, ‖fderiv ℝ g x‖ ^ 2) ^ 2 := by
  set S : ℝ≥0 := SNormLESNormFDerivOfEqConst V (volume : Measure (Fin 4 → ℝ)) ((2 : ℝ≥0) : ℝ)
    with hS
  refine ⟨(S : ℝ) ^ 4 + 1, by positivity, fun g hg hg2 => ?_⟩
  have hGNS := eLpNorm_le_eLpNorm_fderiv_of_eq (F := V) (volume : Measure (Fin 4 → ℝ)) hg hg2
    (p := 2) (p' := 4) one_le_two (by simp) (by norm_num)
  rw [← hS,
    MemLp.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)
      (hg.continuous.memLp_of_hasCompactSupport hg2),
    MemLp.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)
      ((hg.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hg2.fderiv (𝕜 := ℝ))),
    ← ENNReal.ofReal_coe_nnreal (p := S), ← ENNReal.ofReal_mul S.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hGNS
  simp only [ENNReal.coe_toReal, NNReal.coe_ofNat, Real.rpow_ofNat] at hGNS
  set X : ℝ := ∫ x, ‖g x‖ ^ 4
  set Y : ℝ := ∫ x, ‖fderiv ℝ g x‖ ^ 2
  have hX0 : 0 ≤ X := integral_nonneg fun _ => by positivity
  have hY0 : 0 ≤ Y := integral_nonneg fun _ => by positivity
  have h := pow_le_pow_left₀ (by positivity) hGNS 4
  have hX4 : (X ^ (4 : ℝ)⁻¹) ^ 4 = X := by
    simpa using Real.rpow_inv_natCast_pow hX0 (n := 4) (by norm_num)
  have hY4 : (Y ^ (2 : ℝ)⁻¹) ^ 4 = Y ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    simpa using congrArg (· ^ 2) (Real.rpow_inv_natCast_pow hY0 (n := 2) (by norm_num))
  rw [hX4, mul_pow, hY4] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg Y))

variable (V) in
/-- **The inequality of Gagliardo, Nirenberg and Sobolev on the four-torus.** -/
theorem exists_quartic_le [FiniteDimensional ℝ V] :
    ∃ C : ℝ, 0 < C ∧ ∀ f : (Fin 4 → ℝ) → V, SmoothPeriodic f →
      quartic f ≤ C * sobolev 1 f ^ 2 := by
  let χ : ContDiffBump (0 : Fin 4 → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨K₀, hK₀⟩ :=
    (χ.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      (χ.contDiff.continuous_fderiv (n := 1) one_ne_zero)
  let K : ℝ := max K₀ 1
  obtain ⟨C, hC0, hC⟩ := exists_integral_pow_four_le V
  refine ⟨C * (5 * K ^ 2 * 256) ^ 2, by positivity, fun f hf => ?_⟩
  let g : (Fin 4 → ℝ) → V := fun x => χ x • f x
  have hg : ContDiff ℝ 1 g := χ.contDiff.smul (hf.1.of_le (by simp))
  have hg2 : HasCompactSupport g := χ.hasCompactSupport.smul_right
  set X : ℝ := ∫ x, ‖g x‖ ^ 4 with hX
  set Y : ℝ := ∫ x, ‖fderiv ℝ g x‖ ^ 2 with hY
  have hY0 : 0 ≤ Y := integral_nonneg fun _ => by positivity
  have hXY : X ≤ C * Y ^ 2 := hC g hg hg2
  -- the fourth powers over the cube are at most those of the truncated function
  have hq : quartic f ≤ X := by
    rw [quartic, ← integral_indicator measurableSet_cube]
    have hi : Integrable fun x => ‖g x‖ ^ 4 :=
      (hg.continuous.norm.pow 4).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hg2 fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport hx])
    refine integral_mono ((integrableOn_cube (hf.continuous.norm.pow 4)).integrable_indicator
      measurableSet_cube) hi fun x => ?_
    by_cases hx : x ∈ cube
    · have h1 : χ x = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2
        ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 j)]
          exact hx.2 j))
      simp [Set.indicator_of_mem hx, g, h1]
    · rw [Set.indicator_of_notMem hx]
      positivity
  -- the derivative of the truncated function
  set H : (Fin 4 → ℝ) → ℝ := fun x => ‖f x‖ ^ 2 + ∑ i, ‖pd i f x‖ ^ 2 with hH
  have hHc : Continuous H :=
    (hf.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
      (hf.pd i).continuous.norm.pow 2)
  have hHp : Periodic H := fun x m => by
    simp only [hH, hf.2 x m, fun i => (hf.pd i).2 x m]
  have hbound : ∀ x, ‖fderiv ℝ g x‖ ^ 2 ≤ (closedBall 0 2).indicator
      (fun y => 5 * K ^ 2 * H y) x := by
    intro x
    by_cases hx : x ∈ closedBall (0 : Fin 4 → ℝ) 2
    · rw [Set.indicator_of_mem hx]
      have hd : fderiv ℝ g x = χ x • fderiv ℝ f x + (fderiv ℝ χ x).smulRight (f x) :=
        fderiv_fun_smul (χ.contDiff.differentiable (n := 1) one_ne_zero x) (hf.differentiable x)
      have hn : ‖fderiv ℝ g x‖ ≤ K * ‖f x‖ + ∑ i, K * ‖pd i f x‖ := by
        rw [hd, ← Finset.mul_sum, add_comm]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [ContinuousLinearMap.norm_smulRight_apply]
          exact mul_le_mul_of_nonneg_right ((hK₀ x).trans (le_max_left _ _)) (norm_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
          exact mul_le_mul (χ.le_one.trans (le_max_right _ _)) (norm_fderiv_le_sum_pd f x)
            (norm_nonneg _) (by positivity)
      have h5 : ∀ a : Fin 5 → ℝ, (∑ i, a i) ^ 2 ≤ 5 * ∑ i, a i ^ 2 := fun a => by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
      have h := h5 (Fin.cons (K * ‖f x‖) fun i => K * ‖pd i f x‖)
      simp only [Fin.sum_univ_succ (n := 4), Fin.cons_zero, Fin.cons_succ, mul_pow,
        ← Finset.mul_sum] at h
      refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
      rw [← Finset.mul_sum]
      refine h.trans (le_of_eq ?_)
      simp only [hH]
      ring
    · rw [Set.indicator_of_notMem hx]
      have h0 : fderiv ℝ g x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx (χ.tsupport_eq ▸ tsupport_smul_subset_left _ _ (tsupport_fderiv_subset ℝ h))
      simp [h0]
  have hYH : Y ≤ 5 * K ^ 2 * 256 * sobolev 1 f := by
    have hI : Y ≤ ∫ x in closedBall 0 2, 5 * K ^ 2 * H x := by
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
        (((continuous_const.mul hHc).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 2)).integrable_indicator measurableSet_closedBall)
        (ae_of_all _ hbound)
    refine hI.trans ?_
    rw [integral_const_mul, mul_assoc _ (256 : ℝ)]
    refine mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral_cube hHc (fun x => by positivity) hHp).trans (le_of_eq ?_))
      (by positivity)
    have hi : ∀ i, IntegrableOn (fun x => ‖pd i f x‖ ^ 2) cube := fun i =>
      integrableOn_cube ((hf.pd i).continuous.norm.pow 2)
    have h1 : IntegrableOn (fun x => ‖f x‖ ^ 2) cube := integrableOn_cube (hf.continuous.norm.pow 2)
    simp only [sobolev_one, hH, integral_add h1 (integrable_finsetSum _ fun i _ => hi i),
      integral_finsetSum _ fun i _ => hi i]
    rfl
  calc quartic f ≤ C * Y ^ 2 := hq.trans hXY
    _ ≤ C * (5 * K ^ 2 * 256 * sobolev 1 f) ^ 2 := by gcongr
    _ = _ := by ring

end Gauge.Uhlenbeck
