/-
Smoothing operators of order one on a closed three-manifold.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Embedding
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LocalBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PathSize

/-!
# Smoothing operators

The sums of averages over segments in charts and of integral operators with kernel `ζ y * ν x` form
a class of operators from functions with values in a vector space to real functions.  The operators
of the class are bounded from `L²` to `L⁴` and from `L⁴` to bounded functions, and so are their
commutators with derivatives along a frame.

## Main definition

* `FurtherProofs.MonopoleKnot.IsSmoothing e A`: the class.

## Main results

* `FurtherProofs.MonopoleKnot.IsSmoothing.exists_frameDeriv`: derivatives along the frame.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The sums of averages in charts and of weighted integrals of components of a function. -/
inductive IsSmoothing (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) : ((Y → W) → Y → ℝ) → Prop
  | average {x₀ : Y} {ζ η : Y → ℝ} {κ : Space × Space × ℝ → ℝ} (hζ : IsChartCutoff x₀ ζ)
      (hη : IsChartCutoff x₀ η) (hκ : ContDiff ℝ ∞ κ) (R : ℝ) (l : W →L[ℝ] ℝ) :
      IsSmoothing e fun u => localAverage x₀ ζ η R κ fun y => l (u y)
  | mean {ζ ν : Y → ℝ} (hζ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ζ) (hν : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ν)
      (l : W →L[ℝ] ℝ) : IsSmoothing e fun u y => ζ y * ∫ x, ν x * l (u x) ∂frameVolume e
  | zero : IsSmoothing e fun _ _ => 0
  | add {A B : (Y → W) → Y → ℝ} (hA : IsSmoothing e A) (hB : IsSmoothing e B) :
      IsSmoothing e fun u y => A u y + B u y

namespace IsSmoothing

variable {A : (Y → W) → Y → ℝ}

theorem sum {ι : Type*} (s : Finset ι) {A : ι → (Y → W) → Y → ℝ} (hA : ∀ i, IsSmoothing e (A i)) :
    IsSmoothing e fun u y => ∑ i ∈ s, A i u y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hA i).add ih

/-- The multiples of an operator of the class belong to it. -/
theorem const_mul (hA : IsSmoothing e A) (r : ℝ) : IsSmoothing e fun u y => r * A u y := by
  induction hA with
  | average hζ hη hκ R l =>
    have h : IsChartCutoff _ fun y => r * _ := ⟨contMDiff_const.mul hζ.contMDiff,
      hζ.hasCompactSupport.mul_left, (tsupport_mul_subset_right).trans hζ.tsupport_subset⟩
    convert average h hη hκ R l using 3
    exact (mul_assoc ..).symm
  | mean hζ hν l =>
    convert mean (contMDiff_const.mul hζ) hν l using 3
    exact (mul_assoc ..).symm
  | zero => simpa only [mul_zero] using zero
  | add hA hB ihA ihB => simpa only [mul_add] using ihA.add ihB

variable [CompactSpace Y] (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
include he

/-- Operators of the class take smooth families to smooth families. -/
theorem isSmoothFunctionFamily [FiniteDimensional ℝ P] (hA : IsSmoothing e A) {u : P → Y → W}
    (hu : IsSmoothFunctionFamily u) : IsSmoothFunctionFamily fun p => A (u p) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  induction hA with
  | average hζ hη hκ R l =>
    exact isSmoothFunctionFamily_localAverage hζ hη hκ (hu.clm_comp l)
  | mean hζ hν l =>
    have h := ParametricManifoldIntegral.contDiffOn_integral (μ := frameVolume e)
      isOpen_univ hν.continuous (hu.clm_comp l).contMDiffOn
    exact (hζ.comp contMDiff_snd).mul ((contDiffOn_univ.1 h).contMDiff.comp contMDiff_fst)
  | zero => exact contMDiff_const
  | add hA hB ihA ihB => exact ihA.add ihB

theorem contMDiff (hA : IsSmoothing e A) {u : Y → W} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ u) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (A u) :=
  (hA.isSmoothFunctionFamily he (isSmoothFunctionFamily_const (P := ℝ) hu)).contMDiff 0

/-- Operators of the class commute with the derivative in the time. -/
theorem deriv (hA : IsSmoothing e A) {u : ℝ → Y → W} (hu : IsSmoothFunctionFamily u) (t : ℝ)
    (y : Y) : deriv (fun s => A (u s) y) t = A (fun y => deriv (fun s => u s y) t) y := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hl : ∀ (l : W →L[ℝ] ℝ) y, _root_.deriv (fun s => l (u s y)) t =
      l (_root_.deriv (fun s => u s y) t) := fun l y =>
    (l.hasFDerivAt.comp_hasDerivAt t (hu.differentiableAt y t).hasDerivAt).deriv
  induction hA generalizing y with
  | average hζ hη hκ R l =>
    rw [deriv_localAverage hη hκ (hu.clm_comp l)]
    simp only [hl]
  | @mean ζ ν hζ hν l =>
    have h := ParametricManifoldIntegral.fderiv_integral_apply (μ := frameVolume e)
      isOpen_univ hν.continuous (hu.clm_comp l).contMDiffOn (mem_univ t) 1
    have h1 := (contDiffOn_univ.1 (ParametricManifoldIntegral.contDiffOn_integral
      (μ := frameVolume e) isOpen_univ hν.continuous (hu.clm_comp l).contMDiffOn)).differentiable
        (by simp) t
    simp only [fderiv_apply_one_eq_deriv, hl, smul_eq_mul] at h h1
    rw [deriv_const_mul _ h1, h]
  | zero => exact deriv_const t 0
  | add hA hB ihA ihB =>
    simp only [← ihA, ← ihB]
    exact deriv_fun_add ((hA.isSmoothFunctionFamily he hu).differentiableAt y t)
      ((hB.isSmoothFunctionFamily he hu).differentiableAt y t)

/-- Operators of the class are linear on smooth functions. -/
theorem map_add_smul (hA : IsSmoothing e A) {u v : Y → W} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ u)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ v) (r : ℝ) :
    A (fun y => u y + r • v y) = fun y => A u y + r * A v y := by
  funext y
  have hU : IsSmoothFunctionFamily fun (s : ℝ) y => u y + s • v y :=
    (isSmoothFunctionFamily_const hu).add
      ((contMDiff_fst (I := 𝓘(ℝ)) (J := 𝓡 3)).smul (isSmoothFunctionFamily_const hv))
  have hd : ∀ y s, _root_.deriv (fun s : ℝ => u y + s • v y) s = v y := fun y s => by
    simpa using (((hasDerivAt_id s).smul_const (v y)).const_add (u y)).deriv
  have h1 : ∀ s, HasDerivAt (fun s : ℝ => A (fun y => u y + s • v y) y - s * A v y) 0 s :=
    fun s => by
    have h := ((hA.isSmoothFunctionFamily he hU).differentiableAt y s).hasDerivAt.sub
      ((hasDerivAt_id s).mul_const (A v y))
    simp only [hA.deriv he hU, hd, one_mul, sub_self] at h
    exact h
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv)
    r 0
  simp only [zero_smul, add_zero, zero_mul, sub_zero] at h2
  linarith

theorem map_add (hA : IsSmoothing e A) {u v : Y → W} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ u)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ v) : A (fun y => u y + v y) = fun y => A u y + A v y := by
  simpa using hA.map_add_smul he hu hv 1

theorem map_smul (hA : IsSmoothing e A) {u : Y → W} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ u) (r : ℝ) :
    A (fun y => r • u y) = fun y => r * A u y := by
  have h0 := hA.map_add_smul he (contMDiff_const (c := (0 : W))) hu
  have h1 : A (fun _ => 0) = fun _ => 0 := by
    have h := hA.map_add he (contMDiff_const (c := (0 : W))) (contMDiff_const (c := 0))
    simp only [add_zero] at h
    funext y
    simpa using congrFun h y
  simpa only [zero_add, h1] using h0 r

theorem map_sum (hA : IsSmoothing e A) {ι : Type*} (s : Finset ι) {u : ι → Y → W}
    (hu : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ (u i)) :
    A (fun y => ∑ i ∈ s, u i y) = fun y => ∑ i ∈ s, A (u i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hA.map_smul he (contMDiff_const (c := (0 : W))) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [hA.map_add he (hu i) (contMDiff_finsetSum fun i _ => hu i), ih]

theorem map_sub (hA : IsSmoothing e A) {u v : Y → W} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ u)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ v) : A (fun y => u y - v y) = fun y => A u y - A v y := by
  simpa [← sub_eq_add_neg] using hA.map_add_smul he hu hv (-1)

/-- **The derivative along the frame** of the value of an operator of the class. -/
theorem exists_frameDeriv (hA : IsSmoothing e A) (i : Fin 3) :
    ∃ (A₀ : (Y → W) → Y → ℝ) (A₁ : Fin 3 → (Y → W) → Y → ℝ), IsSmoothing e A₀ ∧
      (∀ m, IsSmoothing e (A₁ m)) ∧ ∀ u : Y → W, ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ u → ∀ y,
        frameDeriv e i (A u) y = A₀ u y + ∑ m, A₁ m (frameDeriv e m u) y := by
  induction hA with
  | average hζ hη hκ R l =>
    obtain ⟨κ₀, κ₁, hκ₀, hκ₁, h⟩ := exists_frameDeriv_localAverage (V := ℝ) (R := R) he hζ hη hκ i
    refine ⟨_, _, ((average (hζ.frameDeriv he i) hη hκ R l).add (average hζ hη hκ₀ R l)).add
      (sum Finset.univ fun m => average hζ (hη.frameDeriv he m) (hκ₁ m) R l),
      fun m => average hζ hη (hκ₁ m) R l, fun u hu y => ?_⟩
    refine (h _ (l.contMDiff.comp hu) y).trans ?_
    rw [Finset.sum_add_distrib, ← add_assoc]
    simp only [← frameDeriv_clm_comp hu]
    rfl
  | @mean ζ ν hζ hν l =>
    refine ⟨_, fun _ => _, mean (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i) hζ) hν l, fun _ => zero, fun u _ y => ?_⟩
    simp only [Finset.sum_const_zero, add_zero]
    have h := frameDeriv_clm_apply e i ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (∫ x, ν x * l (u x) ∂frameVolume e)) (hζ.mdifferentiableAt (by simp) (x := y))
    simpa using h
  | zero =>
    refine ⟨_, fun _ => _, zero, fun _ => zero, fun u _ y => ?_⟩
    simp only [frameDeriv, mfderiv_const, Finset.sum_const_zero, add_zero]
    rfl
  | add hA hB ihA ihB =>
    obtain ⟨A₀, A₁, h0, h1, h⟩ := ihA
    obtain ⟨B₀, B₁, h0', h1', h'⟩ := ihB
    refine ⟨_, _, h0.add h0', fun m => (h1 m).add (h1' m), fun u hu y => ?_⟩
    rw [frameDeriv_fun_add e i ((hA.contMDiff he hu).mdifferentiableAt (by simp))
      ((hB.contMDiff he hu).mdifferentiableAt (by simp)), h u hu, h' u hu, Finset.sum_add_distrib]
    ring

omit he [CompactSpace Y] in
/-- The integral of a power of a component. -/
theorem lintegral_clm_pow_le (l : W →L[ℝ] ℝ) (u : Y → W) (n : ℕ) :
    ∫⁻ y, ‖l (u y)‖ₑ ^ n ∂frameVolume e ≤
      (‖l‖₊ ^ n : ℝ≥0) * ∫⁻ y, ‖u y‖ₑ ^ n ∂frameVolume e := by
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun y => ?_
  rw [ENNReal.coe_pow, ← mul_pow]
  gcongr
  exact l.le_opENorm _

/-- **Operators of the class are bounded** from `L⁴` to bounded functions and from `L²` to `L⁴`. -/
theorem exists_pow_le [T2Space Y] (hA : IsSmoothing e A) : ∃ C : ℝ≥0, ∀ u : Y → W,
    ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ u →
      (∀ y, ‖A u y‖ₑ ^ 4 ≤ C * ∫⁻ y, ‖u y‖ₑ ^ 4 ∂frameVolume e) ∧
      ∫⁻ y, ‖A u y‖ₑ ^ 4 ∂frameVolume e ≤ C * (∫⁻ y, ‖u y‖ₑ ^ 2 ∂frameVolume e) ^ 2 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  induction hA with
  | average hζ hη hκ R l =>
    obtain ⟨C, hC⟩ := exists_localAverage_pow_le (V := ℝ) he hζ hη hκ.continuous R
    obtain ⟨C', hC'⟩ := exists_lintegral_localAverage_pow_le (V := ℝ) he hζ hη hκ R
    refine ⟨max C C' * ‖l‖₊ ^ 4, fun u hu => ⟨fun y => ?_, ?_⟩⟩
    · refine (hC _ (l.contMDiff.comp hu) y).trans ?_
      rw [ENNReal.coe_mul, mul_assoc]
      gcongr
      · exact le_max_left C C'
      · exact lintegral_clm_pow_le l u 4
    · refine (hC' _ (l.contMDiff.comp hu)).trans ?_
      rw [ENNReal.coe_mul, mul_assoc]
      gcongr
      · exact le_max_right C C'
      · refine (pow_le_pow_left' (lintegral_clm_pow_le l u 2) 2).trans_eq ?_
        rw [mul_pow, ← ENNReal.coe_pow, ← pow_mul]
  | @mean ζ ν hζ hν l =>
    set v := frameVolume e univ
    have hv : (v.toNNReal : ℝ≥0∞) = v := ENNReal.coe_toNNReal (measure_ne_top _ _)
    have hb : ∀ {ζ : Y → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ζ → ∃ C : ℝ≥0, ∀ y, ‖ζ y‖ₑ ≤ C := fun hζ => by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hζ.continuous.continuousOn
      refine ⟨C.toNNReal, fun y => ?_⟩
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC y (mem_univ y))
    obtain ⟨A, hA⟩ := hb hζ
    obtain ⟨B, hB⟩ := hb hν
    refine ⟨(A * B) ^ 4 * (v.toNNReal ^ 3 * ‖l‖₊ ^ 4), fun u hu => ?_⟩
    have hm : ∀ n, AEMeasurable (fun y => ‖l (u y)‖ₑ ^ n) (frameVolume e) := fun n =>
      ((l.continuous.comp hu.continuous).enorm.measurable.pow_const n).aemeasurable
    have h0 : ∀ y, ‖ζ y * ∫ x, ν x * l (u x) ∂frameVolume e‖ₑ ≤
        A * B * ∫⁻ x, ‖l (u x)‖ₑ ∂frameVolume e := fun y => by
      rw [enorm_mul, mul_assoc, ← lintegral_const_mul' _ _ (by simp)]
      refine mul_le_mul' (hA y) ((enorm_integral_le_lintegral_enorm _).trans
        (lintegral_mono fun x => ?_))
      rw [enorm_mul]
      exact mul_le_mul' (hB x) le_rfl
    have h1 : ∀ y, ‖ζ y * ∫ x, ν x * l (u x) ∂frameVolume e‖ₑ ^ 4 ≤
        (A * B) ^ 4 * (v ^ 2 * (∫⁻ y, ‖l (u y)‖ₑ ^ 2 ∂frameVolume e) ^ 2) := fun y => by
      refine (pow_le_pow_left' (h0 y) 4).trans ?_
      rw [mul_pow]
      gcongr
      rw [← mul_pow, show 4 = 2 * 2 from rfl, pow_mul]
      exact pow_le_pow_left' (lintegral_sq_le (by simpa using hm 1)) 2
    have h2 := lintegral_sq_le (hm 2)
    simp only [← pow_mul] at h2
    refine ⟨fun y => ?_, ?_⟩
    · calc _ ≤ (A * B) ^ 4 * (v ^ 2 * (v * ((‖l‖₊ ^ 4 : ℝ≥0) * ∫⁻ y, ‖u y‖ₑ ^ 4 ∂frameVolume e))) :=
            (h1 y).trans (by
              gcongr
              exact h2.trans (mul_le_mul' le_rfl (lintegral_clm_pow_le l u 4)))
        _ = _ := by
            push_cast
            rw [hv]
            ring
    · refine (lintegral_mono h1).trans ?_
      rw [lintegral_const]
      calc _ ≤ (A * B) ^ 4 *
            (v ^ 2 * ((‖l‖₊ ^ 2 : ℝ≥0) * ∫⁻ y, ‖u y‖ₑ ^ 2 ∂frameVolume e) ^ 2) * v := by
            gcongr
            exact lintegral_clm_pow_le l u 2
        _ = _ := by
            push_cast
            rw [hv]
            ring
  | zero => exact ⟨0, fun u _ => by simp⟩
  | add hA hB ihA ihB =>
    obtain ⟨C, hC⟩ := ihA
    obtain ⟨C', hC'⟩ := ihB
    have h4 : ∀ a b : ℝ, ‖a + b‖ₑ ^ 4 ≤ 8 * (‖a‖ₑ ^ 4 + ‖b‖ₑ ^ 4) := fun a b => by
      calc ‖a + b‖ₑ ^ 4 ≤ ((‖a‖ₑ + ‖b‖ₑ) ^ 2) ^ 2 := by
            rw [← pow_mul]
            exact pow_le_pow_left' (enorm_add_le a b) 4
        _ ≤ (2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2)) ^ 2 := pow_le_pow_left' (add_sq_le _ _) 2
        _ ≤ 4 * (2 * ((‖a‖ₑ ^ 2) ^ 2 + (‖b‖ₑ ^ 2) ^ 2)) := by
            rw [mul_pow]
            exact mul_le_mul' (by norm_num) (add_sq_le _ _)
        _ = _ := by ring
    refine ⟨8 * (C + C'), fun u hu => ⟨fun y => (h4 _ _).trans ?_, ?_⟩⟩
    · push_cast
      rw [mul_assoc, add_mul]
      gcongr
      exacts [(hC u hu).1 y, (hC' u hu).1 y]
    · refine (lintegral_mono fun y => h4 _ _).trans ?_
      rw [lintegral_const_mul' _ _ (by simp),
        lintegral_add_left ((hA.contMDiff he hu).continuous.enorm.measurable.pow_const 4)]
      push_cast
      rw [mul_assoc, add_mul]
      gcongr
      exacts [(hC u hu).2, (hC' u hu).2]

end IsSmoothing

end FurtherProofs.MonopoleKnot
