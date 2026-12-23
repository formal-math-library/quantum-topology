/-
The Sobolev norms of pairs of monopole Floer theory as sizes of paths of functions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PathNorm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Scales

/-!
# Sobolev norms of pairs and sizes of functions

A pair of a one-form and a spinor on a three-manifold with a frame is a function with values in a
vector space.  Its Sobolev norms on a slice and on the cylinder are equivalent to the sizes of this
function.

## Main definitions

* `FurtherProofs.MonopoleKnot.fieldFunction x`: the function.
* `FurtherProofs.MonopoleKnot.IsSobolevNorm e ρ D N`: norms of pairs equivalent to sizes.

## Main results

* `FurtherProofs.MonopoleKnot.isSobolevNorm_slice`: the norms on a slice.
* `FurtherProofs.MonopoleKnot.isSobolevNorm_cylinder`: the norms on the cylinder.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The values of pairs of a one-form and a spinor. -/
abbrev FieldValue : Type := (Fin 3 → ℝ) × ℍ[ℝ]

/-- The pair as a function with values in one vector space. -/
def fieldFunction {Y : Type*} (x : MonopoleFloer.Field Y) (y : Y) : FieldValue :=
  (x.1 y, x.2 y)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- Smooth families of pairs are smooth families of functions. -/
theorem isSmoothFamily_iff {z : P → MonopoleFloer.Field Y} :
    IsSmoothFamily z ↔ IsSmoothFunctionFamily fun p => fieldFunction (z p) :=
  ⟨fun h => h.1.prodMk_space h.2, fun h => ⟨(ContinuousLinearMap.fst ℝ _ _).contMDiff.comp h,
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℍ[ℝ]).contMDiff.comp h⟩⟩

/-- The norms `N k` of smooth paths of pairs are equivalent to the sizes of the functions. -/
def IsSobolevNorm [MeasurableSpace Y] (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (ρ : Measure (ℝ × Y)) (D : Finset (Option (Fin 3)))
    (N : ℕ → (ℝ → MonopoleFloer.Field Y) → ℝ) : Prop :=
  ∀ k, ∃ C : ℝ≥0, ∀ z : ℝ → MonopoleFloer.Field Y, IsSmoothFamily z → 0 ≤ N k z ∧
    pathSize e ρ D k (fun t => fieldFunction (z t)) ≤ C * ENNReal.ofReal (N k z ^ 2) ∧
    ENNReal.ofReal (N k z ^ 2) ≤ C * pathSize e ρ D k fun t => fieldFunction (z t)

variable [IsManifold (𝓡 3) ∞ Y] (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
include he

/-- Derivatives of a bounded linear map applied to a function. -/
theorem derivNormSq_clm_le (L : V →L[ℝ] V') (l : ℕ) {f : Y → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f)
    (y : Y) : derivNormSq e l (fun y => L (f y)) y ≤ ‖L‖ ^ 2 * derivNormSq e l f y := by
  induction l generalizing f with
  | zero =>
    simp only [derivNormSq, ← mul_pow]
    gcongr
    exact L.le_opNorm _
  | succ l ih =>
    simp only [derivNormSq, frameDeriv_clm_comp hf, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf)

/-- Derivatives of a function are bounded by those of the components. -/
theorem derivNormSq_prod_le (l : ℕ) {f : Y → FieldValue}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, FieldValue) ∞ f) (y : Y) : derivNormSq e l f y ≤
      derivNormSq e l (fun y => (f y).2) y + ∑ i, derivNormSq e l (fun y => (f y).1 i) y := by
  induction l generalizing f with
  | zero =>
    have h : ∀ i, 0 ≤ ‖(f y).1 i‖ ^ 2 := fun i => sq_nonneg _
    have h1 : ‖(f y).1‖ ^ 2 ≤ ∑ i, ‖(f y).1 i‖ ^ 2 := by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖(f y).1 i‖
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ‖(f y).1 i‖ ^ 2) (fun i _ => h i)
        (Finset.mem_univ i))
      gcongr
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi
    simp only [derivNormSq, Prod.norm_def]
    rcases max_choice ‖(f y).1‖ ‖(f y).2‖ with h2 | h2 <;> rw [h2]
    · exact h1.trans (le_add_of_nonneg_left (sq_nonneg _))
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h i)
  | succ l ih =>
    simp only [derivNormSq]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ =>
      (ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he m) hf)).trans_eq ?_
    have h2 := frameDeriv_clm_comp (e := e) hf (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℍ[ℝ]) m
    have h1 := fun i => frameDeriv_clm_comp (e := e) hf
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ])) m
    simp only [ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply] at h1 h2
    simp only [h1, h2]

variable [MeasurableSpace Y] [BorelSpace Y] {ρ : Measure (ℝ × Y)}

/-- Sizes in the directions of the slices through sums of squares of derivatives. -/
theorem pathSize_sliceDirections (k : ℕ) {u : ℝ → Y → V} (hu : IsSmoothFunctionFamily u) :
    pathSize e ρ sliceDirections k u =
      ∑ l ∈ Finset.range (k + 1), ∫⁻ p, ENNReal.ofReal (derivNormSq e l (u p.1) p.2) ∂ρ := by
  have h0 : ∀ v : ℝ → Y → V, ∫⁻ p, ‖v p.1 p.2‖ₑ ^ 2 ∂ρ =
      ∫⁻ p, ENNReal.ofReal (derivNormSq e 0 (v p.1) p.2) ∂ρ := fun v => by
    simp only [derivNormSq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  induction k generalizing u with
  | zero => simpa [pathSize] using h0 u
  | succ k ih =>
    rw [Finset.sum_range_succ', pathSize, h0, add_comm]
    congr 1
    simp only [sliceDirections, Finset.sum_map] at ih ⊢
    simp only [ih (hu.pathDeriv he _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hm : ∀ i : Fin 3, Measurable fun p : ℝ × Y => ENNReal.ofReal
        (derivNormSq e l (pathDeriv e (some i) u p.1) p.2) := fun i =>
      (continuous_derivNormSq_family he l (hu.pathDeriv he (some i))).measurable.ennreal_ofReal
    refine (lintegral_finsetSum _ fun i _ => hm i).symm.trans (lintegral_congr fun p => ?_)
    exact (ENNReal.ofReal_sum_of_nonneg fun i _ => derivNormSq_nonneg _ _ _).symm

variable [CompactSpace Y]

/-- **The norms of pairs are equivalent to sizes**, integrated over the time for any measure. -/
theorem lintegral_fieldNorm_sq {μ : Measure ℝ} [SFinite μ] (k : ℕ)
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
    pathSize e (μ.prod (frameVolume e)) sliceDirections k (fun t => fieldFunction (z t)) ≤
        ∫⁻ t, ENNReal.ofReal (fieldNorm e k (z t) ^ 2) ∂μ ∧
      ∫⁻ t, ENNReal.ofReal (fieldNorm e k (z t) ^ 2) ∂μ ≤
        4 * pathSize e (μ.prod (frameVolume e)) sliceDirections k fun t => fieldFunction (z t) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hu := isSmoothFamily_iff.1 hz
  set N : ℕ → ℝ × Y → ℝ := fun l p => derivNormSq e l (z p.1).2 p.2 +
    ∑ i, derivNormSq e l (fun y => (z p.1).1 y i) p.2 with hN
  have hc : ∀ l, Continuous (N l) := fun l =>
    (continuous_derivNormSq_family he l (F := fun t => (z t).2) hz.2).add
      (continuous_finsetSum Finset.univ fun i _ => continuous_derivNormSq_family he l
        (F := fun t y => (z t).1 y i) (hz.form_apply i))
  have h0 : ∀ l p, 0 ≤ N l p := fun l p => add_nonneg (derivNormSq_nonneg _ _ _)
    (Finset.sum_nonneg fun i _ => derivNormSq_nonneg _ _ _)
  have h1 : ∀ t, ENNReal.ofReal (fieldNorm e k (z t) ^ 2) =
      ∑ l ∈ Finset.range (k + 1), ∫⁻ y, ENNReal.ofReal (N l (t, y)) ∂frameVolume e := fun t => by
    rw [fieldNorm, Real.sq_sqrt (Finset.sum_nonneg fun l _ => integral_nonneg fun y => h0 l (t, y)),
      ENNReal.ofReal_sum_of_nonneg fun l _ => integral_nonneg fun y => h0 l (t, y)]
    exact Finset.sum_congr rfl fun l _ => ofReal_integral_eq_lintegral_ofReal
      (integrable_frameVolume he ((hc l).comp (Continuous.prodMk_right t))) (ae_of_all _ fun y =>
        h0 l (t, y))
  have hm : ∀ l, Measurable fun p => ENNReal.ofReal (N l p) := fun l =>
    (hc l).measurable.ennreal_ofReal
  have h2 : ∫⁻ t, ENNReal.ofReal (fieldNorm e k (z t) ^ 2) ∂μ =
      ∑ l ∈ Finset.range (k + 1), ∫⁻ p, ENNReal.ofReal (N l p) ∂μ.prod (frameVolume e) := by
    simp only [h1]
    rw [lintegral_finsetSum _ fun l _ => (hm l).lintegral_prod_right']
    exact Finset.sum_congr rfl fun l _ => (lintegral_prod _ (hm l).aemeasurable).symm
  rw [h2, pathSize_sliceDirections he k hu, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun l _ => lintegral_mono fun p => ENNReal.ofReal_le_ofReal
    (derivNormSq_prod_le he l (hu.contMDiff p.1) p.2), Finset.sum_le_sum fun l _ => ?_⟩
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun p => ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (L : FieldValue →L[ℝ] V), ‖L‖ ≤ 1 → derivNormSq e l
        (fun y => L (fieldFunction (z p.1) y)) p.2 ≤ derivNormSq e l (fieldFunction (z p.1)) p.2 :=
    fun L hL => (derivNormSq_clm_le he L l (hu.contMDiff p.1) p.2).trans
      (mul_le_of_le_one_left (derivNormSq_nonneg _ _ _) (pow_le_one₀ (norm_nonneg _) hL))
  have h4 := h3 (ContinuousLinearMap.snd ℝ _ _) (ContinuousLinearMap.norm_snd_le ..)
  have h5 := fun i => h3 ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ])) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun w => by
        rw [one_mul]
        exact (norm_le_pi_norm w.1 i).trans (norm_fst_le w))
  have h6 := add_le_add h4 (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h5 i)
  refine h6.trans_eq ?_
  simp
  ring

/-- **The norms of pairs on a slice are equivalent to sizes.** -/
theorem isSobolevNorm_slice :
    IsSobolevNorm e (sliceMeasure e) sliceDirections fun k z => fieldNorm e k (z 0) :=
  fun k => ⟨4, fun z hz => by
    have h := lintegral_fieldNorm_sq (μ := Measure.dirac 0) he k hz
    rw [lintegral_dirac] at h
    exact ⟨Real.sqrt_nonneg _, h.1.trans (le_mul_of_one_le_left' (by norm_num)), h.2⟩⟩

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- Higher derivatives in the time are smooth. -/
theorem isSmoothFunctionFamily_iterate {u : ℝ → Y → V} (hu : IsSmoothFunctionFamily u) (j : ℕ) :
    IsSmoothFunctionFamily ((pathDeriv e none)^[j] u) := by
  induction j with
  | zero => exact hu
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.pathDeriv he none

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- Higher derivatives in the time commute with the derivatives along the frame. -/
theorem iterate_pathDeriv_comm {u : ℝ → Y → V} (hu : IsSmoothFunctionFamily u) (i : Fin 3) (j : ℕ) :
    (pathDeriv e none)^[j] (pathDeriv e (some i) u) =
      pathDeriv e (some i) ((pathDeriv e none)^[j] u) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact funext fun t => funext fun y =>
      deriv_frameDeriv (isSmoothFunctionFamily_iterate he hu j) i t y

omit [CompactSpace Y] [BorelSpace Y] in
/-- All derivatives through the derivatives in the time and those of the slices. -/
theorem pathSize_univ_le_sum (k : ℕ) {u : ℝ → Y → V} (hu : IsSmoothFunctionFamily u) :
    pathSize e ρ Finset.univ k u ≤ 3 ^ k * ∑ j ∈ Finset.range (k + 1),
      pathSize e ρ sliceDirections (k - j) ((pathDeriv e none)^[j] u) := by
  induction k generalizing u with
  | zero => simp [pathSize]
  | succ k ih =>
    set T := ∑ j ∈ Finset.range (k + 1 + 1),
      pathSize e ρ sliceDirections (k + 1 - j) ((pathDeriv e none)^[j] u) with hT
    have h0 : ∫⁻ p, ‖u p.1 p.2‖ₑ ^ 2 ∂ρ ≤ T := by
      rw [hT, Finset.sum_range_succ']
      exact (pathSize_zero_le u).trans le_add_self
    have h1 : pathSize e ρ Finset.univ k (pathDeriv e none u) ≤ 3 ^ k * T := by
      refine (ih (hu.pathDeriv he none)).trans ?_
      gcongr
      rw [hT, Finset.sum_range_succ' _ (k + 1)]
      simp only [Function.iterate_succ_apply, Nat.add_sub_add_right]
      exact le_self_add
    have h2 : ∑ i : Fin 3, pathSize e ρ Finset.univ k (pathDeriv e (some i) u) ≤ 3 ^ k * T := by
      refine (Finset.sum_le_sum fun i _ => ih (hu.pathDeriv he (some i))).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      gcongr
      rw [hT, Finset.sum_range_succ _ (k + 1)]
      refine (Finset.sum_le_sum fun j hj => ?_).trans le_self_add
      simp only [iterate_pathDeriv_comm he hu]
      rw [Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), pathSize]
      simp only [sliceDirections, Finset.sum_map]
      exact le_add_self
    rw [pathSize, Fintype.sum_option]
    calc _ ≤ T + (3 ^ k * T + 3 ^ k * T) := add_le_add h0 (add_le_add h1 h2)
      _ ≤ 3 ^ k * T + (3 ^ k * T + 3 ^ k * T) := by
          gcongr
          exact le_mul_of_one_le_left' (one_le_pow₀ (by norm_num))
      _ = _ := by ring

omit [CompactSpace Y] [BorelSpace Y] [IsManifold (𝓡 3) ∞ Y] he in
/-- The derivatives in the time cost an order each. -/
theorem pathSize_iterate_le {j k : ℕ} (hjk : j ≤ k) (u : ℝ → Y → V) :
    pathSize e ρ sliceDirections (k - j) ((pathDeriv e none)^[j] u) ≤
      pathSize e ρ Finset.univ k u := by
  refine (pathSize_mono_directions (Finset.subset_univ _) _ _).trans ?_
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    refine le_trans ?_ (ih (by lia))
    rw [Function.iterate_succ_apply', show k - j = k - (j + 1) + 1 by lia]
    exact pathSize_pathDeriv_le (Finset.mem_univ _) _

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] he in
/-- The higher derivatives in the time of a path of pairs. -/
theorem fieldFunction_timeDeriv {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (j : ℕ) :
    (fun t => fieldFunction (timeDeriv j z t)) =
      (pathDeriv e none)^[j] fun t => fieldFunction (z t) := by
  induction j with
  | zero => simp [timeDeriv]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext t y
    have h := (MonopoleFloer.isSmoothFamily_timeDeriv hz j)
    have h1 := (contDiff_of_isSmoothFamily h y)
    refine Eq.trans ?_ (((h1.1.differentiable (by simp) t).hasDerivAt.prodMk
      (h1.2.differentiable (by simp) t).hasDerivAt).deriv).symm
    simp only [fieldFunction, timeDeriv, iteratedDeriv_succ]

/-- **The norms of paths of pairs on the cylinder are equivalent to sizes.** -/
theorem isSobolevNorm_cylinder :
    IsSobolevNorm e (cylinderMeasure e) Finset.univ (pathNormNat e) := by
  refine fun k => ⟨3 ^ k + 4 * (k + 1), fun z hz => ⟨Real.sqrt_nonneg _, ?_⟩⟩
  have h1 : ENNReal.ofReal (pathNormNat e k z ^ 2) = ∑ j ∈ Finset.range (k + 1),
      ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (fieldNorm e (k - j) (timeDeriv j z t) ^ 2) := by
    have h0 : ∀ j, 0 ≤ ∫ t in Icc (0 : ℝ) 1, fieldNorm e (k - j) (timeDeriv j z t) ^ 2 := fun j =>
      integral_nonneg fun t => sq_nonneg _
    rw [pathNormNat, Real.sq_sqrt (Finset.sum_nonneg fun j _ => h0 j),
      ENNReal.ofReal_sum_of_nonneg fun j _ => h0 j]
    exact Finset.sum_congr rfl fun j _ => ofReal_integral_eq_lintegral_ofReal
      (continuous_fieldNorm_sq he (MonopoleFloer.isSmoothFamily_timeDeriv hz j) _).integrableOn_Icc
      (ae_of_all _ fun t => sq_nonneg _)
  have h2 := fun j => lintegral_fieldNorm_sq (μ := volume.restrict (Icc (0 : ℝ) 1)) he (k - j)
    (MonopoleFloer.isSmoothFamily_timeDeriv hz j)
  simp only [fieldFunction_timeDeriv (e := e) hz] at h2
  push_cast
  rw [h1]
  refine ⟨(pathSize_univ_le_sum he k (isSmoothFamily_iff.1 hz)).trans ?_,
    (Finset.sum_le_sum fun j _ => (h2 j).2).trans ?_⟩
  · gcongr with j
    exacts [le_self_add, (h2 j).1]
  · refine (Finset.sum_le_sum fun j hj => mul_le_mul' le_rfl (pathSize_iterate_le
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) _)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, cylinderMeasure, ← mul_assoc]
    gcongr
    push_cast
    rw [mul_comm]
    exact le_add_self

end FurtherProofs.MonopoleKnot
