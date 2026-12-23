/-
Products with smoothing operators in square mean on a slice and on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Product

/-!
# Two scales of Sobolev spaces

Products with smoothing operators are bounded on a closed three-manifold `Y` as soon as the two
factors together have one derivative, and on the cylinder `[0, 1] × Y` as soon as they have two.

## Main definitions

* `FurtherProofs.MonopoleKnot.sliceMeasure e`, `FurtherProofs.MonopoleKnot.cylinderMeasure e`:
  the volumes of a slice and of the cylinder.
* `FurtherProofs.MonopoleKnot.sliceDirections`: the directions of the slices.

## Main results

* `FurtherProofs.MonopoleKnot.isScale_slice`, `FurtherProofs.MonopoleKnot.isScale_cylinder`.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Set Manifold Manifold.SobolevEmbedding

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The directions of the slices of the cylinder. -/
def sliceDirections : Finset (Option (Fin 3)) := Finset.univ.map .some

/-- The volume of the slice at the time zero. -/
def sliceMeasure (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) : Measure (ℝ × Y) :=
  (Measure.dirac 0).prod (frameVolume e)

/-- The volume of the cylinder over the unit interval. -/
def cylinderMeasure (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) : Measure (ℝ × Y) :=
  (volume.restrict (Icc 0 1)).prod (frameVolume e)

/-- The square of a function and its derivatives in the mean. -/
def sobolevSq (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (u : Y → W) : ℝ≥0∞ :=
  (∫⁻ y, ‖u y‖ₑ ^ 2 ∂frameVolume e) + ∑ i, ∫⁻ y, ‖frameDeriv e i u y‖ₑ ^ 2 ∂frameVolume e

theorem lintegral_mul_sq_le {S : Type*} [MeasurableSpace S] {μ : Measure S} {f g : S → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ s, f s * g s ∂μ) ^ 2 ≤ (∫⁻ s, f s ^ 2 ∂μ) * ∫⁻ s, g s ^ 2 ∂μ := by
  refine (pow_le_pow_left' (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf hg) 2).trans_eq ?_
  rw [mul_pow]
  simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

variable [CompactSpace Y] [T2Space Y] [FiniteDimensional ℝ W]
  (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
include he

omit [T2Space Y] [FiniteDimensional ℝ W] in
/-- The size of a smooth path on the cylinder is finite. -/
theorem pathSize_cylinderMeasure_ne_top (k : ℕ) {u : ℝ → Y → W} (hu : IsSmoothFunctionFamily u) :
    pathSize e (cylinderMeasure e) Finset.univ k u ≠ ⊤ := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have : IsFiniteMeasure (cylinderMeasure e) := by unfold cylinderMeasure; infer_instance
  refine pathSize_ne_top he (isCompact_Icc.prod isCompact_univ (s := Icc (0 : ℝ) 1)) ?_ k hu
  rw [cylinderMeasure, compl_prod_eq_union, compl_univ, prod_empty, union_empty, Measure.prod_prod,
    Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty, zero_mul]

/-- **The Sobolev embedding** of the closed three-manifold in `L⁴`, for squares. -/
theorem exists_lintegral_pow_four_le : ∃ C : ℝ≥0, ∀ u : Y → W, ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ u →
    ∫⁻ y, ‖u y‖ₑ ^ 4 ∂frameVolume e ≤ C * sobolevSq e u ^ 2 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_sobolev (V := W) (by simp) he (p := 4) (by norm_num)
  refine ⟨C ^ 4 * 8 ^ 2, fun u hu => ?_⟩
  have hm : ∀ {f : Y → W}, ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ f → MemLp f 2 (frameVolume e) := fun hf =>
    hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ (frameDeriv e i u) := fun i =>
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hu
  have h := (hC u (fun i => frameDeriv e i u) (hm hu) (fun i => hm (hd i))
    fun i => isWeakFrameDeriv_frameDeriv he i (hu.of_le (by simp))).2
  have h4 := eLpNorm_pow_eq (frameVolume e) u four_ne_zero
  have h2 : ∀ f : Y → W, eLpNorm f 2 (frameVolume e) ^ 2 = ∫⁻ y, ‖f y‖ₑ ^ 2 ∂frameVolume e :=
    fun f => eLpNorm_pow_eq (frameVolume e) f two_ne_zero
  have h3 : ∀ a b c d : ℝ≥0∞, (a + (b + c + d)) ^ 2 ≤ 8 * (a ^ 2 + (b ^ 2 + c ^ 2 + d ^ 2)) :=
    fun a b c d => by
    calc _ ≤ 2 * (a ^ 2 + 2 * (2 * (b ^ 2 + c ^ 2) + d ^ 2)) := by
          refine (add_sq_le _ _).trans ?_
          gcongr
          refine (add_sq_le _ _).trans ?_
          gcongr
          exact add_sq_le _ _
      _ ≤ 2 * (4 * a ^ 2 + 2 * (2 * (b ^ 2 + c ^ 2) + 2 * d ^ 2)) := by
          gcongr
          · exact le_mul_of_one_le_left' (by norm_num)
          · exact le_mul_of_one_le_left' (by norm_num)
      _ = _ := by ring
  rw [← h4]
  refine (pow_le_pow_left' h 4).trans ?_
  rw [mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul (_ + _), ENNReal.coe_mul, mul_assoc]
  push_cast
  rw [← mul_pow 8]
  gcongr
  simp only [sobolevSq, ← h2, Fin.sum_univ_three]
  exact h3 _ _ _ _

/-- Products of a smoothing operator with a function on a slice. -/
theorem exists_lintegral_smul_le {A : (Y → W) → Y → ℝ} (hA : IsSmoothing e A) :
    ∃ C : ℝ≥0, ∀ u w : Y → W, ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ u → ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ w →
      ∫⁻ y, ‖A u y • w y‖ₑ ^ 2 ∂frameVolume e ≤
        C * (sobolevSq e u * ∫⁻ y, ‖w y‖ₑ ^ 2 ∂frameVolume e) ∧
      ∫⁻ y, ‖A u y • w y‖ₑ ^ 2 ∂frameVolume e ≤
        C * ((∫⁻ y, ‖u y‖ₑ ^ 2 ∂frameVolume e) * sobolevSq e w) := by
  obtain ⟨C, hC⟩ := exists_lintegral_pow_four_le (W := W) he
  obtain ⟨C', hC'⟩ := hA.exists_pow_le he
  have hsq : ((NNReal.sqrt (C' * C) : ℝ≥0) : ℝ≥0∞) ^ 2 = C' * C := by
    rw [← ENNReal.coe_pow, NNReal.sq_sqrt, ENNReal.coe_mul]
  refine ⟨NNReal.sqrt (C' * C), fun u w hu hw => ⟨?_, ?_⟩⟩
  · rw [← mul_assoc, ← lintegral_const_mul _ (hw.continuous.enorm.measurable.pow_const 2)]
    refine lintegral_mono fun y => ?_
    rw [enorm_smul, mul_pow]
    gcongr
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [mul_pow, hsq, ← pow_mul, mul_assoc]
    exact ((hC' u hu).1 y).trans (by gcongr; exact hC u hu)
  · refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    simp only [enorm_smul, mul_pow]
    refine (lintegral_mul_sq_le
      ((hA.contMDiff he hu).continuous.enorm.measurable.pow_const 2).aemeasurable
      (hw.continuous.enorm.measurable.pow_const 2).aemeasurable).trans ?_
    simp only [← pow_mul]
    rw [hsq, mul_mul_mul_comm]
    exact mul_le_mul' (hC' u hu).2 (hC w hw)

omit [T2Space Y] [FiniteDimensional ℝ W] in
theorem lintegral_sliceMeasure {f : ℝ × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂sliceMeasure e = ∫⁻ y, f (0, y) ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  rw [sliceMeasure, lintegral_prod _ hf.aemeasurable, lintegral_dirac' _ hf.lintegral_prod_right']

omit [T2Space Y] [FiniteDimensional ℝ W] in
/-- The sizes of lowest order on the slice. -/
theorem pathSize_sliceMeasure {u : ℝ → Y → W} (hu : IsSmoothFunctionFamily u) :
    pathSize e (sliceMeasure e) sliceDirections 0 u = ∫⁻ y, ‖u 0 y‖ₑ ^ 2 ∂frameVolume e ∧
      pathSize e (sliceMeasure e) sliceDirections 1 u = sobolevSq e (u 0) := by
  have h : ∀ {u : ℝ → Y → W}, IsSmoothFunctionFamily u →
      ∫⁻ p, ‖u p.1 p.2‖ₑ ^ 2 ∂sliceMeasure e = ∫⁻ y, ‖u 0 y‖ₑ ^ 2 ∂frameVolume e := fun hu =>
    lintegral_sliceMeasure he (hu.continuous.enorm.measurable.pow_const 2)
  refine ⟨h hu, ?_⟩
  simp only [pathSize, sliceDirections, Finset.sum_map, sobolevSq, h hu, h (hu.pathDeriv he _)]
  rfl

/-- **Products on a slice** need one derivative. -/
theorem isScale_slice : IsScale e W (sliceMeasure e) sliceDirections 1 where
  some_mem i := by simp [sliceDirections]
  exists_smul_le A hA p q hpq := by
    obtain ⟨C, hC⟩ := exists_lintegral_smul_le he hA
    refine ⟨C, fun u w hu hw => ?_⟩
    have hAu := (hA.isSmoothFunctionFamily he hu).smul hw
    rw [lintegral_sliceMeasure he (f := fun p => ‖A (u p.1) p.2 • w p.1 p.2‖ₑ ^ 2)
      (hAu.continuous.enorm.measurable.pow_const 2)]
    obtain ⟨h1, h2⟩ := hC (u 0) (w 0) (hu.contMDiff 0) (hw.contMDiff 0)
    rw [← (pathSize_sliceMeasure he hu).2, ← (pathSize_sliceMeasure he hw).1] at h1
    rw [← (pathSize_sliceMeasure he hu).1, ← (pathSize_sliceMeasure he hw).2] at h2
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact h2.trans (by gcongr; exact pathSize_mono (by lia) w)
    · exact h1.trans (by gcongr <;> exact pathSize_mono (by lia) _)

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace Y]
  [ChartedSpace Space Y] [CompactSpace Y] [T2Space Y] he in
/-- A function on the unit interval is bounded by itself and its derivative in square mean. -/
theorem enorm_sq_le_lintegral {g : ℝ → W} (hg : ContDiff ℝ ∞ g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖g t‖ₑ ^ 2 ≤ 2 * ((∫⁻ s in Icc (0 : ℝ) 1, ‖g s‖ₑ ^ 2) +
      ∫⁻ s in Icc (0 : ℝ) 1, ‖deriv g s‖ₑ ^ 2) := by
  have hd : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖g t‖ₑ ^ 2 ≤
      2 * (‖g s‖ₑ ^ 2 + ∫⁻ s in Icc (0 : ℝ) 1, ‖deriv g s‖ₑ ^ 2) := fun s hs => by
    have h2 : ‖g t - g s‖ₑ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ‖deriv g s‖ₑ := by
      rw [← intervalIntegral.integral_deriv_eq_sub (fun r _ => hg.differentiable (by simp) r)
        (hd.intervalIntegrable s t), ← ofReal_norm, intervalIntegral.norm_intervalIntegral_eq,
        ofReal_norm]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_set ?_)
      exact uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)
    have h3 := lintegral_sq_le (μ := volume.restrict (Icc (0 : ℝ) 1))
      hd.enorm.measurable.aemeasurable
    simp only [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      one_mul] at h3
    calc ‖g t‖ₑ ^ 2 ≤ (‖g s‖ₑ + ‖g t - g s‖ₑ) ^ 2 := by
          gcongr
          simpa using enorm_add_le (g s) (g t - g s)
      _ ≤ _ := (add_sq_le _ _).trans (by gcongr; exact (pow_le_pow_left' h2 2).trans h3)
  have h4 := setLIntegral_mono' (μ := volume) measurableSet_Icc h1
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right _ measurable_const] at h4
  simpa using h4

omit [T2Space Y] [FiniteDimensional ℝ W] in
theorem lintegral_cylinderMeasure {f : ℝ × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂cylinderMeasure e = ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ y, f (t, y) ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  exact lintegral_prod _ hf.aemeasurable

omit [T2Space Y] in
/-- The slices of a path are bounded by the sizes on the cylinder. -/
theorem lintegral_slice_le {u : ℝ → Y → W} (hu : IsSmoothFunctionFamily u) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫⁻ y, ‖u t y‖ₑ ^ 2 ∂frameVolume e ≤ 2 * pathSize e (cylinderMeasure e) Finset.univ 1 u := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hsw : ∀ {v : ℝ → Y → W}, IsSmoothFunctionFamily v →
      ∫⁻ y, ∫⁻ s in Icc (0 : ℝ) 1, ‖v s y‖ₑ ^ 2 ∂volume ∂frameVolume e =
        ∫⁻ p, ‖v p.1 p.2‖ₑ ^ 2 ∂cylinderMeasure e := fun {v} hv => by
    rw [lintegral_cylinderMeasure he (hv.continuous.enorm.measurable.pow_const 2)]
    exact (lintegral_lintegral_swap
      (hv.continuous.enorm.measurable.pow_const 2).aemeasurable).symm
  have hm : Measurable fun y => ∫⁻ s in Icc (0 : ℝ) 1, ‖u s y‖ₑ ^ 2 :=
    (hu.continuous.enorm.measurable.pow_const 2).lintegral_prod_left'
  refine (lintegral_mono fun y => enorm_sq_le_lintegral (hu.contDiff y) ht).trans ?_
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left hm, hsw hu,
    hsw (v := fun s y => deriv (fun s => u s y) s) hu.deriv]
  gcongr
  exact add_le_add le_rfl (Finset.single_le_sum (f := fun i => pathSize e (cylinderMeasure e)
    Finset.univ 0 (pathDeriv e i u)) (fun _ _ => zero_le) (Finset.mem_univ none))

omit [T2Space Y] in
/-- The slices of a path and their derivatives are bounded by the sizes on the cylinder. -/
theorem sobolevSq_slice_le {u : ℝ → Y → W} (hu : IsSmoothFunctionFamily u) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    sobolevSq e (u t) ≤ 4 * pathSize e (cylinderMeasure e) Finset.univ 2 u := by
  have h : ∑ i : Fin 3, ∫⁻ y, ‖frameDeriv e i (u t) y‖ₑ ^ 2 ∂frameVolume e ≤
      2 * pathSize e (cylinderMeasure e) Finset.univ 2 u := by
    refine (Finset.sum_le_sum fun i _ =>
      lintegral_slice_le he (hu.pathDeriv he (some i)) ht).trans ?_
    rw [← Finset.mul_sum]
    gcongr
    rw [pathSize, Fintype.sum_option]
    exact le_add_self.trans le_add_self
  calc _ ≤ 2 * pathSize e (cylinderMeasure e) Finset.univ 2 u + _ :=
        add_le_add ((lintegral_slice_le he hu ht).trans
          (by gcongr; exact pathSize_mono (by simp) u)) h
    _ = _ := by ring

omit [T2Space Y] [FiniteDimensional ℝ W] in
/-- The slices of a path and their derivatives, integrated over the time. -/
theorem lintegral_sobolevSq_le {u : ℝ → Y → W} (hu : IsSmoothFunctionFamily u) :
    ∫⁻ t in Icc (0 : ℝ) 1, sobolevSq e (u t) ≤ pathSize e (cylinderMeasure e) Finset.univ 1 u := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hm : ∀ {v : ℝ → Y → W}, IsSmoothFunctionFamily v →
      Measurable fun t => ∫⁻ y, ‖v t y‖ₑ ^ 2 ∂frameVolume e := fun hv =>
    (hv.continuous.enorm.measurable.pow_const 2).lintegral_prod_right'
  have h : ∀ {v : ℝ → Y → W}, IsSmoothFunctionFamily v →
      ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ y, ‖v t y‖ₑ ^ 2 ∂frameVolume e =
        ∫⁻ p, ‖v p.1 p.2‖ₑ ^ 2 ∂cylinderMeasure e := fun hv =>
    (lintegral_cylinderMeasure he (hv.continuous.enorm.measurable.pow_const 2)).symm
  simp only [sobolevSq]
  rw [lintegral_add_left (hm hu), lintegral_finsetSum _ fun i _ => hm (hu.frameDeriv he i), h hu,
    pathSize, Fintype.sum_option]
  refine add_le_add le_rfl (le_trans (Finset.sum_le_sum fun i _ => ?_) le_add_self)
  rw [h (hu.frameDeriv he i)]
  rfl

/-- **Products on the cylinder** need two derivatives. -/
theorem isScale_cylinder : IsScale e W (cylinderMeasure e) Finset.univ 2 where
  some_mem i := Finset.mem_univ _
  exists_smul_le A hA p q hpq := by
    have := isLocallyFiniteMeasure_frameVolume he
    have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
    obtain ⟨C, hC⟩ := exists_lintegral_smul_le he hA
    refine ⟨4 * C, fun u w hu hw => ?_⟩
    have hAu := (hA.isSmoothFunctionFamily he hu).smul hw
    rw [lintegral_cylinderMeasure he (f := fun p => ‖A (u p.1) p.2 • w p.1 p.2‖ₑ ^ 2)
      (hAu.continuous.enorm.measurable.pow_const 2)]
    have h0 : ∀ {v : ℝ → Y → W}, IsSmoothFunctionFamily v →
        ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ y, ‖v t y‖ₑ ^ 2 ∂frameVolume e =
          pathSize e (cylinderMeasure e) Finset.univ 0 v := fun hv =>
      (lintegral_cylinderMeasure he (hv.continuous.enorm.measurable.pow_const 2)).symm
    have key : ∀ (a b : ℝ≥0∞) (g : ℝ → ℝ≥0∞), (∀ t ∈ Icc (0 : ℝ) 1,
        ∫⁻ y, ‖A (u t) y • w t y‖ₑ ^ 2 ∂frameVolume e ≤ C * (4 * a * g t)) →
        ∫⁻ t in Icc (0 : ℝ) 1, g t ≤ b → a ≠ ⊤ →
        ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ y, ‖A (u t) y • w t y‖ₑ ^ 2 ∂frameVolume e ≤
          (4 * C : ℝ≥0) * (a * b) := fun a b g h hb ha => by
      refine (setLIntegral_mono' measurableSet_Icc h).trans ?_
      rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _
        (ENNReal.mul_ne_top (by simp) ha)]
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hb)).trans_eq ?_
      push_cast
      ring
    have hf : ∀ k {v : ℝ → Y → W}, IsSmoothFunctionFamily v →
        pathSize e (cylinderMeasure e) Finset.univ k v ≠ ⊤ := fun k _ hv =>
      pathSize_cylinderMeasure_ne_top he k hv
    have h1 := fun t => hC (u t) (w t) (hu.contMDiff t) (hw.contMDiff t)
    obtain hp | ⟨rfl, hq⟩ | ⟨rfl, hq⟩ : 2 ≤ p ∨ (p = 1 ∧ 1 ≤ q) ∨ (p = 0 ∧ 2 ≤ q) := by lia
    · refine (key _ _ (fun t => ∫⁻ y, ‖w t y‖ₑ ^ 2 ∂frameVolume e) (fun t ht => (h1 t).1.trans ?_)
        (h0 hw).le (hf 2 hu)).trans ?_
      · gcongr
        exact sobolevSq_slice_le he hu ht
      · gcongr <;> exact pathSize_mono (by lia) _
    · refine (key _ _ (fun t => sobolevSq e (w t)) (fun t ht => (h1 t).2.trans ?_)
        (lintegral_sobolevSq_le he hw) (hf 1 hu)).trans ?_
      · gcongr
        refine (lintegral_slice_le he hu ht).trans ?_
        gcongr
        norm_num
      · gcongr
        exact pathSize_mono hq _
    · rw [mul_comm (pathSize _ _ _ 0 u)]
      refine (key _ _ (fun t => ∫⁻ y, ‖u t y‖ₑ ^ 2 ∂frameVolume e) (fun t ht => (h1 t).2.trans ?_)
        (h0 hu).le (hf 2 hw)).trans ?_
      · rw [mul_comm (∫⁻ y, ‖u t y‖ₑ ^ 2 ∂frameVolume e)]
        gcongr
        exact sobolevSq_slice_le he hw ht
      · gcongr
        exact pathSize_mono hq _

end FurtherProofs.MonopoleKnot
