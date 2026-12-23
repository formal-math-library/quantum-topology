/-
The averages over the loops of a layer as a bounded operator on all Lebesgue spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathMajorant
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Layer

/-!
# Averages over loops

The motion along the loops of a layer preserves the volume, so the averages of a function to
`[0, ∞]` over the loops are a bounded operator on all Lebesgue spaces.

## Main definitions

* `FurtherProofs.PropertyP.LoopLayer.majorant`: the operator.

## Main results

* `FurtherProofs.PropertyP.LoopLayer.enorm_holonomyDeriv_le` and the like: estimates of the
  holonomy by averages.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {e : Fin 3 → (x : N) → TangentSpace I x} {G : Type*} [Group G] [MulAction G N]
  {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]}

namespace LoopLayer

variable (L : LoopLayer he q)

open scoped Classical in
/-- The motion along the loops, continued by the identity. -/
def continuedFlow : ℝ × N → N :=
  (univ ×ˢ L.region).piecewise (fun z : ℝ × N => L.flow z.1 z.2) Prod.snd

theorem continuedFlow_of_mem {x : N} (hx : x ∈ L.region) (s : ℝ) :
    L.continuedFlow (s, x) = L.flow s x := by
  classical exact piecewise_eq_of_mem _ _ _ ⟨mem_univ _, hx⟩

/-- The average of a function over the loop through a point. -/
def sweep (u : N → ℝ≥0∞) : N → ℝ≥0∞ :=
  L.region.indicator fun x => ∫⁻ s in Ioc (0 : ℝ) 1, u (L.continuedFlow (s, x))

theorem sweep_of_mem (u : N → ℝ≥0∞) {x : N} (hx : x ∈ L.region) :
    L.sweep u x = ∫⁻ s in Ioc (0 : ℝ) 1, u (L.flow s x) := by
  simp only [sweep, indicator_of_mem hx, L.continuedFlow_of_mem hx]

variable [MeasurableSpace N] [BorelSpace N]

theorem measurable_continuedFlow : Measurable L.continuedFlow := by
  classical
  exact L.contMDiffOn_flow.continuousOn.measurable_piecewise continuous_snd.continuousOn
    (MeasurableSet.univ.prod L.isOpen_region.measurableSet)

theorem measurable_sweep {u : N → ℝ≥0∞} (hu : Measurable u) : Measurable (L.sweep u) :=
  (hu.comp L.measurable_continuedFlow).lintegral_prod_left'.indicator L.isOpen_region.measurableSet

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompactSpace N]
  [BoundarylessManifold I N]

/-- The motion along the loops preserves the volume. -/
theorem map_continuedFlow :
    ((volume.restrict (Ioc (0 : ℝ) 1)).prod ((frameVolume e).restrict L.region)).map
      L.continuedFlow = (frameVolume e).restrict L.region := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hm := L.measurable_continuedFlow
  ext t ht
  rw [Measure.map_apply hm ht, Measure.prod_apply (hm ht)]
  have h1 : ∀ s : ℝ, (frameVolume e).restrict L.region
      (Prod.mk s ⁻¹' (L.continuedFlow ⁻¹' t)) = (frameVolume e).restrict L.region t := fun s => by
    have h2 := congrArg (fun μ : Measure N => μ t) (L.map_flow s)
    have h3 : L.flow s =ᵐ[(frameVolume e).restrict L.region] fun x => L.continuedFlow (s, x) :=
      (ae_restrict_mem L.isOpen_region.measurableSet).mono fun x hx =>
        (L.continuedFlow_of_mem hx s).symm
    have hm' : Measurable fun x => L.continuedFlow (s, x) := hm.comp measurable_prodMk_left
    rw [Measure.map_congr h3, Measure.map_apply hm' ht] at h2
    exact h2
  simp only [h1]
  simp

theorem eLpNorm_sweep_le {u : N → ℝ≥0∞} (hu : Measurable u) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (L.sweep u) p (frameVolume e) ≤ eLpNorm u p (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hm := hu.comp L.measurable_continuedFlow
  rw [sweep, eLpNorm_indicator_eq_eLpNorm_restrict L.isOpen_region.measurableSet]
  refine (eLpNorm_lintegral_le hm hp).trans ?_
  rw [← eLpNorm_map_measure hu.aestronglyMeasurable L.measurable_continuedFlow.aemeasurable,
    L.map_continuedFlow]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- The integral of a function which vanishes off the layer and has mean zero on all loops. -/
theorem integral_eq_zero {f : N → ℝ} (hf : Integrable f (frameVolume e))
    (h0 : ∀ x ∉ L.region, f x = 0)
    (h : ∀ x ∈ L.region, ∫ s in (0 : ℝ)..1, f (L.flow s x) = 0) :
    ∫ x, f x ∂frameVolume e = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hm := L.measurable_continuedFlow
  have h1 : ∫ x, f x ∂frameVolume e = ∫ x in L.region, f x ∂frameVolume e :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm
  have h2 : Integrable f (((volume.restrict (Ioc (0 : ℝ) 1)).prod
      ((frameVolume e).restrict L.region)).map L.continuedFlow) := by
    rw [L.map_continuedFlow]
    exact hf.restrict
  have h3 : Integrable (fun z => f (L.continuedFlow z)) _ :=
    (integrable_map_measure h2.1 hm.aemeasurable).1 h2
  rw [h1, ← L.map_continuedFlow, integral_map hm.aemeasurable h2.1, integral_prod_symm _ h3]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem L.isOpen_region.measurableSet] with x hx
  simp only [L.continuedFlow_of_mem hx]
  rw [← intervalIntegral.integral_of_le zero_le_one]
  exact h x hx

/-- **The averages over the loops.** -/
def majorant : Majorant (frameVolume e) where
  toFun := L.sweep
  bound := 1
  mono {f h} hfh x := by
    by_cases hx : x ∈ L.region
    · rw [L.sweep_of_mem f hx, L.sweep_of_mem h hx]
      exact lintegral_mono fun s => hfh _
    · rw [sweep, sweep, indicator_of_notMem hx, indicator_of_notMem hx]
  add_le {f h} hf hh x := by
    by_cases hx : x ∈ L.region
    · have hc := (L.continuous_flow hx).measurable
      rw [Pi.add_apply, L.sweep_of_mem f hx, L.sweep_of_mem h hx, L.sweep_of_mem _ hx]
      exact (lintegral_add_left (f := fun s => f (L.flow s x)) (hf.comp hc)
        fun s => h (L.flow s x)).le
    · rw [sweep, indicator_of_notMem hx]
      exact zero_le
  smul c f hf := funext fun x => by
    by_cases hx : x ∈ L.region
    · rw [L.sweep_of_mem f hx, L.sweep_of_mem _ hx]
      exact lintegral_const_mul (f := fun s => f (L.flow s x)) _
        (hf.comp (L.continuous_flow hx).measurable)
    · rw [sweep, sweep, indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  measurable := L.measurable_sweep
  eLpNorm_le hf hp := by simpa using L.eLpNorm_sweep_le hf hp

/-! ### Estimates -/

omit [CompactSpace N] [BoundarylessManifold I N] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

theorem ofReal_pathSize {a : ℝ → ℍ[ℝ]} (ha : Continuous a) :
    ENNReal.ofReal (pathSize a) = ∫⁻ s in Ioc (0 : ℝ) 1, ‖a s‖ₑ := by
  rw [pathSize, intervalIntegral.integral_of_le zero_le_one]
  exact ofReal_integral_norm_eq_lintegral_enorm
    ((ha.integrableOn_Icc (μ := volume) (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self)

variable {L} {A B a b : Fin 3 → N → ℍ[ℝ]} {x : N}

theorem ofReal_pathSize_along_le (ha : Continuous (a L.direction)) (hx : x ∈ L.region) :
    ENNReal.ofReal (pathSize (L.along a x)) ≤ ‖L.speed‖ₑ * L.sweep (formSize a) x := by
  have hc : Continuous (L.along a x) := (ha.comp (L.continuous_flow hx)).const_smul L.speed
  rw [ofReal_pathSize hc, L.sweep_of_mem _ hx, ← lintegral_const_mul' _ _ enorm_ne_top]
  refine lintegral_mono fun s => ?_
  rw [along, enorm_smul]
  exact mul_le_mul_right (Finset.single_le_sum (f := fun i => ‖a i (L.flow s x)‖ₑ)
    (fun _ _ => zero_le) (Finset.mem_univ _)) _

/-- The first variation of the holonomy is bounded by an average. -/
theorem enorm_holonomyDeriv_le (hA : IsConnection I q A) (ha : IsConnection I q a)
    (hx : x ∈ L.region) :
    ‖L.holonomyDeriv A a x‖ₑ ≤ ‖L.speed‖ₑ * L.sweep (formSize a) x := by
  refine le_trans ?_ (ofReal_pathSize_along_le (ha _).1.continuous hx)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal
    ((isImaginaryPath_along hA hx).norm_transportDeriv_le (isImaginaryPath_along ha hx))

/-- The second variation of the holonomy is bounded by averages. -/
theorem enorm_holonomyDeriv_add_sub_le (hA : IsConnection I q A) (ha : IsConnection I q a)
    (hb : IsConnection I q b) (hx : x ∈ L.region) :
    ‖L.holonomyDeriv (A + b) a x - L.holonomyDeriv A a x‖ₑ ≤
      3 * (‖L.speed‖ₑ * L.sweep (formSize b) x) * (‖L.speed‖ₑ * L.sweep (formSize a) x) := by
  have h := (isImaginaryPath_along hA hx).norm_transportDeriv_add_sub_le
    (isImaginaryPath_along hb hx) (isImaginaryPath_along ha hx)
  rw [← along_add] at h
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg zero_le_three (pathSize_nonneg _)),
    ENNReal.ofReal_mul zero_le_three, ENNReal.ofReal_ofNat]
  exact mul_le_mul' (mul_le_mul_right (ofReal_pathSize_along_le (hb _).1.continuous hx) _)
    (ofReal_pathSize_along_le (ha _).1.continuous hx)

/-- A function which intertwines two connections up to an error intertwines the holonomies up to an
average of the error. -/
theorem enorm_mul_holonomy_sub_le {f : N → ℍ[ℝ]} (hq : ∀ g, q g ≠ 0) (hA : IsConnection I q A)
    (hB : IsConnection I q B) (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hft : IsTwisted q f)
    (hx : x ∈ L.region) : ‖f x * L.holonomy B x - L.holonomy A x * f x‖ₑ ≤ ‖L.speed‖ₑ *
      L.sweep (formSize fun i y => frameDeriv e i f y + A i y * f y - f y * B i y) x := by
  set r : Fin 3 → N → ℍ[ℝ] := fun i y => frameDeriv e i f y + A i y * f y - f y * B i y
  have hd : Continuous (frameDeriv e L.direction f) :=
    (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn L.direction)) hf).continuous
  have hc := L.continuous_flow hx
  have hd' : Continuous fun s => L.speed • frameDeriv e L.direction f (L.flow s x) :=
    (hd.comp hc).const_smul L.speed
  have h := (isImaginaryPath_along hA hx).norm_mul_transport_sub_le (isImaginaryPath_along hB hx)
    (f := fun s => f (L.flow s x)) (fun s _ => L.hasDerivAt_comp_flow hx s
      (hf.mdifferentiable (by simp) _)) hd'.continuousOn
  have h1 : f (L.flow 1 x) = f x := by
    obtain ⟨g, hg, hg'⟩ := L.exists_flow_one hx
    rw [hg, hft g x, (hg' _).eq, mul_assoc, mul_inv_cancel₀ (hq g), mul_one]
  have h2 : (fun s => L.speed • frameDeriv e L.direction f (L.flow s x) +
      L.along A x s * f (L.flow s x) - f (L.flow s x) * L.along B x s) = L.along r x :=
    funext fun s => by
      simp only [along, r, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc]
  rw [h1, L.flow_zero hx, h2] at h
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal h).trans (ofReal_pathSize_along_le
    ((hd.add ((hA _).1.continuous.mul hf.continuous)).sub
      (hf.continuous.mul (hB _).1.continuous)) hx)

end LoopLayer

end FurtherProofs.PropertyP
