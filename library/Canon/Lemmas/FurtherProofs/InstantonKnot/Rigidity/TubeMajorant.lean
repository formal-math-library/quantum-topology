/-
Integrals over the circles of a flat tube as a bounded operator.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathMajorant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.LineAverage
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubePaths

/-!
# Integrals over the circles of a tube

The integrals of a function over the circles parallel to the axis of a flat tube are a bounded
operator on all Lebesgue spaces.  For the norm of a section they belong to `L⁶` if the first
covariant derivatives are square integrable.

## Main definition

* `FurtherProofs.InstantonKnot.FlatTube.majorant`: the operator.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.eLpNorm_shellAverage_le`: the bound.
* `FurtherProofs.InstantonKnot.FlatTube.exists_eLpNorm_six_shellAverage_le`: the gain of
  integrability.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A measurable function of a function which is continuous on a set. -/
theorem measurable_indicator_comp {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {s : Set X}
    (hs : MeasurableSet s) {θ : X → Y} (hθ : ContinuousOn θ s) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    Measurable (s.indicator fun x => g (θ x)) := by
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · rw [show s.domRestrict (s.indicator fun x => g (θ x)) = g ∘ s.domRestrict θ from
      funext fun x => indicator_of_mem x.2 _]
    exact hg.comp (continuousOn_iff_continuous_domRestrict.1 hθ).measurable
  · rw [show sᶜ.domRestrict (s.indicator fun x => g (θ x)) = fun _ => 0 from
      funext fun x => indicator_of_notMem x.2 _]
    exact measurable_const

namespace FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {ℓ c σ ρ R : ℝ} (U : FlatTube T ℓ c σ ρ)
  {f : M → ℝ≥0∞} [MeasurableSpace M] [BorelSpace M]

/-- The integrals of a function over the circles through the points of a shell. -/
def shellAverage (R : ℝ) (f : M → ℝ≥0∞) : M → ℝ≥0∞ :=
  (U.shell R).indicator fun x => U.average f (U.coord x).2

omit [MeasurableSpace M] [BorelSpace M] in
theorem shellAverage_map (hσ : σ < R / 2) (hR : R < ρ) {v : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hv : R / 2 ≤ ‖v.2‖) (hv' : ‖v.2‖ ≤ R) (f : M → ℝ≥0∞) :
    U.shellAverage R f (U.map v) = U.average f v.2 := by
  have h : v ∈ tubeDomain σ ρ := ⟨hσ.trans_le hv, hv'.trans_lt hR⟩
  exact (indicator_of_mem (mem_image_of_mem U.map (⟨hv, hv'⟩ : v ∈ {v | R / 2 ≤ ‖v.2‖ ∧ ‖v.2‖ ≤ R}))
    _).trans (by rw [U.coord_map_snd h])

/-- The integral of a measurable function over the circles is measurable. -/
theorem exists_measurable_eq_average (hf : Measurable f) :
    ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞, Measurable g ∧
      ∀ y, σ < ‖y‖ → ‖y‖ < ρ → U.average f y = g y := by
  refine ⟨_, (measurable_indicator_comp (isOpen_tubeDomain σ ρ).measurableSet
    U.contMDiffOn_map.continuousOn hf).lintegral_prod_left' (μ := volume.restrict (Ico 0 ℓ)),
      fun y hy hy' => lintegral_congr fun s => ?_⟩
  exact (indicator_of_mem (s := tubeDomain σ ρ) (a := (s, y)) ⟨hy, hy'⟩
    fun v => f (U.map v)).symm

variable [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  {S : Set (EuclideanSpace ℝ (Fin 3))}

omit [CompleteSpace E] in
/-- **The volume of a part of the tube** is the image of that of the coordinates. -/
theorem restrict_volume_slices (hℓ : 0 < ℓ) (hc : 0 < c) (hS : MeasurableSet S)
    (hSσ : ∀ y ∈ S, σ < ‖y‖ ∧ ‖y‖ < ρ) : T.volume.restrict (U.map '' {v | v.2 ∈ S}) =
      ENNReal.ofReal (c ^ 4) • (volume.restrict (Ico 0 ℓ ×ˢ S)).map U.map := by
  have h1 : AEMeasurable U.map (volume.restrict (Ico 0 ℓ ×ˢ S)) :=
    (U.contMDiffOn_map.continuousOn.mono fun v hv => hSσ _ hv.2).aemeasurable
      (measurableSet_Ico.prod hS)
  refine Measure.ext fun B hB => ?_
  have h2 := U.setLIntegral_slices hℓ hc hS hSσ (B.indicator 1)
  rw [lintegral_indicator_one hB] at h2
  rw [h2, Measure.smul_apply, smul_eq_mul, ← lintegral_indicator_one hB,
    lintegral_map' (measurable_one.indicator hB).aemeasurable h1]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem measurable_shellAverage (hℓ : 0 < ℓ) (hc : 0 < c) (hσ : σ < R / 2) (hR : R < ρ)
    (hf : Measurable f) : Measurable (U.shellAverage R f) := by
  obtain ⟨g, hg, h⟩ := U.exists_measurable_eq_average hf
  have h1 : U.shellAverage R f = (U.shell R).indicator fun x => g (U.coord x).2 := by
    refine indicator_congr fun x ⟨v, hv, hx⟩ => ?_
    subst hx
    rw [U.coord_map_snd ⟨hσ.trans_le hv.1, hv.2.trans_lt hR⟩]
    exact h _ (hσ.trans_le hv.1) (hv.2.trans_lt hR)
  rw [h1]
  refine measurable_indicator_comp (U.isCompact_shell hℓ hσ hR).measurableSet ?_ hg
  rintro _ ⟨v, hv, rfl⟩
  exact (U.continuousAt_coord_snd hc.ne' ⟨hσ.trans_le hv.1, hv.2.trans_lt hR⟩).continuousWithinAt

/-- The uniform distribution on one period. -/
private def periodMeasure (ℓ : ℝ) : Measure ℝ := (ENNReal.ofReal ℓ)⁻¹ • volume.restrict (Ico 0 ℓ)

private theorem isProbabilityMeasure_periodMeasure (hℓ : 0 < ℓ) :
    IsProbabilityMeasure (periodMeasure ℓ) :=
  ⟨by rw [periodMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
    smul_eq_mul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hℓ).ne' ENNReal.ofReal_ne_top]⟩

/-- The places of a shell in the slices. -/
private def places (R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {y | R / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R}

private theorem measurableSet_places (R : ℝ) : MeasurableSet (places R) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

private theorem prod_places (ℓ R : ℝ) : (periodMeasure ℓ).prod (volume.restrict (places R)) =
    (ENNReal.ofReal ℓ)⁻¹ • volume.restrict (Ico 0 ℓ ×ˢ places R) := by
  rw [periodMeasure, Measure.prod_smul_left, Measure.prod_restrict, Measure.volume_eq_prod]

private theorem ae_mem_places (ℓ R : ℝ) :
    ∀ᵐ v ∂(periodMeasure ℓ).prod (volume.restrict (places R)), v.2 ∈ places R := by
  rw [prod_places]
  exact (Measure.ae_smul_measure (ae_restrict_mem (measurableSet_Ico.prod
    (measurableSet_places R))) _).mono fun v hv => hv.2

omit [CompleteSpace E] in
/-- The norms over a shell in the coordinates. -/
private theorem eLpNorm_restrict_shell (hℓ : 0 < ℓ) (hc : 0 < c) (hσ : σ < R / 2) (hR : R < ρ)
    (hf : Measurable f) (p : ℝ≥0∞) : eLpNorm f p (T.volume.restrict (U.shell R)) =
      (ENNReal.ofReal (c ^ 4) * ENNReal.ofReal ℓ) ^ (1 / p).toReal •
        eLpNorm (f ∘ U.map) p ((periodMeasure ℓ).prod (volume.restrict (places R))) := by
  have hS (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ places R) : σ < ‖y‖ ∧ ‖y‖ < ρ :=
    ⟨hσ.trans_le hy.1, hy.2.trans_lt hR⟩
  have hℓ0 : ENNReal.ofReal ℓ ≠ 0 := (ENNReal.ofReal_pos.2 hℓ).ne'
  have h1 : AEMeasurable U.map ((periodMeasure ℓ).prod (volume.restrict (places R))) := by
    rw [prod_places]
    exact ((U.contMDiffOn_map.continuousOn.mono fun v hv => hS _ hv.2).aemeasurable
      (measurableSet_Ico.prod (measurableSet_places R))).smul_measure _
  have h2 : T.volume.restrict (U.shell R) = (ENNReal.ofReal (c ^ 4) * ENNReal.ofReal ℓ) •
      ((periodMeasure ℓ).prod (volume.restrict (places R))).map U.map := by
    rw [prod_places, Measure.map_smul, smul_smul, mul_assoc, ENNReal.mul_inv_cancel hℓ0
      ENNReal.ofReal_ne_top, mul_one]
    exact U.restrict_volume_slices hℓ hc (measurableSet_places R) hS
  rw [h2, eLpNorm_smul_measure_of_ne_zero
    (mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hℓ0),
    eLpNorm_map_measure hf.aestronglyMeasurable h1]

/-- The norms of the integrals over the circles. -/
private theorem eLpNorm_shellAverage (hℓ : 0 < ℓ) (hc : 0 < c) (hσ : σ < R / 2) (hR : R < ρ)
    (hf : Measurable f) (p : ℝ≥0∞) : eLpNorm (U.shellAverage R f) p T.volume =
      (ENNReal.ofReal (c ^ 4) * ENNReal.ofReal ℓ) ^ (1 / p).toReal •
        eLpNorm (U.average f) p (volume.restrict (places R)) := by
  have := isProbabilityMeasure_periodMeasure hℓ
  obtain ⟨g, hg, h⟩ := U.exists_measurable_eq_average hf
  have h1 : eLpNorm (U.shellAverage R f) p T.volume =
      eLpNorm (U.shellAverage R f) p (T.volume.restrict (U.shell R)) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict (U.isCompact_shell hℓ hσ hR).measurableSet,
      shellAverage, indicator_indicator, inter_self]
  have h2 {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ places R) : U.average f y = g y :=
    h y (hσ.trans_le hy.1) (hy.2.trans_lt hR)
  have h3 : U.shellAverage R f ∘ U.map =ᵐ[(periodMeasure ℓ).prod (volume.restrict (places R))]
      g ∘ Prod.snd :=
    (ae_mem_places ℓ R).mono fun v hv => (U.shellAverage_map hσ hR hv.1 hv.2 f).trans (h2 hv)
  rw [h1, U.eLpNorm_restrict_shell hℓ hc hσ hR (U.measurable_shellAverage hℓ hc hσ hR hf),
    eLpNorm_congr_ae h3, eLpNorm_congr_ae ((ae_restrict_mem (measurableSet_places R)).mono
      fun y hy => h2 hy), eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
        measurePreserving_snd]

/-- **The integrals over the circles** are bounded in every Lebesgue space. -/
theorem eLpNorm_shellAverage_le (hℓ : 0 < ℓ) (hc : 0 < c) (hσ : σ < R / 2) (hR : R < ρ)
    (hf : Measurable f) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (U.shellAverage R f) p T.volume ≤ ℓ.toNNReal * eLpNorm f p T.volume := by
  have := isProbabilityMeasure_periodMeasure hℓ
  refine le_trans ?_ (mul_le_mul' le_rfl (eLpNorm_mono_measure f
    (Measure.restrict_le_self (s := U.shell R))))
  rw [U.eLpNorm_shellAverage hℓ hc hσ hR hf, U.eLpNorm_restrict_shell hℓ hc hσ hR hf, mul_smul_comm]
  refine smul_le_smul_of_nonneg_left ?_ zero_le
  set φ := (tubeDomain σ ρ).indicator fun v => f (U.map v)
  have hφ : Measurable φ := measurable_indicator_comp (isOpen_tubeDomain σ ρ).measurableSet
    U.contMDiffOn_map.continuousOn hf
  have hφ1 {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : v.2 ∈ places R) : φ v = f (U.map v) :=
    indicator_of_mem (s := tubeDomain σ ρ) ⟨hσ.trans_le hv.1, hv.2.trans_lt hR⟩ _
  calc eLpNorm (U.average f) p (volume.restrict (places R))
      ≤ ℓ.toNNReal • eLpNorm (fun y => ∫⁻ s, φ (s, y) ∂periodMeasure ℓ) p
          (volume.restrict (places R)) := by
        refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' ((ae_restrict_mem
          (measurableSet_places R)).mono fun y hy => le_of_eq ?_) p
        rw [enorm_eq_self, enorm_eq_self, periodMeasure, lintegral_smul_measure, smul_eq_mul,
          ← mul_assoc, show (ℓ.toNNReal : ℝ≥0∞) = ENNReal.ofReal ℓ from rfl,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hℓ).ne' ENNReal.ofReal_ne_top, one_mul]
        exact lintegral_congr fun s => (hφ1 (v := (s, y)) hy).symm
    _ ≤ ℓ.toNNReal • eLpNorm φ p ((periodMeasure ℓ).prod (volume.restrict (places R))) :=
        smul_le_smul_of_nonneg_left (PropertyP.eLpNorm_lintegral_le hφ hp) zero_le
    _ = _ := by
        rw [ENNReal.smul_def, smul_eq_mul]
        exact congrArg _ (eLpNorm_congr_ae ((ae_mem_places ℓ R).mono fun v hv => hφ1 hv))

omit [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] in
/-- A measurable function along the circles through a shell. -/
private theorem measurable_circle (hσ : σ < R / 2) (hR : R < ρ) (hf : Measurable f) {x : M}
    (hx : x ∈ U.shell R) : Measurable fun s => f (U.map (s, (U.coord x).2)) := by
  obtain ⟨v, hv, rfl⟩ := hx
  have h : v ∈ tubeDomain σ ρ := ⟨hσ.trans_le hv.1, hv.2.trans_lt hR⟩
  rw [U.coord_map_snd h]
  exact hf.comp (continuous_iff_continuousAt.2 fun s => (U.contMDiffAt_map (v := (s, v.2))
    h).continuousAt.comp (f := fun s => (s, v.2))
      (Continuous.prodMk_left v.2).continuousAt).measurable

/-- **The integrals over the circles** as a majorant. -/
def majorant (hℓ : 0 < ℓ) (hc : 0 < c) (hσ : σ < R / 2) (hR : R < ρ) :
    PropertyP.Majorant T.volume where
  toFun := U.shellAverage R
  bound := ℓ.toNNReal
  mono h _ := indicator_le_indicator (lintegral_mono fun _ => h _)
  add_le {f h} hf _ := by
    rw [shellAverage, shellAverage, shellAverage, ← indicator_add']
    exact fun x => indicator_le_indicator' fun hx =>
      (lintegral_add_left (U.measurable_circle hσ hR hf hx) _).le
  smul a f hf := funext fun x => by
    by_cases hx : x ∈ U.shell R
    · rw [shellAverage, shellAverage, indicator_of_mem hx, indicator_of_mem hx]
      exact lintegral_const_mul _ (U.measurable_circle hσ hR hf hx)
    · rw [shellAverage, shellAverage, indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  measurable hf := U.measurable_shellAverage hℓ hc hσ hR hf
  eLpNorm_le hf hp := U.eLpNorm_shellAverage_le hℓ hc hσ hR hf hp

/-- **The integrals over the circles gain integrability.** -/
theorem exists_eLpNorm_six_shellAverage_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (G : MetricBundle T V) (hℓ : 0 < ℓ) (hc : 0 < c)
    (hσ : σ < R / 2) (hR : R < ρ) : ∃ C : ℝ≥0, ∀ a, G.IsSmooth a →
      eLpNorm (U.shellAverage R fun x => ‖a x‖ₑ) 6 T.volume ≤
        C * eLpNorm (G.orderSize 1 a) 2 T.volume := by
  obtain ⟨χ, hχ⟩ := exists_isShellWeight hσ hR
  obtain ⟨L, hL, hLσ, h0⟩ := hχ.exists_isCompact
  obtain ⟨K, hK⟩ := exists_eLpNorm_six_segment_le (W := V) ℓ hL
  have hLd : Icc 0 ℓ ×ˢ L ⊆ tubeDomain σ ρ := fun v hv => hLσ _ hv.2
  obtain ⟨B, hB⟩ := G.exists_enorm_iteratedFDeriv_read_le_of_isOpen (k := U.gauge)
    (isOpen_tubeDomain σ ρ) U.contMDiffOn_map (fun v hv => U.map_mem hv)
    ((isCompact_Icc (a := 0) (b := ℓ)).prod hL) hLd 1
  obtain ⟨D, hD⟩ := exists_enorm_iteratedFDeriv_clm_apply_le (isOpen_tubeDomain σ ρ)
    (Φ := fun v => χ v.2 • ContinuousLinearMap.id ℝ V)
    ((hχ.contDiff.comp contDiff_snd).smul contDiff_const).contDiffOn
    ((isCompact_Icc (a := 0) (b := ℓ)).prod hL) hLd 1
  have hc0 : ENNReal.ofReal (c ^ 4) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  set b : ℝ≥0∞ := (ENNReal.ofReal (c ^ 4) * ENNReal.ofReal ℓ) ^ (1 / (6 : ℝ≥0∞)).toReal
  have hb : b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (by finiteness)
  set k : ℝ≥0∞ := (ENNReal.ofReal (c ^ 4))⁻¹ ^ (1 / 2 : ℝ)
  have hk : k ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.inv_ne_top.2 hc0)
  refine ⟨(b * (K * ((D * B : ℝ≥0) * k))).toNNReal, fun a ha => ?_⟩
  rw [ENNReal.coe_toNNReal (by finiteness)]
  set h := U.pull χ (G.read U.gauge a)
  have hh : ContDiff ℝ ∞ h := U.contDiff_pull hχ (ha U.gauge)
  have h1 (v : ℝ × EuclideanSpace ℝ (Fin 3)) (hv : v ∈ Ico 0 ℓ ×ˢ L) :
      ‖fderiv ℝ h v‖ₑ ≤ (D * B : ℝ≥0) * G.orderSize 1 a (U.map v) := by
    have hv' : v ∈ Icc 0 ℓ ×ˢ L := ⟨Ico_subset_Icc_self hv.1, hv.2⟩
    have h2 := hD (fun v => G.read U.gauge a (U.map v)) (fun v hv => ((ha.contMDiffAt
      (U.map_mem hv)).comp v (U.contMDiffAt_map hv)).contDiffAt.contDiffWithinAt) v hv' _
        (hB a ha v hv') 1 le_rfl
    rw [← ofReal_norm, norm_iteratedFDeriv_one, ofReal_norm, ← mul_assoc, ← ENNReal.coe_mul] at h2
    exact h2
  have h2 : eLpNorm (G.orderSize 1 a) 2 T.volume =
      (∫⁻ x, G.orderSize 1 a x ^ (2 : ℝ) ∂T.volume) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp
  have h3 : (∫⁻ v in Ico 0 ℓ ×ˢ L, ‖fderiv ℝ h v‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      (D * B : ℝ≥0) * (k * eLpNorm (G.orderSize 1 a) 2 T.volume) := by
    have h4 := U.setLIntegral_slices hℓ hc hL.measurableSet hLσ
      fun x => G.orderSize 1 a x ^ (2 : ℝ)
    have h5 : ∫⁻ v in Ico 0 ℓ ×ˢ L, G.orderSize 1 a (U.map v) ^ (2 : ℝ) ≤
        (ENNReal.ofReal (c ^ 4))⁻¹ * ∫⁻ x, G.orderSize 1 a x ^ (2 : ℝ) ∂T.volume := by
      rw [← ENNReal.mul_le_iff_le_inv hc0 ENNReal.ofReal_ne_top, ← h4]
      exact setLIntegral_le_lintegral _ _
    rw [h2, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    refine (ENNReal.rpow_le_rpow (setLIntegral_mono' (measurableSet_Ico.prod hL.measurableSet)
      fun v hv => ENNReal.rpow_le_rpow (h1 v hv) zero_le_two) (by norm_num)).trans ?_
    simp only [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
    rw [lintegral_const_mul' _ _ (by finiteness), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
    exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h5 (by norm_num))
  have hm : Measurable fun x => ‖a x‖ₑ := by
    simpa only [ofReal_norm] using ha.continuous_norm.measurable.ennreal_ofReal
  have h4 : U.average (fun x => ‖a x‖ₑ) =ᵐ[volume.restrict (places R)]
      fun y => ∫⁻ s in Ico 0 ℓ, ‖h (s, y)‖ₑ := by
    filter_upwards [ae_restrict_mem (measurableSet_places R)] with y hy
    refine lintegral_congr fun s => ?_
    rw [show h (s, y) = χ y • G.read U.gauge a (U.map (s, y)) from rfl, hχ.eq_one hy.1 hy.2,
      one_smul]
    exact ((G.turn U.gauge _).enorm_map _).symm
  rw [U.eLpNorm_shellAverage hℓ hc hσ hR hm, eLpNorm_congr_ae h4, smul_eq_mul, mul_assoc, mul_assoc,
    mul_assoc]
  refine mul_le_mul' le_rfl ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    ((hK h (hh.of_le (mod_cast le_top)) fun v hv => ?_).trans (mul_le_mul' le_rfl h3)))
  rw [show h v = χ v.2 • G.read U.gauge a (U.map v) from rfl, h0 _ hv, zero_smul]

end FlatTube

end FurtherProofs.InstantonKnot
