/-
The averages over the paths of a family as a bounded operator on all Lebesgue spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Spaces
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Perturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathBox
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedReducing

/-!
# Averages over the paths

The averages of a function to `[0, ∞]` over the paths of a family, summed over the group, are a
bounded operator on all Lebesgue spaces.

## Main definitions

* `FurtherProofs.PropertyP.PathFamily.majorant`: the operator.

## Main results

* `FurtherProofs.PropertyP.PathFamily.exists_eLpNorm_sweep_le`: its norms.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The average over a probability space of a family of functions is bounded in every Lebesgue
space. -/
theorem eLpNorm_lintegral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} [IsProbabilityMeasure ν] {μ : Measure β} [SFinite μ] {U : α × β → ℝ≥0∞}
    (hU : Measurable U) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (fun y => ∫⁻ s, U (s, y) ∂ν) r μ ≤ eLpNorm U r (ν.prod μ) := by
  have hs : ∀ y, ∫⁻ s, U (s, y) ∂ν ≤ eLpNorm (fun s => U (s, y)) r ν := fun y => by
    have h := eLpNorm_le_eLpNorm_of_exponent_le hr (μ := ν) (f := fun s => U (s, y))
      (hU.comp measurable_prodMk_right).aestronglyMeasurable
    simpa [eLpNorm_one_eq_lintegral_enorm] using h
  rcases eq_or_ne r ∞ with rfl | hr'
  · simp only [eLpNorm_exponent_top, eLpNormEssSup, enorm_eq_self]
    refine essSup_le_of_ae_le _ ?_
    have h1 : ∀ᵐ z ∂ν.prod μ, U z ≤ essSup U (ν.prod μ) := ae_le_essSup
    have h2 : ∀ᵐ z ∂μ.prod ν, U z.swap ≤ essSup U (ν.prod μ) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
    filter_upwards [Measure.ae_ae_of_ae_prod h2] with y hy
    calc ∫⁻ s, U (s, y) ∂ν ≤ ∫⁻ _, essSup U (ν.prod μ) ∂ν := lintegral_mono_ae hy
      _ = _ := by simp
  · have h0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
    have hr0 : 0 < r.toReal := ENNReal.toReal_pos h0 hr'
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 hr',
      eLpNorm_eq_lintegral_rpow_enorm_toReal h0 hr']
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    simp only [enorm_eq_self]
    rw [lintegral_prod_symm _ (hU.pow_const _).aemeasurable]
    refine lintegral_mono fun y => ?_
    have h := ENNReal.rpow_le_rpow (hs y) hr0.le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 hr', ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one] at h
    simpa using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]

namespace PathFamily

variable {γ : PathFamily e G}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [IsManifold I ∞ M] in
theorem measurable_point : Measurable γ.point :=
  γ.contMDiff_point.continuous.measurable

omit [T2Space M] in
/-- The volume on the image of the box and of its translates along the path. -/
theorem frameVolume_image_point (he : IsLocalFrameOn I E ∞ e univ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {S : Set (Fin 4 → ℝ)} (hS : MeasurableSet S) (hSb : S ⊆ γ.box) :
    frameVolume e ((fun p => γ.point (s, p)) '' S) =
      ∫⁻ p in S, ENNReal.ofReal |(γ.matrix (p + γ.path s)).det| := by
  refine frameVolume_image_eq_lintegral_det he (γ.contMDiff_point.comp
    (contDiff_const.prodMk contDiff_id).contMDiff) γ.isOpen_box (γ.injOn_coord hs)
    (fun _ _ => γ.det_matrix_ne_zero _) (fun y hy i => ?_) hS hSb
  have h2 : HasMFDerivAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (fun p => p + γ.path s) y
      (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).add_const (γ.path s)).hasMFDerivAt
  have h3 := (((γ.contMDiff_coord (y + γ.path s)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
    h2).mfderiv
  exact (congrArg (fun L => L (Pi.single i 1)) h3).trans
    (γ.mfderiv_coord (γ.add_path_mem (subset_closure hy) hs) i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
variable (γ) in
/-- The determinants of the coordinate fields along the paths are bounded from both sides. -/
theorem exists_det_le : ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ γ.box,
    ENNReal.ofReal |(γ.matrix (p + γ.path s)).det| ≤ C ∧
      1 ≤ C * ENNReal.ofReal |(γ.matrix (p + γ.path s)).det| := by
  have hd : Continuous fun z : ℝ × (Fin 4 → ℝ) => (γ.matrix (z.2 + γ.path z.1)).det :=
    Continuous.matrix_det (continuous_matrix fun i j => (γ.contDiff_matrix i j).continuous.comp
      (continuous_snd.add (γ.contDiff_path.continuous.comp continuous_fst)))
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ closure γ.box) :=
    isCompact_Icc.prod γ.isBounded_box.isCompact_closure
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨B', hB'⟩ := hK.exists_bound_of_continuousOn
    (hd.inv₀ fun _ => γ.det_matrix_ne_zero _).continuousOn
  refine ⟨max 1 (max B B').toNNReal, le_max_left _ _, fun s hs p hp => ?_⟩
  have h1 := hB (s, p) ⟨hs, subset_closure hp⟩
  have h2 := hB' (s, p) ⟨hs, subset_closure hp⟩
  have h0 : 0 < |(γ.matrix (p + γ.path s)).det| := abs_pos.2 (γ.det_matrix_ne_zero _)
  rw [Real.norm_eq_abs] at h1 h2
  have hC : ENNReal.ofReal (max B B') ≤ (max 1 (max B B').toNNReal : ℝ≥0) :=
    ENNReal.coe_le_coe.2 (le_max_right _ _)
  refine ⟨(ENNReal.ofReal_le_ofReal (h1.trans (le_max_left _ _))).trans hC, ?_⟩
  refine le_trans ?_ (mul_le_mul_left hC _)
  rw [← ENNReal.ofReal_mul' h0.le, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Pi.inv_apply, abs_inv] at h2
  rw [← inv_mul_cancel₀ h0.ne']
  exact mul_le_mul_of_nonneg_right (h2.trans (le_max_right _ _)) h0.le

omit [T2Space M] in
variable (γ) in
/-- The images of the box sweep out at most a multiple of the volume of the manifold, and the
volume of the image of the box is at most a multiple of Lebesgue measure. -/
theorem exists_map_point_le (he : IsLocalFrameOn I E ∞ e univ) : ∃ C : ℝ≥0, 1 ≤ C ∧
    ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict γ.box)).map γ.point ≤
      (C : ℝ≥0∞) • frameVolume e ∧
    (frameVolume e).restrict (γ.coord '' γ.box) ≤
      (C : ℝ≥0∞) • (volume.restrict γ.box).map γ.coord := by
  obtain ⟨C, hC1, hC⟩ := γ.exists_det_le
  have hm := γ.measurable_point
  refine ⟨C, hC1, Measure.le_iff.2 fun t ht => ?_, Measure.le_iff.2 fun t ht => ?_⟩
  · rw [Measure.map_apply hm ht, Measure.prod_apply (hm ht), Measure.smul_apply, smul_eq_mul]
    calc ∫⁻ s in Icc (0 : ℝ) 1, volume.restrict γ.box (Prod.mk s ⁻¹' (γ.point ⁻¹' t))
        ≤ ∫⁻ _ in Icc (0 : ℝ) 1, C * frameVolume e t := by
          refine setLIntegral_mono measurable_const fun s hs => ?_
          have hS : MeasurableSet (Prod.mk s ⁻¹' (γ.point ⁻¹' t)) :=
            (hm.comp measurable_prodMk_left) ht
          have hS' := hS.inter γ.isOpen_box.measurableSet
          rw [Measure.restrict_apply hS, ← setLIntegral_one]
          refine (setLIntegral_mono' hS' fun p hp => (hC s hs p hp.2).2).trans ?_
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
            ← frameVolume_image_point he hs hS' inter_subset_right]
          refine mul_le_mul_right (measure_mono ?_) _
          rintro _ ⟨p, hp, rfl⟩
          exact hp.1
      _ = C * frameVolume e t := by simp
  · have hc : Measurable γ.coord := γ.contMDiff_coord.continuous.measurable
    have hS := (hc ht).inter γ.isOpen_box.measurableSet
    have h0 : (fun p => γ.point (0, p)) = γ.coord := funext fun p => by simp [point, γ.path_zero]
    have h1 := frameVolume_image_point he (γ := γ) (s := 0) ⟨le_rfl, zero_le_one⟩ hS
      inter_subset_right
    rw [h0, inter_comm, image_inter_preimage, inter_comm] at h1
    rw [Measure.restrict_apply ht, h1, Measure.smul_apply, Measure.map_apply hc ht,
      Measure.restrict_apply (hc ht), smul_eq_mul, inter_comm, ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun p hp => by
      simpa [γ.path_zero] using (hC 0 ⟨le_rfl, zero_le_one⟩ p hp.2).1

variable (γ) in
/-- The average of a function over the path that begins at a point of the box. -/
def sweep (u : M → ℝ≥0∞) : M → ℝ≥0∞ :=
  γ.push fun p => ∫⁻ s in Icc (0 : ℝ) 1, u (γ.point (s, p))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
variable (γ) in
/-- The averages depend only on the values of the function on a compact set. -/
theorem exists_sweep_congr : ∃ L : Set M, IsCompact L ∧ ∀ f h : M → ℝ≥0∞, EqOn f h L →
    γ.sweep f = γ.sweep h := by
  refine ⟨γ.point '' (Icc 0 1 ×ˢ closure γ.box), (isCompact_Icc.prod
    γ.isBounded_box.isCompact_closure).image γ.contMDiff_point.continuous, fun f h hfh => ?_⟩
  have h1 : ∀ p ∈ γ.box, ∫⁻ s in Icc (0 : ℝ) 1, f (γ.point (s, p)) =
      ∫⁻ s in Icc (0 : ℝ) 1, h (γ.point (s, p)) := fun p hp =>
    setLIntegral_congr_fun measurableSet_Icc fun s hs =>
      hfh ⟨(s, p), ⟨hs, subset_closure hp⟩, rfl⟩
  funext x
  by_cases hx : x ∈ γ.coord '' γ.box
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [sweep, sweep, γ.push_coord _ hp, γ.push_coord _ hp, h1 p hp]
  · rw [sweep, sweep, γ.push_eq_zero _ hx, γ.push_eq_zero _ hx]

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] in
theorem measurableEmbedding_coord (he : IsLocalFrameOn I E ∞ e univ) :
    MeasurableEmbedding (γ.box.domRestrict γ.coord) := by
  obtain ⟨Φ, hs, -, hΦ⟩ := γ.exists_partialDiffeomorph he
  have h : MeasurableEmbedding (Φ.source.domRestrict Φ) :=
    Φ.toOpenPartialHomeomorph.isOpenEmbedding_restrict.measurableEmbedding
  rwa [hs, hΦ] at h

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] in
theorem measurable_sweep (he : IsLocalFrameOn I E ∞ e univ) {u : M → ℝ≥0∞} (hu : Measurable u) :
    Measurable (γ.sweep u) :=
  (measurableEmbedding_coord he).measurable_extend
    ((hu.comp γ.measurable_point).lintegral_prod_left'.comp measurable_subtype_coe) measurable_const

omit [T2Space M] in
variable (γ) in
/-- The norms of the averages are bounded by their norms in the box. -/
theorem exists_eLpNorm_sweep_le_box (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ C : ℝ≥0, ∀ (u : M → ℝ≥0∞) (r : ℝ≥0∞), Measurable u → 1 ≤ r →
      eLpNorm (γ.sweep u) r (frameVolume e) ≤
        C * eLpNorm (fun p => ∫⁻ s in Icc (0 : ℝ) 1, u (γ.point (s, p))) r
          (volume.restrict γ.box) := by
  obtain ⟨C, hC, -, hle⟩ := γ.exists_map_point_le he
  refine ⟨C, fun u r hu hr => ?_⟩
  have hS : MeasurableSet (γ.coord '' γ.box) := by
    have h := (measurableEmbedding_coord (γ := γ) he).measurableSet_range
    rwa [range_domRestrict] at h
  have h2 : γ.sweep u = (γ.coord '' γ.box).indicator (γ.sweep u) :=
    (indicator_eq_self.2 fun x hx => by_contra fun h => hx (γ.push_eq_zero _ h)).symm
  rw [h2, eLpNorm_indicator_eq_eLpNorm_restrict hS]
  refine (eLpNorm_le_mul_of_le_smul hle hC hr _).trans_eq ?_
  rw [eLpNorm_map_measure (measurable_sweep he hu).aestronglyMeasurable
    γ.contMDiff_coord.continuous.aemeasurable]
  refine congrArg _ (eLpNorm_congr_ae ?_)
  filter_upwards [ae_restrict_mem γ.isOpen_box.measurableSet] with p hp using γ.push_coord _ hp

omit [T2Space M] in
variable (γ) in
/-- **The averages are bounded in every Lebesgue space.** -/
theorem exists_eLpNorm_sweep_le (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ C : ℝ≥0, ∀ (u : M → ℝ≥0∞) (r : ℝ≥0∞), Measurable u → 1 ≤ r →
      eLpNorm (γ.sweep u) r (frameVolume e) ≤ C * eLpNorm u r (frameVolume e) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := γ.exists_eLpNorm_sweep_le_box he
  obtain ⟨C', hC', hle, -⟩ := γ.exists_map_point_le he
  have hm := γ.measurable_point
  refine ⟨C * C', fun u r hu hr => (hC u r hu hr).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right ((eLpNorm_lintegral_le (hu.comp hm) hr).trans ?_) _
  rw [← eLpNorm_map_measure hu.aestronglyMeasurable hm.aemeasurable]
  exact eLpNorm_le_mul_of_le_smul hle hC' hr _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
theorem sweep_coord (u : M → ℝ≥0∞) {p : Fin 4 → ℝ} (hp : p ∈ γ.box) :
    γ.sweep u (γ.coord p) = ∫⁻ s in Icc (0 : ℝ) 1, u (γ.point (s, p)) :=
  γ.push_coord _ hp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
theorem sweep_eq_zero (u : M → ℝ≥0∞) {x : M} (hx : x ∉ γ.coord '' γ.box) : γ.sweep u x = 0 :=
  γ.push_eq_zero _ hx

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [IsManifold I ∞ M] in
theorem sweep_add {f h : M → ℝ≥0∞} (hf : Measurable f) :
    γ.sweep (f + h) = γ.sweep f + γ.sweep h := by
  funext x
  by_cases hx : x ∈ γ.coord '' γ.box
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [Pi.add_apply, γ.sweep_coord _ hp, γ.sweep_coord _ hp, γ.sweep_coord _ hp]
    exact lintegral_add_left (hf.comp (γ.measurable_point.comp measurable_prodMk_right)) _
  · simp only [Pi.add_apply, γ.sweep_eq_zero _ hx, add_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [IsManifold I ∞ M] in
theorem sweep_const_mul (c : ℝ≥0∞) {f : M → ℝ≥0∞} (hf : Measurable f) (x : M) :
    γ.sweep (fun y => c * f y) x = c * γ.sweep f x := by
  by_cases hx : x ∈ γ.coord '' γ.box
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [γ.sweep_coord _ hp, γ.sweep_coord _ hp]
    exact lintegral_const_mul _ (hf.comp (γ.measurable_point.comp measurable_prodMk_right))
  · simp only [γ.sweep_eq_zero _ hx, mul_zero]

variable [SigmaCompactSpace M] [BoundarylessManifold I M]

omit [T2Space M] in
/-- The norms of the averages over the group. -/
theorem eLpNorm_sum_sweep_le [Fintype G] {q : G → ℍ[ℝ]} (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) (K : ℝ≥0) {f : M → ℝ≥0∞} (hf : Measurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) : eLpNorm (fun x => K * ∑ g : G, γ.sweep f (g • x)) p (frameVolume e) ≤
      K * Fintype.card G * eLpNorm (γ.sweep f) p (frameVolume e) := by
  have hm : ∀ g : G, AEStronglyMeasurable (fun x => γ.sweep f (g • x)) (frameVolume e) := fun g =>
    ((measurable_sweep he hf).comp (ht.contMDiff_smul g).continuous.measurable).aestronglyMeasurable
  have h1 : ∀ g : G, eLpNorm (fun x => γ.sweep f (g • x)) p (frameVolume e) =
      eLpNorm (γ.sweep f) p (frameVolume e) := fun g =>
    eLpNorm_comp_measurePreserving (measurable_sweep he hf).aestronglyMeasurable
      (ht.measurePreserving g)
  have h2 : (fun x => ∑ g : G, γ.sweep f (g • x)) = ∑ g : G, fun x => γ.sweep f (g • x) :=
    funext fun x => by simp only [Finset.sum_apply]
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := K)
    (g := fun x => ∑ g : G, γ.sweep f (g • x)) (ae_of_all _ fun x => le_rfl) p).trans ?_
  rw [ENNReal.smul_def, smul_eq_mul, mul_assoc, h2]
  refine mul_le_mul_right ((eLpNorm_sum_le (fun g _ => hm g) hp).trans_eq ?_) _
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable (γ) in
/-- **The averages over the paths and over the group** as a majorant. -/
def majorant [Fintype G] {q : G → ℍ[ℝ]} (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) (K : ℝ≥0) : Majorant (frameVolume e) where
  toFun u x := K * ∑ g : G, γ.sweep u (g • x)
  bound := K * Fintype.card G * (γ.exists_eLpNorm_sweep_le he).choose
  mono {f h} hfh x := by
    refine mul_le_mul_right (Finset.sum_le_sum fun g _ => ?_) _
    by_cases hx : g • x ∈ γ.coord '' γ.box
    · obtain ⟨p, hp, hpx⟩ := hx
      rw [← hpx, γ.sweep_coord _ hp, γ.sweep_coord _ hp]
      exact lintegral_mono fun s => hfh _
    · rw [γ.sweep_eq_zero _ hx]
      exact zero_le
  add_le {f h} hf hh x := by
    simp only [γ.sweep_add hf, Pi.add_apply, Finset.sum_add_distrib, mul_add, le_rfl]
  smul c f hf := by
    funext x
    simp only [γ.sweep_const_mul _ hf, ← Finset.mul_sum, mul_left_comm]
  measurable hf := (Finset.measurable_sum _ fun g _ => (measurable_sweep he hf).comp
    (ht.contMDiff_smul g).continuous.measurable).const_mul _
  eLpNorm_le {f p} hf hp := (eLpNorm_sum_sweep_le ht he K hf hp).trans (by
    rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_natCast]
    exact (mul_le_mul_right ((γ.exists_eLpNorm_sweep_le he).choose_spec f p hf hp) _).trans_eq
      (mul_assoc _ _ _).symm)

end PathFamily

end FurtherProofs.PropertyP
