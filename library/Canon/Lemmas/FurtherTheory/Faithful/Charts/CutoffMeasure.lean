/-
The square integrable functions over the cut-off of a cocompact group of Moebius transformations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.FormSum

/-!
# Square integrable functions over the cut-off

The area over the cut-off of a cocompact group of Moebius transformations is a finite measure.  The
two halves of the energy of an equivariant map over it agree, and up to an invariant vector the
square mean of the map is bounded by that of its derivative.

## Main definitions

* `FurtherTheory.Faithful.cutoffMeasure`: the area over the cut-off.
* `FurtherTheory.Faithful.equivariantMaps`: the smooth equivariant maps.

## Main results

* `FurtherTheory.Faithful.IsCutoff.exists_lintegral_sub_le`: the Poincaré inequality.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff ENNReal NNReal MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {χ : ℂ → ℝ}

/-- The area over the cut-off. -/
def cutoffMeasure (χ : ℂ → ℝ) : Measure ℂ :=
  volume.withDensity fun z => ENNReal.ofReal (χ z)

/-- A property of the points of the support of the cut-off holds almost everywhere. -/
theorem IsCutoff.ae_cutoffMeasure (hχ : IsCutoff ι χ) {p : ℂ → Prop}
    (h : ∀ᵐ z, z ∈ tsupport χ → p z) : ∀ᵐ z ∂cutoffMeasure χ, p z := by
  rw [cutoffMeasure, ae_withDensity_iff hχ.contDiff.continuous.measurable.ennreal_ofReal]
  filter_upwards [h] with z hz hne
  exact hz (subset_tsupport _ fun h0 => hne (by rw [h0, ENNReal.ofReal_zero]))

/-- The area over the cut-off lives on the half-plane. -/
theorem IsCutoff.cutoffMeasure_absolutelyContinuous (hχ : IsCutoff ι χ) :
    cutoffMeasure χ ≪ volume.restrict upperHalfPlaneSet := fun s hs =>
  measure_eq_zero_iff_ae_notMem.2 (hχ.ae_cutoffMeasure (by
    have h1 := (ae_restrict_iff' isOpen_upperHalfPlaneSet.measurableSet).1
      (measure_eq_zero_iff_ae_notMem.1 hs)
    filter_upwards [h1] with z hz hzχ using hz (hχ.tsupport_subset hzχ)))

/-- The area over the cut-off is finite. -/
theorem IsCutoff.isFiniteMeasure (hχ : IsCutoff ι χ) : IsFiniteMeasure (cutoffMeasure χ) :=
  isFiniteMeasure_withDensity_ofReal
    (hχ.contDiff.continuous.integrable_of_hasCompactSupport hχ.hasCompactSupport).2

omit [InnerProductSpace ℂ V] in
/-- Functions continuous on the half-plane are square integrable over the cut-off. -/
theorem IsCutoff.memLp (hχ : IsCutoff ι χ) {F : ℂ → V} (hF : ContinuousOn F upperHalfPlaneSet) :
    MemLp F 2 (cutoffMeasure χ) := by
  have := hχ.isFiniteMeasure
  obtain ⟨C, hC⟩ := hχ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    (hF.mono hχ.tsupport_subset)
  exact MemLp.of_bound ((hF.aestronglyMeasurable
    isOpen_upperHalfPlaneSet.measurableSet).mono_ac hχ.cutoffMeasure_absolutelyContinuous) C
    (hχ.ae_cutoffMeasure (Eventually.of_forall hC))

/-- The lower integral over the cut-off. -/
theorem IsCutoff.lintegral_cutoffMeasure (hχ : IsCutoff ι χ) {q : ℂ → ℝ≥0∞}
    (hq : AEMeasurable q (volume.restrict upperHalfPlaneSet)) :
    ∫⁻ z, q z ∂cutoffMeasure χ = ∫⁻ z, ENNReal.ofReal (χ z) * q z :=
  lintegral_withDensity_eq_lintegral_mul₀'
    hχ.contDiff.continuous.measurable.ennreal_ofReal.aemeasurable
    (hq.mono_ac hχ.cutoffMeasure_absolutelyContinuous)

/-- The two halves of the energy over the cut-off agree. -/
theorem IsCutoff.lintegral_dzbar_eq [FiniteDimensional ℂ V] (hχ : IsCutoff ι χ)
    (h : IsProperCocompact ι) {φ : ℂ → V} (hφ : IsAffineEquivariant ι R 0 φ)
    (hd : ContDiffOn ℝ ∞ φ upperHalfPlaneSet) :
    ∫⁻ z, ‖dzbar φ z‖ₑ ^ 2 ∂cutoffMeasure χ = ∫⁻ z, ‖dz φ z‖ₑ ^ 2 ∂cutoffMeasure χ := by
  have hdφ := continuousOn_dz isOpen_upperHalfPlaneSet
    (hd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ _))
  have key : ∀ G : ℂ → V, ContinuousOn G upperHalfPlaneSet →
      ∫⁻ z, ‖G z‖ₑ ^ 2 ∂cutoffMeasure χ = ENNReal.ofReal (∫ z, χ z * ‖G z‖ ^ 2) := fun G hG => by
    have hi : Integrable fun z => χ z * ‖G z‖ ^ 2 := Continuous.integrable_of_hasCompactSupport
      (ContinuousOn.continuous_of_tsupport_subset
        (hχ.contDiff.continuous.continuousOn.mul (hG.norm.pow 2)) isOpen_upperHalfPlaneSet
        ((tsupport_mul_subset_left (f := χ)).trans hχ.tsupport_subset))
      hχ.hasCompactSupport.mul_right
    rw [hχ.lintegral_cutoffMeasure ((hG.aestronglyMeasurable
      isOpen_upperHalfPlaneSet.measurableSet).enorm.pow_const 2),
      ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun z => mul_nonneg (hχ.nonneg z) (sq_nonneg _))]
    exact lintegral_congr fun z => by
      rw [ENNReal.ofReal_mul (hχ.nonneg z), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [key _ hdφ.1, key _ hdφ.2, hχ.integral_norm_dz_eq h hφ hd]

/-- **The Poincaré inequality over the cut-off**: up to an invariant vector the mean square of an
equivariant map is bounded by that of its derivative. -/
theorem IsCutoff.exists_lintegral_sub_le [FiniteDimensional ℂ V] (hχ : IsCutoff ι χ)
    (h : IsProperCocompact ι) (R : Γ →* (V ≃ₗᵢ[ℂ] V)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : ℂ → V, IsAffineEquivariant ι R 0 φ →
      ContDiffOn ℝ ∞ φ upperHalfPlaneSet → ∃ v, (∀ γ, R γ v = v) ∧
        ∫⁻ z, ‖φ z - v‖ₑ ^ 2 ∂cutoffMeasure χ ≤ C * ∫⁻ z, ‖dz φ z‖ₑ ^ 2 ∂cutoffMeasure χ := by
  obtain ⟨K, C, hK, hKU, hC, hP⟩ := exists_lintegral_enorm_sub_sq_le_fderiv (ι := ι) R
    hχ.hasCompactSupport.isCompact hχ.tsupport_subset
  obtain ⟨ν, M, hM, -, hν, hνL⟩ := h.exists_weight hχ.contDiff.continuous hχ.hasCompactSupport
    hχ.tsupport_subset hχ.nonneg hχ.periodize_eq
  obtain ⟨C', hC', hνK⟩ := hνL K hK hKU
  obtain ⟨A, hA⟩ := hχ.contDiff.continuous.bounded_above_of_compact_support hχ.hasCompactSupport
  refine ⟨ENNReal.ofReal A * (C * (4 * (C' * M))), by finiteness, fun φ hφ hd => ?_⟩
  have hd1 : ContDiffOn ℝ 1 φ upperHalfPlaneSet := hd.of_le (by norm_num)
  have hdφ := continuousOn_dz isOpen_upperHalfPlaneSet hd1
  have hm : ∀ {G : ℂ → V}, ContinuousOn G upperHalfPlaneSet →
      AEMeasurable (fun z => ‖G z‖ₑ ^ 2) (volume.restrict upperHalfPlaneSet) := fun hG =>
    (hG.aestronglyMeasurable isOpen_upperHalfPlaneSet.measurableSet).enorm.pow_const 2
  have hone : ∀ q : ℂ → ℝ≥0∞, AEMeasurable q (volume.restrict upperHalfPlaneSet) →
      (∀ γ, ∀ z ∈ upperHalfPlaneSet, ‖deriv (moebius (ι γ)) z‖ₑ ^ 2 * q (moebius (ι γ) z) = q z) →
      ∫⁻ z in K, q z ≤ C' * M * ∫⁻ z, q z ∂cutoffMeasure χ := fun q hq hinv => by
    refine (lintegral_mono' hνK le_rfl).trans ?_
    rw [lintegral_smul_measure, hν q hq hinv, hχ.lintegral_cutoffMeasure hq, smul_eq_mul, mul_assoc]
    gcongr
    exact Measure.restrict_le_self
  have h1 := hone _ (hm hdφ.1) fun γ z hz => by
    rw [← mul_pow, ← enorm_smul, (hφ.dz_moebius hd1 γ hz).1, ← ofReal_norm,
      LinearIsometryEquiv.norm_map, ofReal_norm]
  have h2 := hone _ (hm hdφ.2) fun γ z hz => by
    rw [← mul_pow, ← RCLike.enorm_conj (deriv (moebius (ι γ)) z), ← enorm_smul,
      (hφ.dz_moebius hd1 γ hz).2, ← ofReal_norm, LinearIsometryEquiv.norm_map, ofReal_norm]
  rw [hχ.lintegral_dzbar_eq h hφ hd] at h2
  obtain ⟨v, hv, hle⟩ := hP φ hφ hd1
  refine ⟨v, hv, ?_⟩
  calc ∫⁻ z, ‖φ z - v‖ₑ ^ 2 ∂cutoffMeasure χ
      = ∫⁻ z, ENNReal.ofReal (χ z) * ‖φ z - v‖ₑ ^ 2 :=
        hχ.lintegral_cutoffMeasure (hm (hd.continuousOn.sub continuousOn_const))
    _ = ∫⁻ z in tsupport χ, ENNReal.ofReal (χ z) * ‖φ z - v‖ₑ ^ 2 :=
        (setLIntegral_eq_of_support_subset fun z hz => subset_tsupport _ fun h0 =>
          hz (by rw [h0, ENNReal.ofReal_zero, zero_mul])).symm
    _ ≤ ENNReal.ofReal A * ∫⁻ z in tsupport χ, ‖φ z - v‖ₑ ^ 2 := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr with z
        exact (le_abs_self _).trans (hA z)
    _ ≤ ENNReal.ofReal A * (C * ∫⁻ z in K, ‖fderiv ℝ φ z‖ₑ ^ 2) := by gcongr
    _ ≤ ENNReal.ofReal A * (C * (2 * ((∫⁻ z in K, ‖dz φ z‖ₑ ^ 2) +
          ∫⁻ z in K, ‖dzbar φ z‖ₑ ^ 2))) := by
        gcongr
        rw [← lintegral_add_left' ((hm hdφ.1).mono_measure (Measure.restrict_mono hKU le_rfl)),
          ← lintegral_const_mul' _ _ (by norm_num)]
        refine lintegral_mono fun z => ?_
        have e := pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_dz φ z) 2
        simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖dz φ z‖ - ‖dzbar φ z‖)])
    _ ≤ ENNReal.ofReal A * (C * (2 * ((C' * M * ∫⁻ z, ‖dz φ z‖ₑ ^ 2 ∂cutoffMeasure χ) +
          C' * M * ∫⁻ z, ‖dz φ z‖ₑ ^ 2 ∂cutoffMeasure χ))) := by gcongr
    _ = _ := by ring

variable (ι R) in
/-- The smooth equivariant maps. -/
def equivariantMaps : Submodule ℂ (ℂ → V) where
  carrier := {φ | IsAffineEquivariant ι R 0 φ ∧ ContDiffOn ℝ ∞ φ upperHalfPlaneSet}
  add_mem' := fun {a b} ha hb => ⟨fun γ z hz => by
    simp only [Pi.add_apply, ha.1 γ z hz, hb.1 γ z hz, map_add, Pi.zero_apply, zero_add],
    ha.2.add hb.2⟩
  zero_mem' := ⟨fun γ z _ => by simp, contDiffOn_const⟩
  smul_mem' := fun c a ha => ⟨fun γ z hz => by
    simp only [Pi.smul_apply, ha.1 γ z hz, map_smul, Pi.zero_apply, zero_add],
    contDiffOn_const.smul ha.2⟩

/-- A linear operator on the smooth equivariant maps, with values continuous on the half-plane, as
an operator with values square integrable over the cut-off. -/
def IsCutoff.toLp (hχ : IsCutoff ι χ) (P : (ℂ → V) → ℂ → V)
    (hP : ∀ φ ∈ equivariantMaps ι R, ContinuousOn (P φ) upperHalfPlaneSet)
    (hadd : ∀ φ ∈ equivariantMaps ι R, ∀ φ' ∈ equivariantMaps ι R, ∀ z ∈ upperHalfPlaneSet,
      P (φ + φ') z = P φ z + P φ' z)
    (hsmul : ∀ (c : ℂ), ∀ φ ∈ equivariantMaps ι R, ∀ z ∈ upperHalfPlaneSet,
      P (c • φ) z = c • P φ z) :
    equivariantMaps ι R →ₗ[ℂ] Lp V 2 (cutoffMeasure χ) where
  toFun φ := (hχ.memLp (hP φ φ.2)).toLp
  map_add' φ φ' := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (hχ.ae_cutoffMeasure (Eventually.of_forall fun z hz => ?_))
    exact hadd φ φ.2 φ' φ'.2 z (hχ.tsupport_subset hz)
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (hχ.ae_cutoffMeasure (Eventually.of_forall fun z hz => ?_))
    exact hsmul c φ φ.2 z (hχ.tsupport_subset hz)

omit [InnerProductSpace ℂ V] in
/-- A bound of square means as a bound of norms. -/
theorem norm_toLp_le {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {f g : α → V}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ ≤ C * ∫⁻ z, ‖g z‖ₑ ^ 2 ∂μ) :
    ‖hf.toLp f‖ ≤ (C ^ (1 / 2 : ℝ)).toReal * ‖hg.toLp g‖ := by
  have he2 : ∀ G : α → V, eLpNorm G 2 μ = (∫⁻ z, ‖G z‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := fun G => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
    norm_cast
  rw [Lp.norm_toLp, Lp.norm_toLp, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC)
    hg.eLpNorm_ne_top) ?_
  rw [he2, he2, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact ENNReal.rpow_le_rpow h (by norm_num)

end FurtherTheory.Faithful
