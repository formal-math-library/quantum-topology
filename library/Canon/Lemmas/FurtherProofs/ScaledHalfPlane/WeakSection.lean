/-
The scaled jet of a section on the half plane with marked points has the weak derivatives of its
value in the last two entries.
-/
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Area
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.TestMaps

/-!
# Weak derivatives of sections

In the coordinates `t + i s` of the half plane the section recorded by a jet has weak derivatives,
given by the other two entries of the jet without their scale: this is a closed condition, and it
holds for the jets of test maps.

## Main results

* `ScaledHalfPlane.halfCoord`: the coordinates.
* `ScaledHalfPlane.memLp_field`: the spaces `L⁴` on compact sets.
* `ScaledHalfPlane.hasWeakPartial_section`: the weak derivatives of a section.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
open KnotContact (upperHalf)
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {X : Finset ℂ} {C : ℝ} {w : ℂ → ℝ}

/-- The density is continuous off the marked points. -/
theorem continuousOn_density (X : Finset ℂ) : ContinuousOn (density X) (X : Set ℂ)ᶜ := by
  refine continuousOn_finsetSum _ fun a ha => ContinuousOn.inv₀ (by fun_prop) fun z hz => ?_
  refine pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 ?_))
  rintro rfl
  exact hz ha

/-- On a compact set off the marked points Lebesgue measure is at most a multiple of the area. -/
theorem exists_restrict_le_smul_area (hX : IsMarking X) (hw : IsWeight X C w) {K : Set ℂ}
    (hK : IsCompact K) (hKX : K ⊆ upperHalf \ X) :
    ∃ c : ℝ≥0, volume.restrict K ≤ c • area X w := by
  have hg : ContinuousOn (fun z => w z ^ 4 * density X z) K :=
    ((hw.contDiffOn.continuousOn.mono hKX).pow 4).mul
      ((continuousOn_density X).mono fun z hz => (hKX hz).2)
  have hpos : ∀ z ∈ K, 0 < w z ^ 4 * density X z := fun z hz =>
    mul_pos (pow_pos (hw.pos z (hKX hz)) 4) (density_pos hX.1 (hKX hz).2)
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ z ∈ K, m ≤ w z ^ 4 * density X z := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun z hz => absurd hz (notMem_empty z)⟩
    · obtain ⟨z₀, hz₀, h⟩ := hK.exists_isMinOn hne hg
      exact ⟨_, hpos z₀ hz₀, fun z hz => h hz⟩
  have hm0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm).ne'
  refine ⟨m⁻¹.toNNReal, Measure.le_iff.2 fun A hA => ?_⟩
  have hc : (m⁻¹.toNNReal : ℝ≥0∞) = (ENNReal.ofReal m)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hm]; rfl
  rw [Measure.restrict_apply hA, Measure.smul_apply, area, withDensity_apply _ hA,
    Measure.restrict_restrict hA, ENNReal.smul_def, smul_eq_mul, hc]
  calc volume (A ∩ K) = (ENNReal.ofReal m)⁻¹ * (ENNReal.ofReal m * volume (A ∩ K)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hm0 ENNReal.ofReal_ne_top, one_mul]
    _ = (ENNReal.ofReal m)⁻¹ * ∫⁻ _ in A ∩ K, ENNReal.ofReal m := by rw [setLIntegral_const]
    _ ≤ (ENNReal.ofReal m)⁻¹ * ∫⁻ z in A ∩ K, ENNReal.ofReal (w z ^ 4 * density X z) := by
        exact mul_le_mul' le_rfl (setLIntegral_mono' (hA.inter hK.measurableSet) fun z hz =>
          ENNReal.ofReal_le_ofReal (hmK z hz.2))
    _ ≤ _ := by
        exact mul_le_mul' le_rfl
          (lintegral_mono_set (inter_subset_inter_right _ fun z hz => (hKX hz).1))

/-- The coordinates `t + i s` of the half plane `0 ≤ s`. -/
def halfCoord : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans Complex.equivRealProdCLM.symm

/-- The coordinates preserve Lebesgue measure. -/
theorem measurePreserving_halfCoord : MeasurePreserving halfCoord :=
  Complex.volume_preserving_equiv_real_prod.symm.comp Measure.measurePreserving_swap

/-- A continuous field of linear maps acts continuously from `L⁴` for the area to `L⁴` on a compact
set off the marked points. -/
theorem exists_eLpNorm_field_le (hX : IsMarking X) (hw : IsWeight X C w) {K : Set ℂ}
    (hK : IsCompact K) (hKX : K ⊆ upperHalf \ X) {E J : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup J] [NormedSpace ℝ J] {P : ℂ → J →L[ℝ] E}
    (hP : ContinuousOn P K) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ f : ℂ → J, AEStronglyMeasurable f (area X w) →
      AEStronglyMeasurable (fun p => P (halfCoord p) (f (halfCoord p)))
        (volume.restrict (halfCoord ⁻¹' K)) ∧
      eLpNorm (fun p => P (halfCoord p) (f (halfCoord p))) 4 (volume.restrict (halfCoord ⁻¹' K)) ≤
        c * eLpNorm f 4 (area X w) := by
  obtain ⟨c, hc⟩ := exists_restrict_le_smul_area hX hw hK hKX
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hP
  have hm := measurePreserving_halfCoord.restrict_preimage hK.measurableSet
  refine ⟨ENNReal.ofReal M * (c ^ (4 : ℝ≥0∞).toReal⁻¹ : ℝ≥0), by finiteness, fun f hf => ?_⟩
  have hf' : AEStronglyMeasurable f (volume.restrict K) := (hf.smul_measure c).mono_measure hc
  have hPf : AEStronglyMeasurable (fun z => P z (f z)) (volume.restrict K) :=
    (ContinuousLinearMap.id ℝ (J →L[ℝ] E)).aestronglyMeasurable_comp₂
      (hP.aestronglyMeasurable hK.measurableSet) hf'
  refine ⟨hPf.comp_measurePreserving hm, ?_⟩
  refine (eLpNorm_comp_measurePreserving hPf hm).trans_le ?_
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := M) (g := f) ?_ 4).trans ?_
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact ((P z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _))
  · rw [mul_assoc]
    refine mul_le_mul' le_rfl ((eLpNorm_mono_measure f hc).trans_eq ?_)
    rw [eLpNorm_smul_measure_of_ne_top' (by simp), ENNReal.smul_def, smul_eq_mul]

/-- The values of a continuous field at a function in `L⁴` for the area form one in `L⁴` on a
compact set off the marked points. -/
theorem memLp_field (hX : IsMarking X) (hw : IsWeight X C w) {K : Set ℂ} (hK : IsCompact K)
    (hKX : K ⊆ upperHalf \ X) {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J] {P : ℂ → J →L[ℝ] E} (hP : ContinuousOn P K)
    (ξ : Lp J 4 (area X w)) :
    MemLp (fun p => P (halfCoord p) (ξ (halfCoord p))) 4 (volume.restrict (halfCoord ⁻¹' K)) := by
  obtain ⟨c, hc, h⟩ := exists_eLpNorm_field_le hX hw hK hKX hP
  obtain ⟨h₁, h₂⟩ := h ξ (Lp.aestronglyMeasurable ξ)
  exact ⟨h₁, h₂.trans_lt (ENNReal.mul_lt_top hc.lt_top (Lp.eLpNorm_lt_top ξ))⟩

/-- The weak derivative relation is closed under limits in `L⁴` for the area. -/
theorem isClosed_setOf_hasWeakPartial (hX : IsMarking X) (hw : IsWeight X C w) {K : Set ℂ}
    (hK : IsCompact K) (hKX : K ⊆ upperHalf \ X) {E J : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup J] [NormedSpace ℝ J]
    {P Q : ℂ → J →L[ℝ] E} (hP : ContinuousOn P K) (hQ : ContinuousOn Q K) (v : ℝ × ℝ) :
    IsClosed {ξ : Lp J 4 (area X w) | HasWeakPartial (halfCoord ⁻¹' K) v
      (fun p => P (halfCoord p) (ξ (halfCoord p))) fun p => Q (halfCoord p) (ξ (halfCoord p))} := by
  refine IsSeqClosed.isClosed fun ξ η hξ hlim => ?_
  have hlim' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' ξ η).1 hlim
  have hmem : ∀ {P : ℂ → J →L[ℝ] E}, ContinuousOn P K → ∀ ξ : Lp J 4 (area X w),
      MemLp (fun p => P (halfCoord p) (ξ (halfCoord p))) 4 (volume.restrict (halfCoord ⁻¹' K)) :=
    fun hP ξ => memLp_field hX hw hK hKX hP ξ
  have hten : ∀ {P : ℂ → J →L[ℝ] E}, ContinuousOn P K → Tendsto (fun n => eLpNorm
      ((fun p => P (halfCoord p) (ξ n (halfCoord p))) -
        fun p => P (halfCoord p) (η (halfCoord p))) 4 (volume.restrict (halfCoord ⁻¹' K)))
      atTop (𝓝 0) := fun {P} hP => by
    obtain ⟨c, hc, h⟩ := exists_eLpNorm_field_le hX hw hK hKX hP
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul hlim' (.inr hc)) (fun _ => zero_le) fun n => ?_
    refine le_trans (le_of_eq ?_) (h (ξ n - η)
      ((Lp.aestronglyMeasurable (ξ n)).sub (Lp.aestronglyMeasurable η))).2
    congr 1
    funext p
    simp
  exact HasWeakPartial.of_tendsto hξ (fun n => hmem hP (ξ n)) (fun n => hmem hQ (ξ n)) (hmem hP η)
    (hmem hQ η) (hten hP) (hten hQ)

/-- The open half plane has no marked points. -/
theorem subset_diff_of_pos (hX : IsMarking X) {K : Set ℂ} (hK : K ⊆ {z | 0 < z.im}) :
    K ⊆ upperHalf \ X :=
  fun z hz => ⟨show 0 ≤ z.im from le_of_lt (hK hz), fun h => absurd (hK hz) (not_lt.2 (hX.2 z h))⟩

/-- The real part is the second coordinate. -/
theorem halfCoord_re (p : ℝ × ℝ) : (halfCoord p).re = p.2 := rfl

/-- The imaginary part is the first coordinate. -/
theorem halfCoord_im (p : ℝ × ℝ) : (halfCoord p).im = p.1 := rfl

/-- The first coordinate direction is `i`. -/
theorem halfCoord_fst : halfCoord ((1 : ℝ), (0 : ℝ)) = Complex.I := by
  apply Complex.ext <;> simp [halfCoord_re, halfCoord_im]

/-- The second coordinate direction is `1`. -/
theorem halfCoord_snd : halfCoord ((0 : ℝ), (1 : ℝ)) = 1 := by
  apply Complex.ext <;> simp [halfCoord_re, halfCoord_im]

/-- An assertion that holds almost everywhere for the area holds almost everywhere in the
coordinates. -/
theorem ae_halfCoord (hX : IsMarking X) (hw : IsWeight X C w) {K : Set ℂ} (hK : MeasurableSet K)
    (hKi : K ⊆ {z | 0 < z.im}) {P : ℂ → Prop} (h : ∀ᵐ z ∂area X w, P z) :
    ∀ᵐ p ∂volume.restrict (halfCoord ⁻¹' K), P (halfCoord p) := by
  have h₁ := (ae_area_iff hX hw).1 h
  exact (measurePreserving_halfCoord.restrict_preimage hK).quasiMeasurePreserving.ae
    (ae_restrict_of_ae_restrict_of_subset (fun z hz => (subset_diff_of_pos hX hKi hz).1) h₁)

/-- The inverse of the scale is continuous off the marked points. -/
theorem continuousOn_inv_scale (hX : IsMarking X) {K : Set ℂ} (hKX : K ⊆ upperHalf \ X) :
    ContinuousOn (fun z => (scale X z)⁻¹) K := fun _ hz =>
  ((contDiffAt_scale hX.1 (hKX hz).2).continuousAt.inv₀
    (scale_pos hX.1 (hKX hz).2).ne').continuousWithinAt

/-- **Weak derivatives.**  The last two entries of the jet of a section are the scaled weak
derivatives of the first. -/
theorem hasWeakPartial_section (hX : IsMarking X) (hw : IsWeight X C w)
    {F : ℝ → Submodule ℝ (Fin d → ℂ)} (ξ : sections X w F) {K : Set ℂ} (hK : IsCompact K)
    (hKi : K ⊆ {z | 0 < z.im}) :
    HasWeakPartial (halfCoord ⁻¹' K) (1, 0) (fun p => (ξ.1 (halfCoord p)).1)
        (fun p => (scale X (halfCoord p))⁻¹ • (ξ.1 (halfCoord p)).2.2) ∧
      HasWeakPartial (halfCoord ⁻¹' K) (0, 1) (fun p => (ξ.1 (halfCoord p)).1)
        (fun p => (scale X (halfCoord p))⁻¹ • (ξ.1 (halfCoord p)).2.1) := by
  have hKX := subset_diff_of_pos hX hKi
  have hs := continuousOn_inv_scale hX hKX
  set π₂ := ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))
  have key : ∀ (η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (area X w)) v, IsTest X F v →
      η =ᵐ[area X w] jet X v → ∀ a : ℝ × ℝ, HasWeakPartial (halfCoord ⁻¹' K) a
        (fun p => (η (halfCoord p)).1) fun p => fderivWithin ℝ v upperHalf (halfCoord p)
          (halfCoord a) := by
    intro η v hv hη a
    have hd : ∀ p ∈ halfCoord ⁻¹' K, ContDiffAt ℝ ∞ v (halfCoord p) ∧ upperHalf ∈ 𝓝 (halfCoord p) :=
      fun p hp => by
        have h : upperHalf ∈ 𝓝 (halfCoord p) := by
          rw [← mem_interior_iff_mem_nhds, interior_upperHalf]
          exact hKi hp
        exact ⟨hv.contDiffOn.contDiffAt h, h⟩
    have h := hasWeakPartial_fderiv (U := halfCoord ⁻¹' K) (v := a) (f := v ∘ halfCoord)
      fun p hp => (((hd p (interior_subset hp)).1.comp p halfCoord.contDiff.contDiffAt).of_le
        (by simp)).contDiffWithinAt
    refine h.congr ?_ ?_
    · filter_upwards [ae_halfCoord hX hw hK.measurableSet hKi hη] with p hp
      rw [hp]
      rfl
    · filter_upwards [ae_restrict_mem (hK.measurableSet.preimage halfCoord.continuous.measurable)]
        with p hp
      rw [((hd p hp).1.differentiableAt (by simp)).hasFDerivAt.comp p halfCoord.hasFDerivAt
        |>.fderiv, fderivWithin_of_mem_nhds (hd p hp).2]
      rfl
  have hmain : ∀ (L : (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (a : ℝ × ℝ),
      (∀ z (v : ℂ → Fin d → ℂ), L (jet X v z).2 =
        scale X z • fderivWithin ℝ v upperHalf z (halfCoord a)) →
      HasWeakPartial (halfCoord ⁻¹' K) a (fun p => (ξ.1 (halfCoord p)).1)
        fun p => (scale X (halfCoord p))⁻¹ • L (ξ.1 (halfCoord p)).2 := by
    intro L a hL
    refine forall_mem_sections (isClosed_setOf_hasWeakPartial hX hw hK hKX
      (P := fun _ => ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
      (Q := fun z => (scale X z)⁻¹ • L.comp π₂) continuousOn_const (hs.smul continuousOn_const) a)
      (fun η v hv hη => (key η v hv hη a).congr .rfl ?_) ξ.1 ξ.2
    filter_upwards [ae_halfCoord hX hw hK.measurableSet hKi hη,
      ae_restrict_mem (hK.measurableSet.preimage halfCoord.continuous.measurable)] with p hp hpK
    have h := (scale_pos hX.1 (hKX hpK).2).ne'
    simp only [smul_apply, ContinuousLinearMap.comp_apply, hp]
    rw [show π₂ (jet X v (halfCoord p)) = (jet X v (halfCoord p)).2 from rfl, hL, inv_smul_smul₀ h]
  refine ⟨hmain (ContinuousLinearMap.snd ℝ _ _) (1, 0) fun z v => ?_,
    hmain (ContinuousLinearMap.fst ℝ _ _) (0, 1) fun z v => ?_⟩
  · rw [halfCoord_fst]
    rfl
  · rw [halfCoord_snd]
    rfl

end ScaledHalfPlane

end
