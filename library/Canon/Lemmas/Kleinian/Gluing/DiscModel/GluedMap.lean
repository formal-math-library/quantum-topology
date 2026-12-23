/-
The quasiconformal map of the plane from two half-plane maps and a barycentric extension.
-/
import Canon.Lemmas.Analysis.BarycentricExtension.Homeomorph
import Canon.Lemmas.Kleinian.Gluing.DiscModel.HalfPlaneMap
import Canon.Lemmas.Kleinian.Uniformisation.LineWeak
import Canon.Lemmas.MeasurableRiemannMapping.Closure

/-!
# Gluing two half-plane maps

Half-plane maps of the two sides of a curve through infinity and an increasing bijection of the
line comparing their boundary values give a homeomorphism of the plane: the first map above, and
the second after the reflected barycentric extension below.  With a bound on the dilatation of
the extension it is, after an affine normalisation, a normalised quasiconformal map.

## Main definitions and results

* `Kleinian.Gluing.gluedMap`: the map.
* `Kleinian.Gluing.isHomeomorph_gluedMap`: it is a homeomorphism of the plane.
* `Kleinian.Gluing.exists_isNormalisedQC_gluedMap`: it is quasiconformal.
-/

open Set Filter Topology Complex MeasureTheory BarycentricExtension Kleinian.Uniformisation
open MeasurableRiemann StableMappingClass.Moduli
open scoped ComplexConjugate

noncomputable section

namespace Kleinian.Gluing

/-- The first map above the line and the second after the reflected extension below. -/
def gluedMap (R₁ R₂ : ℂ → ℂ) (φ : ℝ → ℝ) (z : ℂ) : ℂ :=
  if 0 ≤ z.im then R₁ z else R₂ (-conj (extension φ (conj z)))

variable {R₁ R₂ : ℂ → ℂ} {W₁ W₂ : Set ℂ} {φ : ℝ ≃o ℝ}

/-- Above and on the line. -/
theorem gluedMap_of_nonneg {z : ℂ} (hz : 0 ≤ z.im) : gluedMap R₁ R₂ φ z = R₁ z :=
  if_pos hz

/-- Below the line. -/
theorem gluedMap_of_neg {z : ℂ} (hz : z.im < 0) :
    gluedMap R₁ R₂ φ z = R₂ (-conj (extension φ (conj z))) :=
  if_neg (not_le.2 hz)

/-- The reflected extension takes the lower half-plane into the upper one. -/
theorem im_reflectedExtension_pos (φ : ℝ ≃o ℝ) {z : ℂ} (hz : z.im < 0) :
    0 < (-conj (extension φ (conj z))).im := by
  simpa using im_extension_pos φ (show 0 < (conj z).im by simpa using hz)

/-- The map is continuous. -/
theorem continuous_gluedMap (h₁ : IsHalfPlaneMap R₁ W₁) (h₂ : IsHalfPlaneMap R₂ W₂)
    (heq : ∀ t : ℝ, R₂ ((-φ t : ℝ) : ℂ) = R₁ t) : Continuous (gluedMap R₁ R₂ φ) := by
  have hlo : IsOpen {z : ℂ | z.im < 0} := isOpen_lt continuous_im continuous_const
  have hconj : ∀ z : ℂ, z.im < 0 → conj z ∈ upper := fun z hz => show 0 < (conj z).im by simpa using hz
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · refine ContinuousAt.congr ?_ (eventuallyEq_of_mem (hlo.mem_nhds hz)
      fun w hw => (gluedMap_of_neg hw).symm)
    have hg : ContinuousAt (fun w => -conj (extension φ (conj w))) z :=
      (continuous_conj.continuousAt.comp
        ((((continuousOn_extension φ).continuousAt (isOpen_upper.mem_nhds (hconj z hz))).comp
          continuous_conj.continuousAt))).neg
    exact ContinuousAt.comp (g := R₂) (f := fun w => -conj (extension φ (conj w)))
      (h₂.continuousOn.continuousAt (mem_of_superset ((isOpen_lt continuous_const
        continuous_im).mem_nhds (im_reflectedExtension_pos φ hz))
        fun w hw => mem_closedHalfPlane_of_pos hw)) hg
  · have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz)
    rw [← continuousWithinAt_univ, show (univ : Set ℂ) = closedHalfPlane ∪ {w | w.im < 0} from
      (eq_univ_of_forall fun w : ℂ => (le_or_gt 0 w.im).imp (fun h => h) fun h => h).symm]
    refine ContinuousWithinAt.union ((h₁.continuousOn z hz.ge).congr
      (fun w (hw : 0 ≤ w.im) => gluedMap_of_nonneg hw) (gluedMap_of_nonneg hz.ge)) ?_
    rw [ContinuousWithinAt, gluedMap_of_nonneg hz.ge, hz', ← heq]
    refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun w hw => (gluedMap_of_neg hw).symm) ?_
    refine (h₂.continuousOn _ (ofReal_mem_closedHalfPlane (-φ z.re))).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw =>
        mem_closedHalfPlane_of_pos (im_reflectedExtension_pos φ hw)⟩)
    have hc : Tendsto (conj : ℂ → ℂ) (𝓝[{w | w.im < 0}] (z.re : ℂ)) (𝓝[upper] (z.re : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hconj⟩
      simpa using (continuous_conj.tendsto (z.re : ℂ)).mono_left nhdsWithin_le_nhds
    have := (((continuous_conj.tendsto _).comp ((tendsto_extension_ofReal φ z.re).comp hc))).neg
    simpa [Function.comp_def] using this
  · exact (h₁.continuousOn.continuousAt (mem_of_superset ((isOpen_lt continuous_const
      continuous_im).mem_nhds hz) fun w hw => mem_closedHalfPlane_of_pos hw)).congr
      (eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_im).mem_nhds hz)
        fun w (hw : 0 < w.im) => (gluedMap_of_nonneg hw.le).symm)

/-- The lower half-plane goes onto the second side. -/
theorem image_gluedMap_lower (h₂ : IsHalfPlaneMap R₂ W₂) :
    gluedMap R₁ R₂ φ '' {z | z.im < 0} = W₂ := by
  rw [← h₂.image_upper]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, im_reflectedExtension_pos φ hz, (gluedMap_of_neg hz).symm⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, hu, hu'⟩ := (bijOn_extension φ).surjOn
      (show -conj w ∈ upper from show 0 < (-conj w).im by simpa using hw)
    have hu0 : (conj u).im < 0 := by simpa using (show 0 < u.im from hu)
    refine ⟨conj u, hu0, ?_⟩
    rw [gluedMap_of_neg hu0, conj_conj, hu', map_neg, conj_conj, neg_neg]

/-- The map is injective. -/
theorem injective_gluedMap (h₁ : IsHalfPlaneMap R₁ W₁) (h₂ : IsHalfPlaneMap R₂ W₂)
    (hd : Disjoint W₁ W₂) : Function.Injective (gluedMap R₁ R₂ φ) := by
  have key : ∀ z w : ℂ, 0 ≤ z.im → w.im < 0 → gluedMap R₁ R₂ φ z ≠ gluedMap R₁ R₂ φ w :=
    fun z w hz hw h => disjoint_left.1 (hd.closure_left h₂.isOpen)
      (h₁.image_closedHalfPlane ▸ mem_image_of_mem R₁ hz)
      (by
        rw [← image_gluedMap_lower (R₁ := R₁) (φ := φ) h₂, ← gluedMap_of_nonneg (R₁ := R₁) (R₂ := R₂) (φ := φ) hz, h]
        exact mem_image_of_mem _ hw)
  intro z w h
  rcases le_or_gt 0 z.im with hz | hz <;> rcases le_or_gt 0 w.im with hw | hw
  · exact h₁.injOn hz hw (by rwa [gluedMap_of_nonneg hz, gluedMap_of_nonneg hw] at h)
  · exact absurd h (key z w hz hw)
  · exact absurd h.symm (key w z hw hz)
  · rw [gluedMap_of_neg hz, gluedMap_of_neg hw] at h
    have h' := h₂.injOn (mem_closedHalfPlane_of_pos (im_reflectedExtension_pos φ hz))
      (mem_closedHalfPlane_of_pos (im_reflectedExtension_pos φ hw)) h
    exact (starRingEnd ℂ).injective ((bijOn_extension φ).injOn
      (show 0 < (conj z).im by simpa using hz) (show 0 < (conj w).im by simpa using hw)
      ((starRingEnd ℂ).injective (neg_injective h')))

/-- **The map is a homeomorphism of the plane.** -/
theorem isHomeomorph_gluedMap (h₁ : IsHalfPlaneMap R₁ W₁) (h₂ : IsHalfPlaneMap R₂ W₂)
    (hd : Disjoint W₁ W₂) (hu : closure W₁ ∪ W₂ = univ)
    (heq : ∀ t : ℝ, R₂ ((-φ t : ℝ) : ℂ) = R₁ t) : IsHomeomorph (gluedMap R₁ R₂ φ) := by
  have hc := continuous_gluedMap h₁ h₂ heq
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨hc, ?_, injective_gluedMap h₁ h₂ hd, fun w => ?_⟩
  · refine (isProperMap_iff_tendsto_cocompact.2 ⟨hc, ?_⟩).isClosedMap
    refine Tendsto.if h₁.tendsto ?_
    have hconj : Tendsto (conj : ℂ → ℂ) (cocompact ℂ ⊓ 𝓟 {z | ¬0 ≤ z.im})
        (cocompact ℂ ⊓ 𝓟 upper) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (mem_inf_of_right fun z (hz : ¬0 ≤ z.im) =>
        show 0 < (conj z).im by simpa using not_le.1 hz)⟩
      exact conjLIE.toHomeomorph.isClosedEmbedding.tendsto_cocompact.mono_left inf_le_left
    refine h₂.tendsto.comp (tendsto_inf.2 ⟨?_, tendsto_principal.2 (mem_inf_of_right
      fun z (hz : ¬0 ≤ z.im) => mem_closedHalfPlane_of_pos (im_reflectedExtension_pos φ (not_le.1 hz)))⟩)
    exact (conjLIE.toHomeomorph.trans (Homeomorph.neg ℂ)).isClosedEmbedding.tendsto_cocompact.comp
      ((tendsto_extension_cocompact φ).comp hconj)
  · rcases hu.ge (mem_univ w) with hw | hw
    · obtain ⟨z, hz, rfl⟩ := h₁.image_closedHalfPlane.ge hw
      exact ⟨z, gluedMap_of_nonneg hz⟩
    · obtain ⟨z, -, rfl⟩ := (image_gluedMap_lower (R₁ := R₁) (φ := φ) h₂).ge hw
      exact ⟨z, rfl⟩

/-- **The map is quasiconformal**: with a bound on the dilatation of the extension its affine
normalisation is a normalised quasiconformal map. -/
theorem exists_isNormalisedQC_gluedMap (h₁ : IsHalfPlaneMap R₁ W₁) (h₂ : IsHalfPlaneMap R₂ W₂)
    (hd : Disjoint W₁ W₂) (hu : closure W₁ ∪ W₂ = univ)
    (heq : ∀ t : ℝ, R₂ ((-φ t : ℝ) : ℂ) = R₁ t) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hk : ∀ z : ℂ, 0 < z.im → ‖dilatationOf φ z‖ ≤ k) :
    ∃ (F : ℂ ≃ₜ ℂ) (a b : ℂ), a ≠ 0 ∧ IsNormalisedQC k F ∧
      ∀ z, gluedMap R₁ R₂ φ z = a * F z + b := by
  set f := gluedMap R₁ R₂ φ
  have hhom := isHomeomorph_gluedMap h₁ h₂ hd hu heq
  set a := f 1 - f 0
  have ha : a ≠ 0 := sub_ne_zero.2 (hhom.injective.ne one_ne_zero)
  set A : ℂ ≃ₜ ℂ := (Homeomorph.addRight (-f 0)).trans (Homeomorph.mulRight₀ a⁻¹ (inv_ne_zero ha))
  set F : ℂ ≃ₜ ℂ := hhom.homeomorph.trans A
  have hF : ∀ z, F z = (f z - f 0) * a⁻¹ := fun z => by
    simp [F, A, f, IsHomeomorph.homeomorph_apply, sub_eq_add_neg]
  have hAd : DifferentiableOn ℂ (fun w => (w - f 0) * a⁻¹) univ :=
    ((differentiableOn_id.sub_const _).mul_const _)
  have hA' : ∀ w ∈ (univ : Set ℂ), deriv (fun w => (w - f 0) * a⁻¹) w ≠ 0 := fun w _ => by
    rw [(((hasDerivAt_id' w).sub_const (f 0)).mul_const a⁻¹).deriv]
    simpa using ha
  -- the two halves
  have hup : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hlo : IsOpen {z : ℂ | z.im < 0} := isOpen_lt continuous_im continuous_const
  have hdu : IsDilatationOn (fun _ => 0) f {z | 0 < z.im} :=
    (isDilatationOn_zero hup h₁.differentiableOn (fun z hz =>
      deriv_ne_zero_of_injOn hup h₁.differentiableOn
        (h₁.injOn.mono fun _ hw => mem_closedHalfPlane_of_pos hw) hz) fun _ _ => rfl).congr_fun hup
      fun z (hz : 0 < z.im) => gluedMap_of_nonneg hz.le
  have hdl : IsDilatationOn (fun z => conj (dilatationOf φ (conj z))) f {z | z.im < 0} := by
    have hG : DifferentiableOn ℂ (fun w => R₂ (-w)) {z | z.im < 0} :=
      h₂.differentiableOn.comp differentiableOn_id.neg fun w (hw : w.im < 0) => by simpa using hw
    have hGi : InjOn (fun w => R₂ (-w)) {z | z.im < 0} := fun u hu v hv e => neg_injective
      (h₂.injOn (mem_closedHalfPlane_of_pos (by simpa using (hu : u.im < 0)))
        (mem_closedHalfPlane_of_pos (by simpa using (hv : v.im < 0))) e)
    have hpre : conj ⁻¹' upper = {z : ℂ | z.im < 0} := by
      ext z
      simp [upper]
    have h0 := (isDilatationOn_extension φ).conj_conj isOpen_upper
    have hmaps : MapsTo (fun z => conj (extension φ (conj z))) {z | z.im < 0} {z | z.im < 0} :=
      fun z (hz : z.im < 0) => by
        simpa using im_extension_pos φ (show 0 < (conj z).im by simpa using hz)
    rw [hpre] at h0
    exact (h0.comp_left hlo hlo hG (fun w hw => deriv_ne_zero_of_injOn hlo hG hGi hw)
      hmaps).congr_fun hlo fun z hz => gluedMap_of_neg hz
  have key : ∀ {μ : ℂ → ℂ} {S : Set ℂ}, IsOpen S → IsDilatationOn μ f S →
      IsDilatationOn (dilatation F) F S ∧ ∀ z ∈ S, dilatation F z = μ z := fun hS h => by
    have h' := (h.comp_left hS isOpen_univ hAd hA' (mapsTo_univ _ _)).congr_fun hS
      (g := F) fun z _ => hF z
    exact ⟨⟨h'.contDiffOn, h'.normSq_lt, fun z hz => by
      rw [← h'.eq_dilatation hz]; exact h'.equation z hz⟩, fun z hz => (h'.eq_dilatation hz).symm⟩
  have hd' : IsDilatationOn (dilatation F) F offLine :=
    isDilatationOn_of_forall_exists fun z (hz : z.im ≠ 0) => by
      rcases hz.lt_or_gt with h | h
      · exact ⟨_, hlo, h, (key hlo hdl).1⟩
      · exact ⟨_, hup, h, (key hup hdu).1⟩
  have hb : ∀ z ∈ offLine, ‖dilatation F z‖ ≤ k := fun z (hz : z.im ≠ 0) => by
    rcases hz.lt_or_gt with h | h
    · rw [(key hlo hdl).2 z h, norm_conj]
      exact hk _ (by simpa using h)
    · rw [(key hup hdu).2 z h, norm_zero]
      exact hk0
  have hw := hasWeakWirtinger_of_isDilatationOn F.continuous F.injective hd' hk1 hb
  have hmeas : Measurable (dilatation F) := by
    have h1 : ∀ v : ℂ, Measurable fun z => fderiv ℝ F z v := measurable_fderiv_apply_const ℝ F
    exact (((h1 1).add ((h1 I).const_mul I)).div_const 2).div
      (((h1 1).sub ((h1 I).const_mul I)).div_const 2)
  refine ⟨F, a, f 0, ha, ⟨?_, ?_, dilatation F, wirtinger F, hmeas.aestronglyMeasurable,
    ae_mem_offLine.mono fun z hz => hb z hz, hw.congr (ae_of_all _ fun _ => rfl)
      (ae_mem_offLine.mono fun z hz => hd'.equation z hz)⟩, fun z => ?_⟩
  · rw [hF, sub_self, zero_mul]
  · rw [hF, mul_inv_cancel₀ ha]
  · rw [hF, mul_comm, mul_assoc, inv_mul_cancel₀ ha, mul_one, sub_add_cancel]

end Kleinian.Gluing
