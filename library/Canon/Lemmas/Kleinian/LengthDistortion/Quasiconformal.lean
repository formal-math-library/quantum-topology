/-
Quasiconformal maps seen in charts of the half-plane distort lengths by a bounded factor.
-/
import Canon.Lemmas.Kleinian.LengthDistortion.Multiplier
import Canon.Lemmas.MeasurableRiemannMapping.CoefficientLimit

/-!
# Quasiconformal maps in charts

A normalised quasiconformal map of the plane is locally uniformly a limit of smooth ones of the
same dilatation, so seen in univalent charts of the half-plane it is a limit of maps of bounded
dilatation and Wolpert's lemma applies to it.

## Main results

* `Kleinian.LengthDistortion.isDilatationLimit_charts`: the approximation.
* `Kleinian.LengthDistortion.abs_log_multiplier_le_of_charts`: the lemma of Wolpert.
-/

open Complex Filter MeasureTheory Metric Set Topology
open StableMappingClass.Moduli Kleinian.Uniformisation MeasurableRiemann
open scoped ComplexConjugate ContDiff

noncomputable section

namespace Kleinian.LengthDistortion

variable {k : ℝ} {F : ℂ ≃ₜ ℂ} {h p : ℂ → ℂ} {V V' : Set ℂ}

/-- A normalised quasiconformal map seen through a univalent chart before it and a univalent
map onto the half-plane after it is a limit of maps of its dilatation. -/
theorem isDilatationLimit_charts (h₀ : 0 ≤ k) (h₁ : k < 1) (hF : IsNormalisedQC k F)
    (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) (hinj : InjOn h {z : ℂ | 0 < z.im})
    (hmh : MapsTo h {z : ℂ | 0 < z.im} V) (hV' : IsOpen V') (hp : DifferentiableOn ℂ p V')
    (hpinj : InjOn p V') (hpm : MapsTo p V' {z : ℂ | 0 < z.im}) (hFV : MapsTo F V V') :
    IsDilatationLimit k (p ∘ F ∘ h) {z : ℂ | 0 < z.im} := by
  intro K hKH hK ε hε
  set H : Set ℂ := {z | 0 < z.im}
  have hH : IsOpen H := isOpen_lt continuous_const continuous_im
  have hhK : IsCompact (h '' K) := hK.image_of_continuousOn (hh.continuousOn.mono hKH)
  have hW : IsCompact (F '' (h '' K)) := hhK.image F.continuous
  have hWV : F '' (h '' K) ⊆ V' := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact hFV (hmh (hKH hz))
  obtain ⟨ρ, hρ, hρV⟩ := hW.exists_cthickening_subset_open hV' hWV
  obtain ⟨ε', hε', hε''⟩ := Metric.mem_uniformity_dist.1
    (hW.uniformContinuousAt_of_continuousAt p
      (fun z hz => hp.continuousOn.continuousAt (hV'.mem_nhds (hWV hz)))
      (Metric.dist_mem_uniformity hε))
  obtain ⟨R, hR⟩ := hhK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨μ, q, hμm, hμb, hq⟩ := hF.exists_coefficient
  obtain ⟨m, e, he, hes, hebel, henear, -⟩ :=
    exists_smooth_near h₀ h₁ hμm hμb hF.map_zero hF.map_one hq R (lt_min hρ (half_pos hε'))
  have hclose : ∀ z ∈ K, dist (e (h z)) (F (h z)) ≤ min ρ (ε' / 2) := fun z hz => by
    rw [dist_eq_norm]
    exact (henear _ (mem_closedBall_zero_iff.1 (hR (mem_image_of_mem h hz)))).1
  set U := H ∩ h ⁻¹' (e ⁻¹' V')
  have hU : IsOpen U := hh.continuousOn.isOpen_inter_preimage hH (hV'.preimage e.continuous)
  have he' : IsDilatationOn (mollifyCutoff m μ) e univ := by
    refine ⟨(hes.of_le (by simp)).contDiffOn, fun z _ => ?_, fun z _ => hebel z⟩
    rw [hebel z, map_mul]
    refine mul_lt_of_lt_one_left (normSq_pos.2 (he.wirtinger_ne_zero z)) ?_
    rw [normSq_eq_norm_sq, sq_lt_one_iff₀ (norm_nonneg _)]
    exact (norm_mollifyCutoff_le hμb m z).trans_lt h₁
  have hh' : ∀ z ∈ U, deriv h z ≠ 0 := fun z hz => deriv_ne_zero_of_injOn hH hh hinj hz.1
  refine ⟨p ∘ (e ∘ h), U, fun z => mollifyCutoff m μ (h z) * conj (deriv h z) / deriv h z, hU,
    fun z hz => ⟨hKH hz, ?_⟩, inter_subset_left, ?_, fun z hz => ?_, fun x hx y hy hxy => ?_,
    fun z hz => hpm hz.2, fun z hz => ?_⟩
  · exact hρV (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem F (mem_image_of_mem h hz))
      ((hclose z hz).trans (min_le_left _ _)))
  · exact (he'.comp_right isOpen_univ hU (hh.mono inter_subset_left) hh' (mapsTo_univ _ _)
      fun z hz => by field_simp [hh' z hz]).comp_left hU hV' hp
        (fun w hw => deriv_ne_zero_of_injOn hV' hp hpinj hw) fun z hz => hz.2
  · rw [norm_div, norm_mul, RCLike.norm_conj, mul_div_assoc,
      div_self (norm_ne_zero_iff.2 (hh' z hz)), mul_one]
    exact norm_mollifyCutoff_le hμb m _
  · exact hinj hx.1 hy.1 (e.injective (hpinj hx.2 hy.2 hxy))
  · rw [dist_comm]
    refine hε'' (a := F (h z)) (b := e (h z)) ?_ (mem_image_of_mem F (mem_image_of_mem h hz))
    rw [dist_comm]
    exact (hclose z hz).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε'))

/-- **Lengths under a quasiconformal map.**  If seen in charts a normalised quasiconformal map
carries the dilation by `a` to that by `b` then `|log b| ≤ (1 + k) / (1 - k) * |log a|`. -/
theorem abs_log_multiplier_le_of_charts (h₀ : 0 ≤ k) (h₁ : k < 1) (hF : IsNormalisedQC k F)
    (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) (hinj : InjOn h {z : ℂ | 0 < z.im})
    (hmh : MapsTo h {z : ℂ | 0 < z.im} V) (hV' : IsOpen V') (hp : DifferentiableOn ℂ p V')
    (hpinj : InjOn p V') (hpm : MapsTo p V' {z : ℂ | 0 < z.im}) (hFV : MapsTo F V V') {a b : ℝ}
    (ha : 0 < a) (ha1 : a ≠ 1) (hconj : ∀ z : ℂ, 0 < z.im → p (F (h (a * z))) = b * p (F (h z))) :
    |Real.log b| ≤ (1 + k) / (1 - k) * |Real.log a| :=
  abs_log_multiplier_le h₀ h₁ (isDilatationLimit_charts h₀ h₁ hF hh hinj hmh hV' hp hpinj hpm hFV)
    (hp.continuousOn.comp (F.continuous.comp_continuousOn hh.continuousOn) (hFV.comp hmh))
    (hpm.comp (hFV.comp hmh)) (hpinj.comp (F.injective.comp_injOn hinj) (hFV.comp hmh)) ha ha1
    hconj

end Kleinian.LengthDistortion
