/-
Solutions of Beltrami equations conjugated by the complex conjugation.
-/
import Canon.Lemmas.MeasurableRiemannMapping.Closure

/-!
# Conjugated solutions

If `F` solves the Beltrami equation of `μ`, then `z ↦ conj (F (conj z))` solves that of
`z ↦ conj (μ (conj z))`.  So conjugation carries normalised quasiconformal maps to such maps.

## Main results

* `Kleinian.Deformation.hasWeakWirtinger_conj_conj`: the conjugated solution.
* `Kleinian.Deformation.isNormalisedQC_conj_conj`: the conjugated map is quasiconformal.
-/

noncomputable section

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff
open StableMappingClass.Moduli MeasurableRiemann

namespace Kleinian.Deformation

variable {k : ℝ} {f p q : ℂ → ℂ}

/-- Complex conjugation preserves the area. -/
theorem measurePreserving_conj : MeasurePreserving (conj : ℂ → ℂ) volume volume :=
  conjLIE.measurePreserving

/-- The derivatives of a function conjugated by complex conjugation. -/
theorem wirtinger_conj_conj {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ (conj z)) :
    wirtinger (fun w => conj (φ (conj w))) z = conj (wirtinger φ (conj z)) ∧
      wirtingerBar (fun w => conj (φ (conj w))) z = conj (wirtingerBar φ (conj z)) := by
  refine eq_wirtinger_of_fderiv_apply fun v => ?_
  have h : HasFDerivAt (fun w => conj (φ (conj w)))
      ((conjCLE : ℂ →L[ℝ] ℂ).comp ((fderiv ℝ φ (conj z)).comp (conjCLE : ℂ →L[ℝ] ℂ))) z :=
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z
      (hφ.hasFDerivAt.comp z (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt)
  rw [h.fderiv]
  simp [fderiv_apply_eq φ]

/-- **The conjugated solution.** -/
theorem hasWeakWirtinger_conj_conj (h : HasWeakWirtinger f p q) :
    HasWeakWirtinger (fun z => conj (f (conj z))) (fun z => conj (p (conj z)))
      (fun z => conj (q (conj z))) := by
  have hmem : ∀ g : ℂ → ℂ, (∀ K : Set ℂ, IsCompact K → MemLp g 2 (volume.restrict K)) →
      ∀ K : Set ℂ, IsCompact K → MemLp (fun z => conj (g (conj z))) 2 (volume.restrict K) :=
    fun g hg K hK => by
      have he := conjLIE.toHomeomorph.measurableEmbedding
      have hmp := measurePreserving_conj.restrict_preimage_emb he (conj '' K)
      rw [preimage_image_eq _ (starRingEnd ℂ).injective] at hmp
      exact ((hg _ (hK.image continuous_conj)).comp_measurePreserving hmp).star
  have hint : ∀ g φ : ℂ → ℂ, ∫ z, conj (g (conj z)) * φ z =
      conj (∫ z, g z * conj (φ (conj z))) := fun g φ => by
    rw [← integral_conj, ← measurePreserving_conj.integral_comp
      conjLIE.toHomeomorph.measurableEmbedding (fun z => conj (g z * conj (φ (conj z))))]
    simp only [map_mul, Complex.conj_conj]
  refine ⟨hmem p h.memLp_left, hmem q h.memLp_right, fun φ hφ hc => ?_, fun φ hφ hc => ?_⟩
  all_goals
    have hφ' : ContDiff ℝ (↑(⊤ : ℕ∞)) fun w => conj (φ (conj w)) :=
      conjCLE.contDiff.comp (hφ.comp conjCLE.contDiff)
    have hc' : HasCompactSupport fun w => conj (φ (conj w)) :=
      (hc.comp_homeomorph conjLIE.toHomeomorph).comp_left (map_zero conj)
    have hd := fun z => wirtinger_conj_conj (z := z) ((hφ.differentiable (by simp)) (conj z))
    rw [hint, hint]
  · rw [← map_neg, ← h.integral_left _ hφ' hc']
    simp only [(hd _).1]
  · rw [← map_neg, ← h.integral_right _ hφ' hc']
    simp only [(hd _).2]

/-- The map conjugated by complex conjugation has the same bound. -/
theorem isNormalisedQC_conj_conj {F : ℂ ≃ₜ ℂ} (h : IsNormalisedQC k F) :
    IsNormalisedQC k (conjLIE.toHomeomorph.trans (F.trans conjLIE.toHomeomorph)) := by
  obtain ⟨μ, p, hμ, hb, hp⟩ := h.exists_coefficient
  have hq := measurePreserving_conj.quasiMeasurePreserving
  refine ⟨by simp [h.map_zero], by simp [h.map_one], fun z => conj (μ (conj z)), _,
    continuous_conj.comp_aestronglyMeasurable (hμ.comp_quasiMeasurePreserving hq),
    (hq.ae hb).mono fun z hz => by rwa [norm_conj],
    (hasWeakWirtinger_conj_conj hp).congr (Filter.EventuallyEq.refl _ _)
      (ae_of_all _ fun z => map_mul conj _ _)⟩

end Kleinian.Deformation
