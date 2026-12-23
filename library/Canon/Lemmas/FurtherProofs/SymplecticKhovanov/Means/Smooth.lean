/-
The mean along a map of the strip is smooth in the section of a chart family.
-/
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Condition
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Smooth.Basic

/-!
# Smoothness of means

The mean of a smooth function over a compact set, along a map of this set, is a smooth function of
the map (`SeidelSmith.contDiffOn_integral`).  So the mean of conditions on a map of the strip is
smooth in the sections of a chart family, and its derivative is the mean of the derivatives.

## Main results

* `SeidelSmith.MeanCondition.contDiffOn_value`: smoothness in the section.
-/

open Set Metric MeasureTheory HeegaardFloer FloerAnalysis Filter
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)
open scoped Manifold ContDiff ENNReal BoundedContinuousFunction Topology

noncomputable section

namespace SeidelSmith

namespace MeanCondition

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  (h : MeanCondition d X k) {Tα Tβ : Set X} {x y : X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Almost every point for the measure lies in the part of the strip. -/
theorem ae_mem_support : ∀ᵐ q ∂h.weight, q ∈ h.support :=
  mem_ae_iff.2 h.weight_compl_support

/-- The derivative of the mean depends only on the map and the field on the part of the strip. -/
theorem slope_congr {u u' : ℝ × ℝ → X} {w w' : ℝ × ℝ → Fin d → ℂ}
    (hu : ∀ q ∈ h.support, u q = u' q) (hw : ∀ q ∈ h.support, w q = w' q) :
    h.slope u w = h.slope u' w' :=
  integral_congr_ae (h.ae_mem_support.mono fun q hq => by
    simp only [hu q hq, hw q hq])

/-- The mean depends only on the map on the part of the strip. -/
theorem value_congr {u u' : ℝ × ℝ → X} (hu : ∀ q ∈ h.support, u q = u' q) :
    h.value u = h.value u' :=
  integral_congr_ae (h.ae_mem_support.mono fun q hq => by
    simp only [hu q hq])

/-- The part of the strip of a condition lies in the strip. -/
theorem support_subset_strip : h.support ⊆ HeegaardFloer.strip := fun _ hq =>
  ⟨⟨(h.support_subset hq).1.1.le, (h.support_subset hq).1.2.le⟩, trivial⟩

/-- **The mean at the sections** of a chart family is smooth, and its derivative is the derivative
of the mean along the field. -/
theorem contDiffOn_value (hp : 2 < p) (hp' : p ≠ ⊤) {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
    {ρ R : ℝ} (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) :
    let D := {η : StripSections d p | ∀ q ∈ h.support, (q, CR.rep η q) ∈ V ∧
      (q, Φ (q, CR.rep η q)) ∈ h.source}
    IsOpen D ∧
      ContDiffOn ℝ ∞ (fun η : StripSections d p => h.value fun q => Φ (q, CR.rep η q)) D ∧
      ∀ η ∈ D, ∀ ζ, fderiv ℝ (fun η : StripSections d p => h.value fun q => Φ (q, CR.rep η q)) η ζ =
        h.slope (fun q => Φ (q, CR.rep η q)) fun q =>
          GLUB.fibreDeriv Φ (q, CR.rep η q) (CR.rep ζ q) := by
  intro D
  have hG : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
      (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, Φ q)) V :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk hΦ.contMDiffOn
  have hO : IsOpen (V ∩ (fun q => (q.1, Φ q)) ⁻¹' h.source) :=
    hG.continuousOn.isOpen_inter_preimage hΦ.isOpen_source h.isOpen_source
  have hg : ContDiffOn ℝ ∞ (fun q => h.toFun (q.1, Φ q))
      (V ∩ (fun q => (q.1, Φ q)) ⁻¹' h.source) := contMDiffOn_iff_contDiffOn.1
    (h.contMDiffOn_toFun.comp (hG.mono inter_subset_left) fun q hq => hq.2)
  have : IsFiniteMeasure h.weight := ⟨h.weight_univ_lt_top⟩
  have hev : ∀ η : StripSections d p, ∀ q ∈ h.support, TR.stripEval hp hp' η q = CR.rep η q :=
    fun η q hq => by rw [TR.stripEval_apply, TR.stripClamp_of_mem (h.support_subset_strip hq)]
  obtain ⟨hD, hs, hd⟩ := contDiffOn_integral h.isCompact_support h.weight_compl_support
    h.continuous_coeff hO hg (TR.stripEval (d := d) hp hp')
  have hDeq : {η | ∀ q ∈ h.support, (q, TR.stripEval (d := d) hp hp' η q) ∈
      V ∩ (fun q => (q.1, Φ q)) ⁻¹' h.source} = D :=
    Set.ext fun η => forall₂_congr fun q hq => by rw [hev η q hq]; rfl
  have hval : (fun η => ∫ q, h.coeff q (h.toFun (q, Φ (q, TR.stripEval (d := d) hp hp' η q)))
      ∂h.weight) = fun η : StripSections d p => h.value fun q => Φ (q, CR.rep η q) :=
    funext fun η => integral_congr_ae (h.ae_mem_support.mono fun q hq => by simp only [hev η q hq])
  refine ⟨hDeq ▸ hD, by rwa [hval, hDeq] at hs, fun η hη ζ => ?_⟩
  rw [← hval]
  refine (hd η (hDeq.symm.subset hη) ζ).trans
    (integral_congr_ae (h.ae_mem_support.mono fun q hq => congrArg (h.coeff q) ?_))
  obtain ⟨hqV, hqS⟩ := hη q hq
  rw [hev η q hq, hev ζ q hq]
  have h1 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin h.card → ℝ) (fun x => h.toFun (q, x))
      (Φ (q, CR.rep η q)) :=
    ((h.contMDiffOn_toFun.contMDiffAt (h.isOpen_source.mem_nhds hqS)).comp _
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (q, CR.rep η q) :=
    (hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen_source.mem_nhds hqV)).mdifferentiableAt (by simp)
  have h3 : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) (fun e => (q, e))
      (CR.rep η q) (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) :=
    (hasFDerivAt_prodMk_right q (CR.rep η q)).hasMFDerivAt
  have h4 := HasMFDerivAt.comp (CR.rep η q) h1.hasMFDerivAt (h2.hasMFDerivAt.comp _ h3)
  exact DFunLike.congr_fun (mfderiv_eq_fderiv.symm.trans h4.mfderiv) (CR.rep ζ q)

end MeanCondition

end SeidelSmith
