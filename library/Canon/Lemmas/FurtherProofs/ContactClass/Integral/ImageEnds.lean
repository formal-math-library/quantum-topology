/-
Lemmas only: the ends of the image of a representative under a smooth map.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.BorderImages

/-!
# The ends of an image

Let one representative be at the border the image of another under a map that is smooth at an end of
the latter.  Then the limit of its frame there, in the charts at the ends, is on the coordinates of
the first frame the image of the limit of that frame under the derivative of the map.

## Main results

* `FurtherProofs.ContactClass.endLimit_frame_image`: the limits of the frames.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence (extendCoord tendsto_of_endLimit)
open Supplements.ContactIndependence

noncomputable section

namespace FurtherProofs.ContactClass

variable {d d' : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace Y] [ChartedSpace (Fin d' → ℂ) Y]
  [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ Y] {Φ : X → Y} {z : X}

/-- A map read in charts. -/
theorem exists_chart_reading (hΦ : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) ∞ Φ z) :
    ∃ Ψ : (Fin d → ℂ) → (Fin d' → ℂ), ContDiffAt ℝ ∞ Ψ (extChartAt 𝓘(ℝ, Fin d → ℂ) z z) ∧
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) Φ z : (Fin d → ℂ) →L[ℝ] (Fin d' → ℂ)) =
        fderiv ℝ Ψ (extChartAt 𝓘(ℝ, Fin d → ℂ) z z) ∧
      ∀ᶠ q in 𝓝 z, ∀ v : Fin d → ℂ, chartDeriv (Φ z) (Φ q)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) Φ q v : Fin d' → ℂ) =
        fderiv ℝ Ψ (extChartAt 𝓘(ℝ, Fin d → ℂ) z q) (chartDeriv z q v) := by
  set ez := extChartAt 𝓘(ℝ, Fin d → ℂ) z with hez
  set ez' := extChartAt 𝓘(ℝ, Fin d' → ℂ) (Φ z) with hez'
  have hΨ : ContDiffAt ℝ ∞ (ez' ∘ Φ ∘ ez.symm) (ez z) := by
    have h := (contMDiffAt_iff.1 hΦ).2
    rwa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
  refine ⟨ez' ∘ Φ ∘ ez.symm, hΨ, ?_, ?_⟩
  · have h : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) Φ z :=
      hΦ.mdifferentiableAt (by simp)
    refine h.mfderiv.trans ?_
    show fderivWithin ℝ (ez' ∘ Φ ∘ ez.symm) (range id) (ez z) = _
    rw [range_id, fderivWithin_univ]
  · have hev : ∀ᶠ q in 𝓝 z, ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) 1 Φ q :=
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hΦ.of_le (by simp))
    have hΨev : ∀ᶠ q in 𝓝 z, ContDiffAt ℝ 1 (ez' ∘ Φ ∘ ez.symm) (ez q) :=
      (continuousAt_extChartAt z).eventually ((hΨ.of_le (by simp)).eventually (by simp))
    filter_upwards [hev, hΨev, extChartAt_source_mem_nhds (I := 𝓘(ℝ, Fin d → ℂ)) z,
      hΦ.continuousAt.eventually_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ, Fin d' → ℂ)) (Φ z))]
      with q hq hq' hqs hqs' v
    have hd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) Φ q :=
      hq.mdifferentiableAt (by simp)
    have hde : MDifferentiableAt 𝓘(ℝ, Fin d' → ℂ) 𝓘(ℝ, Fin d' → ℂ) ez' (Φ q) :=
      mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℝ, Fin d' → ℂ)])
    have hdz : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ez q :=
      mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)])
    have hdΨ : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) (ez' ∘ Φ ∘ ez.symm) (ez q) :=
      (hq'.differentiableAt (by simp)).mdifferentiableAt
    have e1 := mfderiv_comp q hde hd
    have e2 := mfderiv_comp q hdΨ hdz
    have e3 : (ez' ∘ Φ : X → Fin d' → ℂ) =ᶠ[𝓝 q] (ez' ∘ Φ ∘ ez.symm) ∘ ez := by
      filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) z).mem_nhds hqs] with u hu
      exact congrArg (fun w => ez' (Φ w)) (ez.left_inv hu).symm
    rw [e3.mfderiv_eq, e2, mfderiv_eq_fderiv] at e1
    exact (DFunLike.congr_fun e1 v).symm

variable {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X}
  {r' : StripRep d' Y} {κ : Fin d ↪ Fin d'} {σ : ℤˣ}

/-- **The ends of an image.** The limit of the frame of an image at an end is on the coordinates of
the first frame the image of its limit. -/
theorem endLimit_frame_image (hr : r.IsOver φ) (he : r.HasEnd z σ)
    (hΦ : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) ∞ Φ z) (himg : IsBorderImage Φ κ r r')
    {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {l' : ℝ → (Fin d' → ℂ) →L[ℝ] (Fin d' → ℂ)}
    (hl : EndLimit (r.frameInChart z) l σ) (hl' : EndLimit (r'.frameInChart (Φ z)) l' σ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (v : Fin d → ℂ) :
    l' s (extendCoord κ v) =
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) Φ z (l s v) : Fin d' → ℂ) := by
  obtain ⟨Ψ, hΨ, hΨz, hev⟩ := exists_chart_reading hΦ
  obtain ⟨-, -, -, -, hm, -⟩ := exists_rep_end hr he
  have h1 := tendsto_of_endLimit hm hs
  have hc : ContinuousAt (fderiv ℝ Ψ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z z) :=
    (hΨ.fderiv_right (m := ∞) le_rfl).continuousAt
  have hL : Tendsto (fun t : ℝ => fderiv ℝ Ψ (extChartAt 𝓘(ℝ, Fin d → ℂ) z
      (r.map (s, ((σ : ℤ) : ℝ) * t)))) atTop (𝓝 (fderiv ℝ Ψ (extChartAt 𝓘(ℝ, Fin d → ℂ) z z))) :=
    hc.tendsto.comp h1
  have hw : Tendsto (fun t : ℝ => r.frameInChart z (s, ((σ : ℤ) : ℝ) * t) v) atTop (𝓝 (l s v)) :=
    ((continuous_eval_const v).tendsto (l s)).comp (tendsto_of_endLimit hl hs)
  have h3 := ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Fin d → ℂ)
    (F := Fin d' → ℂ)).continuous.tendsto (fderiv ℝ Ψ (extChartAt 𝓘(ℝ, Fin d → ℂ) z z), l s v)).comp
      (hL.prodMk_nhds hw)
  have h4 : Tendsto (fun t : ℝ => r'.frameInChart (Φ z) (s, ((σ : ℤ) : ℝ) * t) (extendCoord κ v))
      atTop (𝓝 (l' s (extendCoord κ v))) :=
    ((continuous_eval_const (extendCoord κ v)).tendsto (l' s)).comp (tendsto_of_endLimit hl' hs)
  refine (tendsto_nhds_unique h4 (h3.congr' ?_)).trans (DFunLike.congr_fun hΨz (l s v)).symm
  filter_upwards [(tendsto_map_end hr he hs).eventually hev, himg.2 s hs σ] with t ht hi
  obtain ⟨hmap, hframe⟩ := hi
  show fderiv ℝ Ψ (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map (s, ((σ : ℤ) : ℝ) * t)))
      (chartDeriv z (r.map (s, ((σ : ℤ) : ℝ) * t)) (r.frame (s, ((σ : ℤ) : ℝ) * t) v)) =
    chartDeriv (Φ z) (r'.map (s, ((σ : ℤ) : ℝ) * t))
      (r'.frame (s, ((σ : ℤ) : ℝ) * t) (extendCoord κ v))
  rw [hmap, hframe v]
  exact (ht _).symm

end FurtherProofs.ContactClass
end
