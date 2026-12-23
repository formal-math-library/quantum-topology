/-
Systems of orientations on an extension of a manifold.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.SplitFrame
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Frames
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedPair
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedSigns

/-!
# Orientations of an extension

Two framed subsets of a manifold are framed in every extension of it.  So a tamed path of structures
on the extension has a system of orientations, and this restricts to the manifold.

## Main results

* `Manifold.IsChartExtension.isTangentFrame`: frames in the extension.
* `Manifold.IsChartExtension.exists_framedTori`: a framed pair in the extension.
* `Manifold.IsChartExtension.exists_isRestriction`: the two systems of orientations.
-/

open Set HeegaardFloer FloerAnalysis.Orientation FarFloer.Signs Function SeidelSmith
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.IsChartExtension

variable {d : ℕ} {Z X : Type} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : C(Z, X)} (hj : IsChartExtension (Fin d → ℂ) j)
include hj

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The charts are the same in the extension. -/
theorem extChartAt_apply {z z' : Z} (hz : z' ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    extChartAt 𝓘(ℝ, Fin d → ℂ) (j z) (j z') = extChartAt 𝓘(ℝ, Fin d → ℂ) z z' :=
  hj.chartAt_apply z z' (extChartAt_source 𝓘(ℝ, Fin d → ℂ) z ▸ hz)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] in
/-- The derivatives of the charts are the same in the extension. -/
theorem chartDeriv_apply {z z' : Z} (hz : z' ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    chartDeriv (d := d) (j z) (j z') = chartDeriv z z' := by
  have h1 : j z' ∈ (chartAt (Fin d → ℂ) (j z)).source := by
    rw [hj.source_eq]
    exact mem_image_of_mem j (extChartAt_source 𝓘(ℝ, Fin d → ℂ) z ▸ hz)
  refine (hj.mfderiv_comp (mdifferentiableAt_extChartAt h1)).symm.trans
    (Filter.EventuallyEq.mfderiv_eq ?_)
  filter_upwards [(isOpen_extChartAt_source z).mem_nhds hz] with w hw
  exact hj.extChartAt_apply hw

/-- **A frame along a subset is one in the extension.** -/
theorem isTangentFrame {A : Set Z} {a : Z → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (ha : IsTangentFrame A a) : IsTangentFrame (j '' A) (extend j a 0) := by
  have he z : extend j a 0 (j z) = a z := hj.isOpenEmbedding.injective.extend_apply a 0 z
  refine ⟨?_, ?_, ?_⟩ <;> rintro _ ⟨z, hz, rfl⟩
  · exact he z ▸ ha.bijective z hz
  · rw [he, hj.tangentVectors_image]
    exact ha.image z hz
  · obtain ⟨O, hO, hzO, hOs, f, hf, hfa⟩ := ha.extendsLocally z hz
    refine ⟨j '' O, hj.isOpenEmbedding.isOpenMap O hO, mem_image_of_mem j hzO, ?_, f, ?_, ?_⟩
    · rw [extChartAt_source, hj.source_eq, ← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]
      exact image_mono hOs
    · rwa [image_image, image_congr fun w hw => hj.extChartAt_apply (hOs hw)]
    · rw [← image_inter hj.isOpenEmbedding.injective]
      rintro _ ⟨w, hw, rfl⟩
      rw [he, hj.chartDeriv_apply (hOs hw.2), hj.extChartAt_apply (hOs hw.2)]
      exact hfa w hw

variable {Aα Aβ : Set Z} {F : FramedTori (d := d) Aα Aβ} (hF : F.ExtendsLocally)
include hF

/-- **A framed pair is framed in the extension.** -/
theorem exists_framedTori : ∃ F' : FramedTori (d := d) (j '' Aα) (j '' Aβ), F'.ExtendsLocally := by
  have he {P : Type} [Zero P] (f : Z → P) z : extend j f 0 (j z) = f z :=
    hj.isOpenEmbedding.injective.extend_apply f 0 z
  have ha := hj.isTangentFrame ⟨F.bijective_α, F.image_α, hF.1⟩
  have hb := hj.isTangentFrame ⟨F.bijective_β, F.image_β, hF.2⟩
  refine ⟨{
    frameα := extend j F.frameα 0
    frameβ := extend j F.frameβ 0
    angle := extend j F.angle 0
    bijective_α := ha.bijective
    bijective_β := hb.bijective
    image_α := ha.image
    image_β := hb.image
    smooth_α := fun _ _ => contMDiffOn_frame_of_extendsLocallyAlong ha.extendsLocally
    smooth_β := fun _ _ => contMDiffOn_frame_of_extendsLocallyAlong hb.extendsLocally
    isGeneric := ?_
    rotation := ?_ }, ha.extendsLocally, hb.extendsLocally⟩ <;>
    rw [← image_inter hj.isOpenEmbedding.injective] <;> rintro _ ⟨z, hz, rfl⟩
  · exact (he F.angle z).symm ▸ F.isGeneric z hz
  · intro v
    rw [he, he, he]
    exact F.rotation z hz v

/-- **A system of orientations on the extension** for the tamed paths of structures, and its
restriction to the manifold. -/
theorem exists_isRestriction [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ : Set X}
    (hα : j '' Aα = Tα) (hβ : j '' Aβ = Tβ) {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IntertwinesPaths j K J)
    (ht : IsTamedPath Tα Tβ J) :
    ∃ (o : CoherentOrientation {J | IsTamedPath Tα Tβ J} Tα Tβ)
      (o' : CoherentOrientation {K} Aα Aβ), (hj.isCrossedSection hJ hα hβ).IsRestriction o o' := by
  obtain ⟨F', hF'⟩ := hj.exists_framedTori hF
  obtain ⟨o⟩ := nonempty_coherentOrientation hF' (P := {J | IsTamedPath (j '' Aα) (j '' Aβ) J})
    fun _ => id
  subst hα hβ
  exact ⟨o, (hj.isCrossedSection hJ rfl rfl).exists_isRestriction ht ht.1 o⟩

end Manifold.IsChartExtension
