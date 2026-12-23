/-
Holomorphic discs are smooth with exponential ends and, for a generic path, cut out transversally.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerTheory.GenusOneExample.Transverse
import Canon.Lemmas.FloerAnalysis.GLUA.DiscChartExists
import Canon.Lemmas.FloerAnalysis.REG.DiscAssembly
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram
import Canon.Lemmas.FloerAnalysis.TR.DiagramDensity
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.RegularityOpenDiagram
import Canon.Lemmas.FloerAnalysis.TR.Transversality

/-!
# Transversality at a generic path

Every holomorphic disc between two generators is smooth up to the boundary with exponential ends:
charts straighten the torus of an edge, and both tori at an end.  So it is a section of a chart
family, and for a generic path of the analytic data of a pointed diagram the moduli space of every
class of discs is cut out transversally.

## Main results

* `FurtherNotions.GenericPaths.hasSmoothDiscs`: smoothness and decay.
* `FurtherNotions.GenericPaths.holdsForGenericPath_isTransverse`: generic transversality.
-/

open Complex Set Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherNotions.GenericPaths

variable {D : PointedDiagram} (A : AnalyticData D)

/-- **Every disc between two generators is smooth** up to the boundary and has exponential
ends. -/
theorem hasSmoothDiscs : TR.HasSmoothDiscs A := fun x y J u ⟨hw, hol⟩ => by
  refine ⟨StripDisc.isSmoothUpToBoundary_of_stripForm
    (StripChart.contMDiffOn_closedStrip hol ?_), ?_⟩
  · rintro c (rfl | rfl) t
    · have hmem := StripDisc.stripForm_mem_of_zero hw t
      obtain ⟨G, hG⟩ := TorusChart.exists_straightening_upper A.toNearlySymmetricData J.2 hmem
      exact StripChart.contMDiffWithinAt_edge J.2.1 hol hG (c := 0) (ε := 1) (Or.inl ⟨rfl, rfl⟩)
        (StripDisc.stripForm_mem_of_zero hw)
        ⟨mem_extChartAt_source _, by rw [mem_preimage, ← hG.apply_zero]; exact G.map_source hG.mem⟩
    · have hmem := StripDisc.stripForm_mem_of_one hw t
      obtain ⟨G, hG⟩ := TorusChart.exists_straightening_lower A.toNearlySymmetricData J.2 hmem
      exact StripChart.contMDiffWithinAt_edge J.2.1 hol hG (c := 1) (ε := -1) (Or.inr ⟨rfl, rfl⟩)
        (StripDisc.stripForm_mem_of_one hw)
        ⟨mem_extChartAt_source _, by rw [mem_preimage, ← hG.apply_zero]; exact G.map_source hG.mem⟩
  · have hend : ∀ (z : D.Generator) (τ : ℝ), τ * τ = 1 →
        (∀ U ∈ 𝓝 z.1, ∃ R, MapsTo (fun p => stripForm u (p.1, τ * p.2)) (halfStrip R) U) →
        ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ) (fun p => stripForm u (p.1, τ * p.2)) z.1 := by
      intro z τ hτ hlim
      obtain ⟨G, form, κ, hGa, hGb, hself, hfa, hfb, hκ, htame⟩ :=
        TorusChart.exists_straightening_generator A.toNearlySymmetricData J.2 z
      refine StripChart.convergesExponentially_end J.2.1 hol hGb hGa ?_ (fun v w => ?_) hfb hfa hκ
        htame hτ (StripDisc.stripForm_mem_of_zero hw) (StripDisc.stripForm_mem_of_one hw) hlim
      · rw [Submodule.disjoint_def]
        intro v hre him
        funext k
        exact Complex.ext (TorusChart.coordRe_eq_zero_iff.1 hre k)
          (TorusChart.coordIm_eq_zero_iff.1 him k)
      · have h := hself (v + w)
        simp only [map_add, add_apply, hself v, hself w] at h
        linarith
    refine ⟨?_, ?_⟩
    · have h := hend x (-1) (by norm_num) fun U hU => by
        simpa using StripDisc.exists_mapsTo_halfStrip_bot hw hU
      simpa using h
    · have h := hend y 1 (by norm_num) fun U hU => by
        simpa using StripDisc.exists_mapsTo_halfStrip_top hw hU
      simpa using h

/-- **Generic transversality.**  For a generic path of analytic data the moduli space of every
class of discs is cut out transversally. -/
theorem holdsForGenericPath_isTransverse :
    A.HoldsForGenericPath (FloerAnalysis.GenericPaths.IsTransverse SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hs := hasSmoothDiscs A
  have hindex := TR.hasDiscIndex_of_smooth hp hp' hs
  exact TR.holdsForGenericPath_isRegularDisc hs (TR.hasOpenRegularity hp hp' hindex hs)
    (TR.hasNullSingularDirections hp hp' (fun J x y u hu => GLUA.exists_sectionChart_diagram A 4 J x
      y hu.1 (hs x y J u hu).1 (hs x y J u hu).2) hindex hs)
    fun J hreg => FloerTheory.GenusOneExample.isTransverse_of_smoothDiscs hs hp hp' J hreg

end FurtherNotions.GenericPaths
