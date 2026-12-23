/-
Null-homotopic simple closed curves bound smooth discs.
-/
import Canon.Lemmas.FurtherProofs.CurveIsotopy.Proofs.CappedDisc

/-!
# Null-homotopic curves

A null-homotopic simple closed curve of a surface without boundary, compact or not, is the unit
circle in smooth plane coordinates.

## Main results

* `FurtherProofs.CurveIsotopy.exists_planeChart_of_null`
-/

noncomputable section

open Set Function Metric Topology Surface Canon
open scoped Manifold ContDiff Real

namespace FurtherProofs.CurveIsotopy

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

/-- A null-homotopic simple closed curve is the unit circle in smooth plane coordinates. -/
theorem exists_planeChart_of_null {c : SimpleClosedCurve (𝓡 2) F} {z : F}
    (h : LoopHomotopic c.toFun fun _ => z) :
    ∃ Ψ : OpenPartialHomeomorph ℂ F, closedBall 0 1 ⊆ Ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ Ψ Ψ.source ∧ ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ Ψ.symm Ψ.target ∧
      Ψ '' sphere 0 1 = c.range := by
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_null hasPlaneCharts_of_chartedSpace_euclidean
    c.injective_mod h
  have hcont := continuousOn_iff_continuous_domRestrict.1 hG.continuousOn
  obtain ⟨Ψ, h1, h2, h3, -, h4, -⟩ := Skein.RogerYang.Disc.exists_planeChart
    (d := ⟨(closedBall (0 : ℂ) 1).domRestrict G, hcont⟩)
    (hcont.isClosedEmbedding hG.injOn.injective).isEmbedding c.contMDiff_toFun c.periodic
    c.injective_mod c.immersion (by
      rw [← hGs]
      ext p
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, mem_sphere_zero_iff_norm.2 hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, sphere_subset_closedBall hw⟩, mem_sphere_zero_iff_norm.1 hw, rfl⟩)
  exact ⟨Ψ, h1, h2, h3, h4⟩

end FurtherProofs.CurveIsotopy
