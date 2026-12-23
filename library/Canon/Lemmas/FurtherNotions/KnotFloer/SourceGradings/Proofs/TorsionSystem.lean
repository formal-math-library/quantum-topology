/-
Lemmas only: a system of orientations for which the hat homology in torsion structures is free.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Degree.Proofs.Grading
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.FreeSystem
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.TorsionGroups

/-!
# Free hat homology in torsion structures

An admissible diagram of the knot of a link has a system of orientations for which the hat homology
in every torsion `Spin^c` structure is free.

## Main results

* `FurtherNotions.KnotFloer.exists_orientations_free`: the system.
-/

open Set HeegaardFloer FloerAnalysis FloerTheory.AbsoluteGrading ComparisonTheorems.HatHomology
open FurtherNotions.LinkKnotFloer
open FloerAnalysis.AnalyticBridge (pointed)
open FarFloer.Signs (toBasedData toBasedDiagram)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.KnotFloer

variable {m : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {D : AnalyticDiagram o}
  {z : D.Surface}

/-- The generators of a torsion structure are a graded part. -/
theorem exists_gens_eq_spinGenerators {t : Manifold.VectorFieldClass (𝓡 3) Y}
    (ht : HasTorsionChernClass o t) (hd : 0 < D.genus + 1 - 1)
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hF : BP.IsFiltered ⟨pointed D hd, {z}⟩) :
    ∃ N : GradedPart (toBasedDiagram (pointed D hd)) {z}, N.gens = D.spinGenerators t := by
  obtain ⟨δ, hδ, -⟩ := exists_isMoveDegree
  rcases (D.spinGenerators t).eq_empty_or_nonempty with h₀ | ⟨x₀, hx₀⟩
  · exact (exists_gradedPart_spinGenerators hδ hd hz hF ht (r := 0) (r' := 0) fun x hx =>
      (h₀.le hx).elim).imp fun _ h => h.1
  · exact (exists_gradedPart_of_mem hδ hd hz hF ht hx₀).imp fun _ h => h.1

/-- **The system of orientations** of an admissible diagram of the knot of a link for which, for a
generic path, the hat homology in every torsion structure is free. -/
theorem exists_orientations_free (hK : IsKnotification o K (Manifold.sphereOrientation 3) L)
    (hd : 0 < D.genus + 1 - 1) (hA : D.IsAdmissible)
    (hD : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K) :
    ∃ or : D.Orientations, D.HoldsForGenericPath fun J => ∀ t, HasTorsionChernClass o t →
      Module.Free ℤ (D.integralHomology or J .hat (D.spinGenerators t)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hz := mem_offCurves_of_isKnotDiagram hD
  obtain ⟨or, hor⟩ := exists_orientations_free_group hK hd hA hD
  refine ⟨or, AnalyticDiagram.holdsForGenericPath_mono (AnalyticBridge.holdsForGenericPath_and_data
    hd hor (FarFloer.Based.NearlySymmetricData.HoldsForGenericPath.and_isPath
      (FurtherNotions.SuturedPaths.holdsForGenericPath_isHatRegular (hatData D hd) hp hp'))) ?_⟩
  rintro J ⟨hfree, hr, hJ⟩ t ht
  obtain ⟨N, hN⟩ := exists_gens_eq_spinGenerators ht hd hz
    (isFiltered_pointed hd hD hK (AnalyticBridge.isAdmissible_pointed D hd hA))
  exact hN ▸ (free_integralHomology_iff hd hA hp hp' or hJ hr
    (fun p hp => Finset.mem_singleton.1 hp ▸ hz) N).2 (hfree N)

end FurtherNotions.KnotFloer

end
