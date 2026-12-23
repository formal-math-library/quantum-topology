/-
Every diagram of a knot in the three-sphere is read at both of its basepoints.
-/
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.FormulaOfComparisons
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.KnotComplexInvariance
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereAxes
import Canon.Lemmas.FurtherNotions.GenericPaths.Membership
import Canon.Lemmas.FurtherNotions.KnotFloer.HeegaardFlip.Basic
import Canon.Lemmas.FurtherProofs.LightFloer.HeegaardFloer.SphereRationalHomology

/-!
# The two readings of a diagram of a knot

A diagram of a knot in the three-sphere has two basepoints, and a generic path of almost complex
structures is generic for both.  So the diagram is a vertex of the system of Heegaard diagrams at
either of them, and the complex of the knot has a flip equivalence.

## Main results

* `FurtherNotions.KnotFloer.HeegaardFlip.exists_isSecondReading`: the two readings of a diagram.
-/

open FloerAnalysis HeegaardFloer KnotFloer KnotFloer.SurgeryFormula
open Metric (sphere)
open scoped Manifold

namespace FurtherNotions.KnotFloer.HeegaardFlip

/-- **Every diagram of a knot is read at both of its basepoints.**  For every diagram of positive
genus of a knot in the three-sphere with its second basepoint among the marked points, and every
`Spin^c` structure, there are a path that is generic at both basepoints and a complex of the knot
for it, which has a flip equivalence. -/
theorem exists_isSecondReading
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D : AnalyticDiagram (Manifold.sphereOrientation 3)} {z : D.Surface} (hg : 0 < D.genus)
    (hK : IsSecondBasepoint K D z) (hz : z ∈ D.marked)
    (s : (sphereAt (D.inclusion D.basepoint)).SpinClass) :
    ∃ (J : D.StructurePath) (ha : D.IsAdmissibleFor .plus s) (hJ : J ∈ GenericPaths D)
      (m : FloerVertex { sphereAt (D.inclusion D.basepoint) with basepoint := D.inclusion z }
        .plus s) (C : KnotComplex D.Generator),
      IsSecondReading (X := sphereAt (D.inclusion D.basepoint)) m ⟨D, J, rfl, ha, hJ⟩ ∧
        IsKnotComplex K D z J C ∧ Nonempty (FlipEquivalence C) := by
  have hs := isRationalHomologySphere_of_homeomorph_sphere' (.refl _)
  have hD : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) D.genus 1 D.lowerBody
      D.upperBody (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion z) D.inclusion :=
    { D.isDiagram with
      isPointed := (SurgeryFormula.isKnotDiagram_of_isSecondBasepoint hK).isPointed.2 }
  let D' : AnalyticDiagram (Manifold.sphereOrientation 3) :=
    { D with basepoint := z, isDiagram := hD, basepoint_mem_marked := hz }
  obtain ⟨_, _, _, _, hmodel⟩ := exists_knotComplex_model K
  obtain ⟨J, hJ, hJ', ⟨C, hC⟩, hC'⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and (GenericPaths.holdsForGenericPath_mem D)
      (AnalyticDiagram.holdsForGenericPath_and
        (show D.HoldsForGenericPath fun J => J ∈ GenericPaths D' from
          GenericPaths.holdsForGenericPath_mem D') (hmodel K (.of_eq rfl) D z hg hK)))
  obtain ⟨-, -, hcol, hrow⟩ := hC' C hC
  exact ⟨J, RationalGrading.isAdmissibleFor hs D _ s, hJ,
    ⟨D', J, rfl, RationalGrading.isAdmissibleFor hs D' _ s, hJ'⟩, C, ⟨z, hD, hz, rfl⟩, hC,
    ⟨(hasFlipEquivalence hcol hrow).toFlipEquivalence⟩⟩

end FurtherNotions.KnotFloer.HeegaardFlip
