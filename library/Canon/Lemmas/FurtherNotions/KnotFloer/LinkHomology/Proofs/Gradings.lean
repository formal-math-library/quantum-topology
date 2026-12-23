/-
Lemmas only: gradings of a pointed diagram as gradings of a diagram with two basepoints.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.TubeGrading

/-!
# Gradings of a diagram with two basepoints

A diagram with analytic data and a second basepoint is admissible if this point filters its hat
complex.  Its gradings as a pointed diagram are those of a diagram of a knot.

## Main results

* `FurtherNotions.KnotFloer.isAdmissible_of_isFiltered`
* `FurtherNotions.KnotFloer.isRelativeGrading_of_isBigraded`
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  {hd : 0 < D.genus + 1 - 1} {z : D.Surface} {M A : D.Generator → ℤ}

/-- A diagram whose second basepoint filters the hat complex is admissible. -/
theorem isAdmissible_of_isFiltered (hF : BP.IsFiltered ⟨AnalyticBridge.pointed D hd, {z}⟩) :
    D.IsAdmissible := by
  have h : (AnalyticBridge.pointed D hd).IsAdmissible := hF.1
  rwa [PointedDiagram.isAdmissible_ofComplex_iff, range_const] at h

/-- Gradings of the pointed diagram are gradings of the diagram with two basepoints. -/
theorem isRelativeGrading_of_isBigraded
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (h : IsBigraded (AnalyticBridge.pointed D hd) {z} M A) :
    IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint z M A := by
  have hw : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (AnalyticBridge.pointed D hd).w_notMem (0 : Fin 1)
  refine ⟨fun x y φ μ n hμ hn => ?_, fun x y φ m n hm hn => ?_⟩
  · obtain ⟨P, hP⟩ := exists_isDomain φ
    have := (h.eq_sub x y φ μ P hμ hP).1
    rw [(hP _ hw n).1 hn]
    simpa using this
  · obtain ⟨P, hP⟩ := exists_isDomain φ
    obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex (D := AnalyticBridge.pointed D hd) φ
    have := (h.eq_sub x y φ μ P hμ hP).2
    rw [(hP _ hw m).1 hm, (hP _ hz n).1 hn]
    simpa using this

end FurtherNotions.KnotFloer

end
