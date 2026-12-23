/-
Doubly pointed diagrams of knots in the three-sphere: admissibility and the second basepoint.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.DiagramPeriodic
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.SphereKnotDiagram

/-!
# Doubly pointed diagrams of knots in the three-sphere

The three-sphere is a rational homology sphere and its knots are null-homologous, so every
diagram of a knot with one pair of basepoints is admissible and its second basepoint filters
the hat complex (Ozsváth and Szabó, Knot invariants, Section 2).

## Main results

* `FloerAnalysis.Grid.isAdmissible_of_isKnotDiagramOf_sphere`.
* `FloerAnalysis.Grid.vanishesOnPeriodic_of_isKnotDiagramOf_sphere`.
-/

open Set Metric AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram}
  {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {z : Fin D.k → D.Surface}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A diagram with one pair of basepoints of a knot in the three-sphere is admissible. -/
theorem isAdmissible_of_isKnotDiagramOf_sphere (hk : D.k = 1) (h : D.IsKnotDiagramOf o z K) :
    D.IsAdmissible := by
  obtain ⟨H₁, H₂, ι, hD, -⟩ := h
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact PointedDiagram.IsDiagramOf.isAdmissible_of_isRationalHomologySphere ⟨H₁, H₂, ι, hD⟩ hk
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
      haveI := Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
        (X := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
        ULift.moduleEquiv
      Finite.of_subsingleton⟩

/-- On a diagram with one pair of basepoints of a knot in the three-sphere every periodic domain
vanishes at the second basepoint. -/
theorem vanishesOnPeriodic_of_isKnotDiagramOf_sphere (hk : D.k = 1)
    (h : D.IsKnotDiagramOf o z K) : D.VanishesOnPeriodic (Set.finite_range z).toFinset := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact h.vanishesOnPeriodic_of_isNullHomologous hk
    (Diag.isNullHomologous_of_simplyConnectedSpace K) fun p hp => by simpa using hp

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid
