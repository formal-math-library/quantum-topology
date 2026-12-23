/-
Diagrams of knots in the three-sphere are valid.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Chain
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.SpannedDiagram
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.ValidDiagram

/-!
# Diagrams of knots are valid

A doubly pointed diagram of a knot in the three-sphere is rigid, and its circles span because the
sphere is simply connected.

## Main results

* `FloerAnalysis.MinusLaws.isValid_of_isDoublyPointedDiagramOf`.
-/

open Set
open scoped Manifold ContDiff
open Metric (sphere)

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusLaws

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- Diagrams of knots are valid. -/
theorem isValid_of_isDoublyPointedDiagramOf {P : DoublyPointed}
    {K : Knot.Link (𝓡 3) ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsDoublyPointedDiagramOf P K) : P.IsValid := by
  have : SimplyConnectedSpace ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : Nonempty (Fin P.D.k) := ⟨P.m⟩
  refine ⟨?_, PointedDiagram.IsDiagramOf.isSpanned (o := Manifold.sphereOrientation 3) ?_⟩
  · have hR := Diag.isRigid_of_isKnotDiagramOf_sphere K P.D _ h
    have he : (Set.finite_range fun _ : Fin P.D.k => P.z).toFinset = {P.z} := by
      ext
      simp
    rwa [he] at hR
  · obtain ⟨H₁, H₂, ι, hc, -⟩ := h
    exact ⟨H₁, H₂, ι, hc⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusLaws
