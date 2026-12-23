/-
Lemmas only: a reference diagram of the knot that a link becomes in a connected sum.
-/
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.ArcPlaced
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.TubeFiltered
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.ArcPlacedReference

/-!
# A reference diagram of the knot of a link

A diagram of a link in the three-sphere with one pair of basepoints on every component becomes a
diagram of the knot `κ(L)` when tubes join its basepoints.  It is admissible and filtered, and moves
lead from it to all admissible diagrams of `κ(L)`.

## Main results

* `FurtherNotions.LinkKnotFloer.exists_isReference_of_isKnotification`.
-/

open Set Metric FloerAnalysis FloerAnalysis.Link FurtherNotions.KnotFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LinkKnotFloer

variable {l : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
  {P : LinkPointed l}

/-- **A reference diagram of the knot of a link.** -/
theorem exists_isReference_of_isKnotification
    (hP : P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id) (hA : P.D.IsAdmissible)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
    (h : IsKnotification o K (Manifold.sphereOrientation 3) L) :
    ∃ (_ : CompactSpace Y) (_ : ConnectedSpace Y) (E : PointedDiagram) (p : E.Surface), E.k = 1 ∧
      IsTubedChain ⟨P.D, range P.z⟩ ⟨E, {p}⟩ ∧ IsReference o K E p ∧
        p ∈ offCurves (range ∘ E.lower) (range ∘ E.upper) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.connectedSpace_sphere 3
  obtain ⟨hc, E, y, V, e, hconn, hk, hE, harc⟩ := h.exists_isArcPlaced hP
  obtain ⟨p, rfl, hF⟩ := hE.exists_singleton_isFiltered hP hA hk
  exact ⟨hc, hconn, E, p, hk, hE, isReference_of_isArcPlaced harc hk hF, harc.notMem_circles rfl⟩

end FurtherNotions.LinkKnotFloer

end
