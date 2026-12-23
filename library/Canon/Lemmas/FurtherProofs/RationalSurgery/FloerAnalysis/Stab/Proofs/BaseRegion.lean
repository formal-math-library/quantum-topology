/-
Invariance in the regions of the basepoints follows from that of the model.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.Proofs.PointInvariance

/-!
# The regions of the basepoints

At a point in the region of a basepoint a stabilisation may be taken to be the model, whose hat
complex is that of the diagram.

## Main results

* `FloerAnalysis.Stab.isInvariantAt_of_model`: invariance at such a point, from the model.
-/

open Set
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open PointedDiagram

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- If every model at a point of the region of a basepoint has an equivalent hat complex, then
every stabilisation at such a point has. -/
theorem isInvariantAt_of_model (hdiffeo : HasDiffeomorphismInvariance)
    (hz : ∀ x ∈ z, ∀ i, x ∉ range (D.lower i) ∪ range (D.upper i)) (hD : D.IsAdmissible)
    (hmodel : ∀ (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = Metric.ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)),
      Disjoint (c.coord 0).source (z : Set D.Surface) →
      (∃ m, c.point 0 ∈
        connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m)) →
      ∀ z₁ : Finset (ModelSurface c), (z₁ : Set (ModelSurface c)) = oldMap c '' z →
      ∀ (data : AnalyticData D) (data₁ : AnalyticData (modelDiagram D c hc hdis)),
        AreHatEquivalentForGenericPaths data z data₁ z₁)
    {m : Fin D.k} {p : D.Surface} (hpa : p ∉ avoided D z)
    (hp : p ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m)) :
    IsInvariantAt D z p := by
  classical
  obtain ⟨c, hcp, hc, hcO⟩ := exists_coordinates isClosed_avoided.isOpen_compl hpa
  have hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w) :=
    Set.disjoint_left.2 fun x hx h => hcO hx (Or.inl h)
  have hcz : Disjoint (c.coord 0).source (z : Set D.Surface) :=
    Set.disjoint_left.2 fun x hx h => hcO hx (Or.inr h)
  have h₁ : IsStabilisationAt D (z : Set D.Surface) (modelDiagram D c hc hdis)
      ((z.image (oldMap c) : Finset (ModelSurface c)) : Set (ModelSurface c)) p := by
    rw [Finset.coe_image, ← hcp]
    exact isStabilisation_modelDiagram D c hc hdis hcz
  exact isInvariantAt_of_stabilisation hdiffeo hz hD h₁
    (hmodel c hc hdis hcz ⟨m, hcp ▸ hp⟩ (z.image (oldMap c)) Finset.coe_image)
    (mem_connectedComponentIn hpa)

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab
