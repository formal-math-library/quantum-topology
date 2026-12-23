/-
Invariance under stabilisation from the model, handleslides and diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.Proofs.BaseRegion
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.Proofs.Crossing
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.Proofs.RegionInduction

/-!
# The assembly

A stabilisation of an admissible diagram is admissible.  Its hat complex is that of the diagram:
this is so for the model at a point in the region of a basepoint, hence in all those regions by
diffeomorphisms, and it passes from a region to the next across an upper circle by two
handleslides.

## Main definitions

* `FloerAnalysis.Stab.HasModelInvariance`: what is used about models in the regions of the
  basepoints.
* `FloerAnalysis.Stab.HasMovingPoint`: what is used to move the point of the connected sum.

## Main results

* `FloerAnalysis.Stab.stabilisation_invariance_of_pieces`: the theorem from these.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open PointedDiagram

/-- The model at a point in the region of a basepoint has an equivalent hat complex. -/
def HasModelInvariance : Prop :=
  ∀ (D : PointedDiagram) (z : Finset D.Surface),
    (∀ x ∈ z, ∀ i, x ∉ range (D.lower i) ∪ range (D.upper i)) → D.IsAdmissible →
    ∀ (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = Metric.ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)),
      Disjoint (c.coord 0).source (z : Set D.Surface) →
      (∃ m, c.point 0 ∈
        connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m)) →
      ∀ z₁ : Finset (ModelSurface c), (z₁ : Set (ModelSurface c)) = oldMap c '' z →
      ∀ (data : AnalyticData D) (data₁ : AnalyticData (modelDiagram D c hc hdis)),
        AreHatEquivalentForGenericPaths data z data₁ z₁

/-- Near every point of an upper circle off the lower circles the regions are those of two points
whose stabilisations differ by two handleslides through an admissible diagram. -/
def HasMovingPoint : Prop :=
  ∀ (D : PointedDiagram) (z : Finset D.Surface),
    (∀ x ∈ z, ∀ i, x ∉ range (D.lower i) ∪ range (D.upper i)) → D.IsAdmissible →
    ∀ q ∈ Manifold3.circleSet D.upper, q ∉ Manifold3.circleSet D.lower →
    ∃ (p p' : D.Surface) (D₀ D₁ D₂ : PointedDiagram) (z₀ : Finset D₀.Surface)
      (z₁ : Finset D₁.Surface) (z₂ : Finset D₂.Surface),
      D.IsStabilisationAt (z : Set D.Surface) D₀ (z₀ : Set D₀.Surface) p ∧
      D.IsStabilisationAt (z : Set D.Surface) D₂ (z₂ : Set D₂.Surface) p' ∧
      D₁.IsAdmissible ∧
      (∀ x ∈ z₁, ∀ i, x ∉ range (D₁.lower i) ∪ range (D₁.upper i)) ∧
      D₀.IsHandleslide (z₀ : Set D₀.Surface) D₁ (z₁ : Set D₁.Surface) ∧
      D₁.IsHandleslide (z₁ : Set D₁.Surface) D₂ (z₂ : Set D₂.Surface) ∧
      ∀ᶠ x in 𝓝 q, x ∉ avoided D z →
        x ∈ connectedComponentIn (avoided D z)ᶜ p ∪ connectedComponentIn (avoided D z)ᶜ p'

/-- **Invariance under stabilisation from its pieces.** -/
theorem stabilisation_invariance_of_pieces (hdiffeo : HasDiffeomorphismInvariance)
    (hslide : HasHandleslideInvariance) (hmodel : HasModelInvariance) (hmove : HasMovingPoint)
    (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface)
    (hz : ∀ x ∈ z, ∀ i, x ∉ range (D.lower i) ∪ range (D.upper i)) (hD : D.IsAdmissible)
    (hStab : D.IsStabilisation (z : Set D.Surface) D' (z' : Set D'.Surface)) :
    D'.IsAdmissible ∧
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z' := by
  refine ⟨hStab.isAdmissible hD, fun data data' => ?_⟩
  obtain ⟨p, hp⟩ := (isStabilisation_iff _ _ _ _).1 hStab
  have hpa : p ∉ avoided D z := by
    obtain ⟨_, _, _, _, hp', -⟩ := hp
    exact hp'
  refine isInvariantAt_of_crossing hdiffeo hz hD
    (fun m a haA ha => isInvariantAt_of_model hdiffeo hz hD (hmodel D z hz hD) haA ha)
    (fun j q hq hql => ?_) hpa D' z' hp data data'
  obtain ⟨a, a', D₀, D₁, D₂, z₀, z₁, z₂, h₀, h₂, hD₁, hz₁, h₀₁, h₁₂, hnear⟩ :=
    hmove D z hz hD q (mem_iUnion.2 ⟨j, hq⟩) hql
  exact exists_nhds_isInvariantAt_of_handleslides hdiffeo hslide hz hD h₀ h₂ hD₁ hz₁ h₀₁ h₁₂
    hnear

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab
