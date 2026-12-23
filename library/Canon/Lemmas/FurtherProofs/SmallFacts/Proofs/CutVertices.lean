/-
The circles of a pointed Heegaard diagram as maximal cut systems.
-/
import Canon.Bridge.Proofs.Heegaard.KnotFlowNice
import Canon.Lemmas.FurtherProofs.SmallFacts.Proofs.MaximalSystem

/-!
# The systems of a diagram with one basepoint

Disjoint circles with connected complement on the surface of a Heegaard diagram with one
basepoint, as many as the genus, form a maximal cut system.

## Main definitions

* `FurtherProofs.SmallFacts.closedSurface`: the surface of a pointed Heegaard diagram.

## Main results

* `FurtherProofs.SmallFacts.exists_cutVertex`: the system of a diagram.
-/

open Canon Set Floer.Heegaard
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] PointedHeegaardDiagram.isManifold PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.chartedSpace
  PointedHeegaardDiagram.topologicalSpace

namespace FurtherProofs.SmallFacts

/-- The surface of a pointed Heegaard diagram. -/
abbrev closedSurface (D : PointedHeegaardDiagram) : ClosedOrientedManifold 2 :=
  ⟨D.surface, D.orientation⟩

/-- Disjoint circles with connected complement, as many as the genus, form a maximal cut system of
the surface of a diagram with one basepoint. -/
theorem exists_cutVertex {D : PointedHeegaardDiagram} (h1 : D.numBasepoints = 1) {g : ℕ}
    (hg : D.genus + D.numBasepoints - 1 = g)
    {f : Fin (D.genus + D.numBasepoints - 1) → Circle → D.surface}
    (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (f i)) {w : D.surface}
    (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hw : w ∈ (⋃ i, range (f i))ᶜ)
    (hc : ∀ z ∈ (⋃ i, range (f i))ᶜ, w ∈ connectedComponentIn (⋃ i, range (f i))ᶜ z) :
    ∃ x : CutVertex g (closedSurface D).carrier,
      ∀ i, x.curve i = SimpleClosedCurve.ofCircle (f (Fin.cast hg.symm i)) (hf _) := by
  subst hg
  have hS : IsSurfaceOfType (D.genus + D.numBasepoints - 1) 0 (closedSurface D).carrier := by
    rw [h1, Nat.add_sub_cancel]
    exact D.isSurfaceOfGenus
  have : ConnectedSpace (closedSurface D).carrier := hS.connectedSpace
  have he : (⋃ i, range (f i))ᶜ = connectedComponentIn (⋃ i, range (f i))ᶜ w :=
    subset_antisymm (fun z hz => connectedComponentIn_eq (hc z hz) ▸ mem_connectedComponentIn hz)
      (connectedComponentIn_subset _ _)
  have hx : IsCutSystem fun i => (SimpleClosedCurve.ofCircle (f i) (hf i) :
      SimpleClosedCurve (𝓡 2) (closedSurface D).carrier) := by
    simp only [IsCutSystem, SimpleClosedCurve.range_ofCircle]
    exact ⟨hd, he ▸ isConnected_connectedComponentIn_iff.2 hw⟩
  exact ⟨⟨_, hx, maximal_of_isSurfaceOfType hx hS⟩, fun _ => rfl⟩

end FurtherProofs.SmallFacts

end
