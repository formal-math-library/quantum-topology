import Canon.Lemmas.FloerAnalysis.Grid.Proofs.SurfaceSplitting
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Placed

/-!
# Knot diagrams are arc placed

The interior of the lower handlebody of a diagram of a knot is the low side of a node.  The half
disc of each arc of the knot gives its interval of angles and its shadow, and the directions in
which the knot crosses the surface tell which end of the interval is at `w`.
-/

noncomputable section

open Set Filter Function Topology

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.FloerAnalysis.BP

open _root_.FloerAnalysis

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {g : ℕ} {H₁ H₂ : Set M.carrier}

/-- The interior of the lower handlebody of a splitting along a smoothly embedded surface is a
side. -/
theorem isSide_interior_fst [ConnectedSpace M.carrier] {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] (h : Manifold3.IsHeegaardSplitting g H₁ H₂)
    {ι : S → M.carrier} (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : IsEmbedding ι)
    (hd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p)) (hr : range ι = H₁ ∩ H₂) :
    IsSide (interior H₁) := by
  obtain ⟨N, -, -, hN⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting
    (Grid.isSmoothHeegaardSplitting_of_isEmbedding h hι hemb hd hr)
  have hlow : N.middle.lowSide = interior H₁ := by
    rw [interior_fst_eq h, ← hN, compl_compl]
  exact ⟨N, hlow ▸ Relation.ReflTransGen.refl⟩

end FurtherProofs.DInvariant.FloerAnalysis.BP

end
