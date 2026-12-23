import Canon.Bridge.Proofs.Heegaard.KnotFlowNice
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transitivity
import Canon.Lemmas.Manifold.ConnectedSum.BallChart

/-!
# Circles as a maximal cut system

On a closed oriented surface of genus `g` let `g` disjoint smooth circles have connected
complement. The Euler characteristic of the surface leaves no room for one more such circle, so
the given ones are the curves of a maximal cut system. The circles may lie on a diffeomorphic
surface.

## Main result

* `FurtherProofs.DInvariant.exists_cutVertex_of_circles`.
-/

noncomputable section

open Set Function Canon

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant

/-- **Disjoint smooth circles with connected complement, as many as the genus**, are carried by a
diffeomorphism to a closed surface to the curves of a maximal cut system. -/
theorem exists_cutVertex_of_circles {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {T : ClosedOrientedManifold 2} [ConnectedSpace T.carrier] {g : ℕ}
    (hT : IsSurfaceOfType g 0 T.carrier) (Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ T.carrier) {α : Fin g → Circle → S}
    (hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (α i))
    (hd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hc : IsConnected (⋃ i, range (α i))ᶜ) :
    ∃ a : CutVertex g T.carrier, ∀ i, (a.curve i).range = Φ '' range (α i) := by
  have hs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (Φ ∘ α i) := fun i =>
    (hα i).diffeomorph_comp Φ
  have hr : ∀ i, (SimpleClosedCurve.ofCircle (Φ ∘ α i) (hs i)).range = Φ '' range (α i) :=
    fun i => (SimpleClosedCurve.range_ofCircle (hs i)).trans (range_comp _ _)
  have hcut : IsCutSystem fun i => SimpleClosedCurve.ofCircle (Φ ∘ α i) (hs i) := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · show Disjoint (SimpleClosedCurve.range _) (SimpleClosedCurve.range _)
      rw [hr, hr]
      exact disjoint_image_of_injective Φ.injective (hd hij)
    · simp only [hr, ← image_iUnion]
      exact image_compl_eq (f := Φ) Φ.bijective ▸ hc.image _ Φ.continuous.continuousOn
  obtain ⟨Ψ, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType T hT
  exact ⟨⟨_, hcut, hcut.not_isPreconnected_compl_sdiff
    ((StandardSurface.hasEulerChar_surface g).of_homeomorph Ψ.toHomeomorph.symm)⟩, hr⟩

end FurtherProofs.DInvariant

end
