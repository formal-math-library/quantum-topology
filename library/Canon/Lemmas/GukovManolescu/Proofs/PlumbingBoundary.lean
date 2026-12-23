/-
Plumbed manifolds are boundaries of the 4-ball with 2-handles.
-/
import Canon.GukovManolescu.PlumbedKnot
import Canon.Lemmas.Checks.Proofs.IntegralDehnSurgery
import Canon.Lemmas.Checks.Proofs.SurgeryBoundary
import Canon.Lemmas.Manifold3.SurgeryMap

/-!
# Plumbed manifolds as boundaries

The manifold `Y(Γ)` of a plumbing tree `Γ` is the boundary of the 4-manifold `W(Γ)` that is made
from the 4-ball by attaching a 2-handle along each component of the framed link `L(Γ)`. The
presentations of plumbed manifolds by surgery describe the same manifolds.

## Main results

* `Plumbing.Graph.exists_isPlumbingPresentation_iff_boundary`.
-/

open scoped Manifold ContDiff
open Metric

namespace Plumbing

variable {s : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **Plumbed manifolds are boundaries of plumbings.** The oriented manifold `(M, o)` has a
presentation as the plumbed manifold of `Γ` by the link `L` exactly when `L` is the chained link of
unknots of `Γ`, oriented so that its linking matrix is that of `Γ`, and `M` is the boundary of the
4-ball with 2-handles attached along tubes of the components whose parallels have the weights as
linking numbers: a homeomorphism `h` onto this boundary is on the part that comes from the 3-sphere
inverse to a smooth map `g` that preserves orientation. This determines `(M, o)` up to
diffeomorphism, as a homeomorphism of 3-manifolds is isotopic to a diffeomorphism. -/
theorem Graph.exists_isPlumbingPresentation_iff_boundary (Γ : Graph s)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s)
    (o : Manifold.Orientation (𝓡 3) M) :
    (∃ (T : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
        Γ.IsPlumbingPresentation T o φ) ↔
      IsChainedLink Γ.graph L ∧ L.linkingMatrix Γ.weight = Γ.linkingMatrix ∧
        ∃ T : Knot.Tube L, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = Γ.weight i) ∧
          ∃ (h : M ≃ₜ TopManifold.boundary 4 (Kirby.Trace (Kirby.attachingMap T)))
            (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
            (∀ x, x ∉ T.openTube → (h (g x) : Kirby.Trace (Kirby.attachingMap T)) =
              Kirby.Trace.ball (Kirby.attachingMap T) ⟨x, sphere_subset_closedBall x.2⟩) ∧
            ContMDiffOn (𝓡 3) (𝓡 3) ∞ g T.closedTubeᶜ ∧
            ∀ x, x ∉ T.closedTube → (Manifold.sphereOrientation 3).PreservesAt o g x := by
  have key : (∃ T : Knot.Tube L, Γ.HasFramings T ∧
      ∃ φ, Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ) ↔
        Kirby.IsSurgery (⟨L, Γ.weight⟩ : Knot.IntFramedLink _ _ s) M o := by
    refine Iff.trans ?_ (Checks.IntegralDehnSurgery.isSurgeryManifold_iff_exists
      (L := ⟨L, Γ.weight⟩)).symm
    exact exists_congr fun T => and_congr_right fun _ =>
      (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ T _ _ o).symm
  rw [Checks.SurgeryBoundary.isSurgery_iff] at key
  constructor
  · rintro ⟨T, φ, ⟨hc, hT⟩, hL, hφ⟩
    exact ⟨hc, hL, (key.1 ⟨T, hT, φ, hφ⟩).2⟩
  · rintro ⟨hc, hL, h⟩
    obtain ⟨T, hT, φ, hφ⟩ := key.2 ⟨inferInstance, h⟩
    exact ⟨T, φ, ⟨hc, hT⟩, hL, hφ⟩

end Plumbing
