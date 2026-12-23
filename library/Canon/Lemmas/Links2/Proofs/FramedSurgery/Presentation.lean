/-
Surgery presentations of closed oriented 3-manifolds in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.WRT.SurgeryManifold
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Position
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Published2.FramedSurgery

/-!
# Surgery presentations

In the proofs a closed oriented 3-manifold has a surgery presentation when it is homeomorphic to a
result of surgery along tubes in the 3-sphere, by a map that preserves orientation and is smooth off
finitely many points.  Officially it is the result of surgery on a framed link in the 3-sphere.
These are the same manifolds.

## Main statement

* `Published2.Links.FramedSurgery.hasSurgeryPresentation_iff`
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.FramedSurgery

/-- A closed oriented 3-manifold has a surgery presentation in the sense of the proofs exactly when
it has an official one. -/
theorem hasSurgeryPresentation_iff {M : Canon.ClosedOrientedManifold 3} :
    Canon.HasSurgeryPresentation M ↔ Published2.FramedSurgery.HasSurgeryPresentation M.carrier
      (Manifold.Orientation.ofOther M.orientation) := by
  constructor
  · rintro ⟨N, hN, h, -, -, ho, -⟩
    obtain ⟨F, hF⟩ := hN.exists_isSurgeryPresentation
    exact ⟨_, _, (SurgeryManifold.isPresentedBy_iff M F (Equiv.refl _)).1
      ⟨N, hF, Canon.AreOrientedHomeomorphic.symm ⟨h, ho⟩⟩⟩
  · rintro ⟨n, L, h⟩
    obtain ⟨F, e, -, hM⟩ := (SurgeryManifold.isSurgeryManifold_iff L M).1 h
    have := hM.connectedSpace
    obtain ⟨N, ⟨F', -, τ, ψ, σ, -, g⟩, hNM⟩ := hM
    obtain ⟨φ, hφ⟩ := hNM.exists_diffeomorph
    have ho := Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
      (φ.mdifferentiable (by simp)) hφ
    exact ⟨N, ⟨_, _, σ, ψ, g.isSurgeryExchange⟩, Canon.IsHomeomorphicOffPoints.symm
      ⟨φ.toHomeomorph, ∅, finite_empty, ho, fun x _ => ⟨φ.isLocalDiffeomorph x, hφ x⟩⟩⟩

end Published2.Links.FramedSurgery
