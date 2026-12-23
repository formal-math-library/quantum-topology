import Canon.Bordism.SphereTimesCircle
import Canon.Lemmas.Bordism.ThickenedCircle
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# The manifold `S² × S¹`: a model and the official notion

Proofs in the library work with one closed oriented 3-manifold `BordismB.SphereCircle.manifold`, the
product of the sphere and the circle charted over `ℝ³`. The official notion says when a closed
oriented 3-manifold is `S² × S¹`, up to an orientation-preserving diffeomorphism.

## Main results

* `Published3.Links.SphereTimesCircle.isSphereTimesCircle_iff`: a manifold is `S² × S¹` exactly when
  it is diffeomorphic to the model, with its orientation.
-/

open scoped Manifold ContDiff

namespace Published3.Links.SphereTimesCircle

open BordismB

/-- The model is `S² × S¹` in the official sense. -/
theorem isSphereTimesCircle_manifold : SphereCircle.manifold.IsSphereTimesCircle :=
  ⟨SphereCircle.prod, SphereCircle.preserves_prod⟩

/-- **A closed oriented 3-manifold is `S² × S¹`** exactly when an orientation-preserving
diffeomorphism carries it to the model. -/
theorem isSphereTimesCircle_iff (P : ClosedOrientedManifold 3) : P.IsSphereTimesCircle ↔
    ∃ ψ : P.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereCircle.manifold.carrier,
      P.orientation.Preserves SphereCircle.manifold.orientation ψ := by
  constructor
  · rintro ⟨ψ, hψ⟩
    exact ⟨ψ.trans SphereCircle.prod.symm, fun x =>
      (SphereCircle.preserves_prod.diffeomorph_symm (ψ x)).comp (hψ x)
        (SphereCircle.prod.symm.mdifferentiable (by simp) _) (ψ.mdifferentiable (by simp) _)⟩
  · rintro ⟨ψ, hψ⟩
    exact ⟨ψ.trans SphereCircle.prod, fun x => (SphereCircle.preserves_prod (ψ x)).comp (hψ x)
      (SphereCircle.prod.mdifferentiable (by simp) _) (ψ.mdifferentiable (by simp) _)⟩

end Published3.Links.SphereTimesCircle
