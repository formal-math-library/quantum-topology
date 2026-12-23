/-
The closed ball with a turned boundary, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Ball
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.BallCylinder
import Canon.Published2.Bordism.Reparametrise

/-!
# The ball with a turned boundary

The proofs fill the sphere with the closed unit ball whose boundary is read through a diffeomorphism
`Ω` of the sphere.  Officially it is the closed unit ball as a bordism from the empty surface to the
sphere, its outgoing end reparametrised by `Ω`.

## Main result

* `Published2.Links.Bordism.official_turnedBall_equiv`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Bordism

variable {Ω : Canon.UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Canon.UnitSphere 2}

/-- A diffeomorphism of the sphere that keeps its orientation in the proofs does so officially. -/
theorem preserves_sphere (hΩ : Canon.IsOrientationPreserving (Canon.ManifoldOrientation.sphere 2)
    (Canon.ManifoldOrientation.sphere 2) Ω) :
    (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) Ω := by
  rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.toOther_sphereOrientation]
  exact hΩ

/-- **The turned ball.**  The ball of the proofs with its boundary read through `Ω` is the official
closed unit ball with its boundary sphere reparametrised by `Ω`. -/
theorem official_turnedBall_equiv (hΩ : Canon.IsOrientationPreserving
    (Canon.ManifoldOrientation.sphere 2) (Canon.ManifoldOrientation.sphere 2) Ω) :
    ((official (Canon.turnedBall Ω hΩ)).relabelOut (sphereRefl 2) (preserves_sphereRefl 2)).Equiv
      (Bordism.reparamOut (N' := ClosedManifold.sphere 2) (ClosedBall.fromEmpty 2) Ω
        (preserves_sphere hΩ)) := by
  obtain ⟨ψ, hψ, hin, ε, hε, hout⟩ := official_roundBallBordism_equiv 0 one_pos
  exact ⟨ψ, hψ, hin, ε, hε, fun p hp => hout (p.1, Ω.symm p.2) hp⟩

end Published2.Links.Bordism

end
