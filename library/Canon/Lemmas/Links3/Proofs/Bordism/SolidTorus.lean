import Canon.Lemmas.Bordism.SolidTorus
import Canon.Published3.Bordism.SolidTorus

/-!
# The solid torus as a bordism

`BordismB.SolidTorus.solidTorus` is one bordism from the empty surface to the torus, made of the
product `S¹ × D²`. The official notion says of a bordism that it is the solid torus. It holds
exactly for the bordisms that are diffeomorphic to `BordismB.SolidTorus.solidTorus`.

## Main results

* `Published3.Links.SolidTorusBordism.isSolidTorus_iff`
-/

open BordismB BordismB.SolidTorus
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.SolidTorusBordism

/-- The circle as a factor of the solid torus, in its two atlases. -/
private abbrev circleDiffeomorph : Circle ≃ₘ^∞⟮𝓡 1, 𝓡∂ 1⟯ Core :=
  Manifold.OverHalfSpace.diffeomorph 1 Circle ∞

/-- The coordinates of a point of the torus that bounds the solid torus: its place on the core and
its place on the boundary of the disc. -/
def boundaryCoordinates (p : torus.carrier) : Circle × Circle :=
  (circleDiffeomorph.symm (torusDiffeomorph p).1, (torusDiffeomorph p).2)

/-- Every pair of points of the circle belongs to a point of the boundary. -/
theorem boundaryCoordinates_surjective : Function.Surjective boundaryCoordinates := fun q =>
  ⟨torusDiffeomorph.symm (circleDiffeomorph q.1, q.2), by simp [boundaryCoordinates]⟩

variable {M N : ClosedOrientedManifold 1} {S T : BordismB M N} {W : TwoBordism S T}
  {e : T.carrier → Circle × Circle}

/-- **Solid tori agree.** A bordism `W` from an empty surface is the solid torus for the
identification `e` of its boundary with `S¹ × S¹` exactly when it is diffeomorphic to
`BordismB.SolidTorus.solidTorus` by a map that preserves orientation and the coordinates of the
points of the boundary. -/
theorem isSolidTorus_iff : IsSolidTorus W e ↔ IsEmpty S.carrier ∧
    ∃ φ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 2), (𝓡∂ 1).prod (𝓡∂ 2)⟯ solidTorus.carrier,
      W.orientation.Preserves solidTorus.orientation φ ∧
      ∀ y p, boundaryCoordinates p = e y →
        φ (W.targetCollar (Manifold.halfLineMk 0, y)) =
          solidTorus.targetCollar (Manifold.halfLineMk 0, p) := by
  let c : (Circle × disc.carrier) ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ 2), (𝓡∂ 1).prod (𝓡∂ 2)⟯
      Core × disc.carrier :=
    circleDiffeomorph.prodCongr (Diffeomorph.refl (𝓡∂ 2) disc.carrier ∞)
  have hc : (Surface.circleOrientation.prod disc.orientation).Preserves
      (coreOrientation.prod disc.orientation) c :=
    Manifold.Orientation.Preserves.prodMap (Manifold.ModelChange.preserves_equiv _ _ _)
      (Manifold.Orientation.preserves_diffeomorph_refl _)
      (circleDiffeomorph.mdifferentiable (by simp))
      ((Diffeomorph.refl (𝓡∂ 2) disc.carrier ∞).mdifferentiable (by simp))
  have hp (p : torus.carrier) :
      c ((boundaryCoordinates p).1, disc.outEnd (boundaryCoordinates p).2) =
        solidTorus.targetCollar (Manifold.halfLineMk 0, p) :=
    Prod.ext (circleDiffeomorph.apply_symm_apply _) rfl
  refine and_congr_right fun _ => ⟨fun ⟨ψ, hψ, h⟩ => ⟨ψ.trans c, hψ.diffeomorph_trans hc, ?_⟩,
    fun ⟨φ, hφ, h⟩ => ⟨φ.trans c.symm, hφ.diffeomorph_trans hc.diffeomorph_symm, fun y => ?_⟩⟩
  · intro y p he
    rw [← hp, he, ← h]
    rfl
  · obtain ⟨p, he⟩ := boundaryCoordinates_surjective (e y)
    refine (congrArg c.symm ((h y p he).trans (hp p).symm)).trans ?_
    rw [c.symm_apply_apply, he]

end Published3.Links.SolidTorusBordism
