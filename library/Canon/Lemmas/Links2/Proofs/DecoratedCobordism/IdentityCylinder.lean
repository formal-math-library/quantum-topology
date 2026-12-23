import Canon.Lemmas.Links2.Proofs.Bordism.Ends
import Canon.Lemmas.Links2.Proofs.DecoratedCobordism.Cylinder

/-!
# The identity cylinder of a decorated surface

The proofs construct an identity of every decorated surface on the product with the interval.  Its
bordism is the official cylinder over the surface, and the decorated cobordisms diffeomorphic to it
are the mapping cylinders of the identity map in the official sense.

## Main results

* `Published2.Links.DecoratedCobordism.official_identityBordism_equiv`
* `Published2.Links.DecoratedCobordism.isDiffeomorphic_identityCylinder_iff`
-/

open BordismB.ClosedOrientedManifold (ofOther)
open scoped Manifold ContDiff

namespace Published2.Links.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo]

/-- The bordism under the identity cylinder of a decorated surface is equivalent to the official
cylinder over the surface. -/
theorem official_identityBordism_equiv (S : Canon.DecoratedSurface r) :
    (Bordism.official S.identityBordism).Equiv
      (Published2.Bordism.cylinder (ofOther S.surface)) :=
  Bordism.official_cylinder_equiv _ _

/-- **The identity cylinder.**  Up to diffeomorphism and the translation between the two
presentations, the identity cylinder of a decorated surface is the mapping cylinder of its identity
map. -/
theorem isDiffeomorphic_identityCylinder_iff [NeZero r] (S : CGP.DecoratedSurface r)
    (W : Canon.DecoratedCobordism S.toOther S.toOther) :
    W.IsDiffeomorphic S.toOther.identityCylinder ↔ ∃ M : CGP.DecoratedCobordism S S,
      M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ∧
        W.IsDiffeomorphic M.toOther := by
  refine Iff.trans ⟨fun h => ⟨_, S.toOther.isIdentity_identityCylinder, h⟩, ?_⟩ (isIdentity_iff S W)
  rintro ⟨I, hI, h⟩
  exact h.trans (hI.isDiffeomorphic S.toOther.isIdentity_identityCylinder)

end Published2.Links.DecoratedCobordism
