import Canon.Lemmas.Links3.Proofs.Garside.GermGroup
import Canon.Lemmas.Links3.Proofs.Garside.GermMonoid

/-!
# From the monoid of a Garside germ to its group

The proofs map the monoid of a germ to its group by the identity on the germ.  Under the
isomorphisms with the official monoid and the official group of the germ this is the official map.

## Main results

* `Published3.Links.GermToGroup.groupEquiv_toGroup`
-/

open GarsideBaxter

namespace Published3.Links.GermToGroup

variable {P : Type*} (G : GarsideGerm P)

/-- **The map from the monoid of a germ to its group** is the official one. -/
theorem groupEquiv_toGroup (x : G.PosMonoid) :
    GermGroup.groupEquiv G (GarsideGerm.toGroup G x) =
      Published3.Germ.EnvelopingMonoid.toGroup (Links.Germ.toGerm G.toPreGerm)
        (GermMonoid.monoidEquiv G x) := by
  have h : (GermGroup.groupEquiv G).toMonoidHom.comp (GarsideGerm.toGroup G) =
      (Published3.Germ.EnvelopingMonoid.toGroup (Links.Germ.toGerm G.toPreGerm)).comp
        (GermMonoid.monoidEquiv G).toMonoidHom :=
    PresentedMonoid.ext _ fun _ => rfl
  exact DFunLike.congr_fun h x

end Published3.Links.GermToGroup
