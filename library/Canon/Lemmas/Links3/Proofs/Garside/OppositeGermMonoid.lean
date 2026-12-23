import Canon.Lemmas.Links3.Proofs.Garside.GermMonoid

/-!
# Words in a Garside germ read backwards

The monoid of a Garside germ is mapped to the monoid of the opposite germ by reading words
backwards. This is the official map, under the isomorphism `Published3.Links.GermMonoid.monoidEquiv`
of the monoid of the proofs with the official one.

## Main results

* `Published3.Links.OppositeGermMonoid.toOpposite_monoidEquiv`: the map from the monoid of a germ.
* `Published3.Links.OppositeGermMonoid.toOpposite_monoidEquiv_mirror`: the map back.
-/

namespace Published3.Links.OppositeGermMonoid

open GarsideBaxter GermMonoid MulOpposite Published3.Germ

variable {P : Type*} (G : GarsideGerm P)

/-- **Reading words backwards** is the official map to the monoid of the opposite germ. -/
theorem toOpposite_monoidEquiv (m : G.PosMonoid) :
    EnvelopingMonoid.toOpposite (Links.Germ.toGerm G.toPreGerm) (monoidEquiv G m) =
      op (monoidEquiv G.mirror (G.toMirror m).unop) :=
  DFunLike.congr_fun (f := (EnvelopingMonoid.toOpposite (Links.Germ.toGerm G.toPreGerm)).comp
      (monoidEquiv G).toMonoidHom)
    (g := (monoidEquiv G.mirror).toMonoidHom.op.comp G.toMirror)
    (PresentedMonoid.ext _ fun _ => rfl) m

/-- **Reading words backwards** is the official map from the monoid of the opposite germ. -/
theorem toOpposite_monoidEquiv_mirror (m : G.mirror.PosMonoid) :
    EnvelopingMonoid.toOpposite (Links.Germ.toGerm G.mirror.toPreGerm) (monoidEquiv G.mirror m) =
      op (monoidEquiv G (G.ofMirror m).unop) :=
  toOpposite_monoidEquiv G.mirror m

end Published3.Links.OppositeGermMonoid
