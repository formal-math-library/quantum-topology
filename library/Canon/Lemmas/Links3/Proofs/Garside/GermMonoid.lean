/-
The monoid of a Garside germ in the proofs and the official one.
-/
import Canon.Lemmas.GarsideBaxter.Garside.GermMonoid
import Canon.Lemmas.Links3.Proofs.Garside.Germ
import Canon.Published3.Garside.GermMonoid

/-!
# The monoid of a Garside germ

The proofs on the dual braid monoids present the monoid of a germ by the defined products.  This is
the official monoid of the germ with the same products.

## Main definitions and results

* `Published3.Links.GermMonoid.monoidRels_iff_isRelation`: the relations agree.
* `Published3.Links.GermMonoid.monoidEquiv`: the two monoids are isomorphic, and the isomorphism
  takes generators to generators by `Published3.Links.GermMonoid.monoidEquiv_of`.
* `Published3.Links.GermMonoid.existsUnique_mulEquiv`: there is no other isomorphism of this kind.
-/

open GarsideBaxter

namespace Published3.Links.GermMonoid

variable {P : Type*} (G : GarsideGerm P)

/-- **The relations of the monoid of a germ agree.** -/
theorem monoidRels_iff_isRelation {x y : FreeMonoid P} :
    G.monoidRels x y ↔ (Links.Germ.toGerm G.toPreGerm).IsRelation x y := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨a, b, c, h, rfl, rfl⟩)
    · exact .one
    · exact .mul (Links.Germ.toGerm_mul_eq_some_iff.2 h)
  · rintro (_ | h)
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨_, _, _, Links.Germ.toGerm_mul_eq_some_iff.1 h, rfl, rfl⟩

/-- **The monoid of a germ** of the proofs is the official one. -/
def monoidEquiv : G.PosMonoid ≃* (Links.Germ.toGerm G.toPreGerm).EnvelopingMonoid :=
  Con.congr (MulEquiv.refl _) (congrArg conGen
    (funext fun _ => funext fun _ => propext (monoidRels_iff_isRelation G)))

/-- The isomorphism takes a generator to the official generator of the same element. -/
theorem monoidEquiv_of (a : P) :
    monoidEquiv G (G.of a) = Published3.Germ.EnvelopingMonoid.of _ a :=
  rfl

/-- There is exactly one isomorphism that takes generators to generators. -/
theorem existsUnique_mulEquiv :
    ∃! e : G.PosMonoid ≃* (Links.Germ.toGerm G.toPreGerm).EnvelopingMonoid,
      ∀ a, e (G.of a) = Published3.Germ.EnvelopingMonoid.of _ a :=
  ⟨monoidEquiv G, monoidEquiv_of G, fun _ he => MulEquiv.toMonoidHom_injective
    (PresentedMonoid.ext _ he)⟩

end Published3.Links.GermMonoid
