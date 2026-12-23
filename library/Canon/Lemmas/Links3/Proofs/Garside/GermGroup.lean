import Canon.Lemmas.GarsideBaxter.Garside.GermGroup
import Canon.Lemmas.Links3.Proofs.Garside.Germ
import Canon.Published3.Garside.GermGroup

/-!
# The group of a Garside germ

The proofs on the dual braid groups present the group of a germ by the defined products. This is
the official group of the germ with the same products.

## Main definitions and results

* `Published3.Links.GermGroup.groupRels_eq_relators`: the relations agree.
* `Published3.Links.GermGroup.groupEquiv`: the two groups are isomorphic, and the isomorphism
  takes generators to generators by `Published3.Links.GermGroup.groupEquiv_gen`.
* `Published3.Links.GermGroup.lift_comp_groupEquiv`: the homomorphisms from the two groups agree.
* `Published3.Links.GermGroup.groupEquiv_delta`: the fundamental element.
* `Published3.Links.GermGroup.map_pos`: the positive elements agree.
-/

open GarsideBaxter

namespace Published3.Links.GermGroup

variable {P : Type*} (G : GarsideGerm P)

/-- **The relations of the group of a germ agree.** -/
theorem groupRels_eq_relators :
    G.groupRels = (Links.Germ.toGerm G.toPreGerm).relators := by
  simp only [GarsideGerm.groupRels, Published3.Germ.relators, Links.Germ.toGerm_mul_eq_some_iff]

/-- **The group of a germ** of the proofs is the official one. -/
def groupEquiv : G.Group ≃* (Links.Germ.toGerm G.toPreGerm).EnvelopingGroup :=
  QuotientGroup.congr _ _ (MulEquiv.refl _) (by simp [groupRels_eq_relators])

/-- The isomorphism takes a generator to the official generator of the same element. -/
theorem groupEquiv_gen (a : P) :
    groupEquiv G (G.gen a) = Published3.Germ.EnvelopingGroup.of _ a :=
  rfl

private theorem hom_ext {H : Type*} [Group H] {φ ψ : G.Group →* H}
    (h : ∀ a, φ (G.gen a) = ψ (G.gen a)) : φ = ψ :=
  PresentedGroup.ext h

private theorem lift_of {S : Type*} (G : Published3.Germ S) {H : Type*} [Group H] (f : S → H)
    (hf : ∀ a b c, G.mul a b = some c → f a * f b = f c) (a : S) :
    Published3.Germ.EnvelopingGroup.lift G f hf (Published3.Germ.EnvelopingGroup.of G a) = f a :=
  PresentedGroup.toGroup.of _

/-- **Homomorphisms from the group of a germ** are given in the same way. -/
theorem lift_comp_groupEquiv {H : Type*} [Group H] (f : P → H)
    (hf : ∀ a b c, G.IsMul a b c → f a * f b = f c) :
    (Published3.Germ.EnvelopingGroup.lift (Links.Germ.toGerm G.toPreGerm) f fun a b c h =>
      hf a b c (Links.Germ.toGerm_mul_eq_some_iff.1 h)).comp (groupEquiv G).toMonoidHom =
      G.lift f hf :=
  hom_ext G fun a => by
    rw [MonoidHom.comp_apply, G.lift_gen]
    exact lift_of _ f _ a

/-- **The fundamental element** is the official generator of the top element of the germ. -/
theorem groupEquiv_delta :
    groupEquiv G G.delta = Published3.Germ.EnvelopingGroup.of _ G.top :=
  rfl

/-- **The positive elements agree.** -/
theorem map_pos :
    G.pos.map (groupEquiv G).toMonoidHom =
      Published3.Germ.EnvelopingGroup.positive (Links.Germ.toGerm G.toPreGerm) := by
  rw [GarsideGerm.pos_eq_closure, MonoidHom.map_mclosure, ← Set.range_comp]
  rfl

end Published3.Links.GermGroup
