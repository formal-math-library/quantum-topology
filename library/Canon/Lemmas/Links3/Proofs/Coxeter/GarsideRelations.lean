import Canon.Lemmas.Links3.Proofs.Coxeter.ArtinMonoid

/-!
# The relations between the simple elements of an Artin monoid

The proof of the `K(π, 1)` theorem for finite Coxeter groups presents a monoid by the elements of
the Coxeter group `W`. Its relations `CoxeterMatrix.garsideRel` say that the identity is neutral and
that `u · v` is `u v` when the lengths add up. They generate all the relations between the simple
elements of the official Artin monoid.

## Main results

* `Published3.Links.ArtinMonoids.conGen_garsideRel`
* `Published3.Links.ArtinMonoids.existsUnique_garsideEquiv`
-/

namespace Published3.Links.ArtinMonoids

open Coxeter Coxeter.ArtinMonoid

variable {B : Type*} (M : CoxeterMatrix B)

/-- **The relations.** Two products of elements of the Coxeter group are identified by the relations
of the proof exactly when the products of the official simple elements are equal. -/
theorem conGen_garsideRel :
    conGen M.garsideRel = Con.ker (FreeMonoid.lift (simpleElement M)) := by
  have h : FreeMonoid.lift (simpleElement M) =
      (garsideEquiv M).toMonoidHom.comp (PresentedMonoid.mk M.garsideRel) :=
    FreeMonoid.hom_eq fun w => FreeMonoid.lift_eval_of _ w
  refine Con.ext fun x y => ?_
  rw [Con.ker_rel, h]
  exact (Con.eq _).symm.trans (garsideEquiv M).injective.eq_iff.symm

/-- **The monoid** presented by the elements of the Coxeter group is the official Artin monoid:
there is exactly one isomorphism that sends the generator of each `w` to the simple element of
`w`. -/
theorem existsUnique_garsideEquiv :
    ∃! e : M.GarsideMonoid ≃* ArtinMonoid M, ∀ w, e (M.garsideSimple w) = simpleElement M w :=
  ⟨garsideEquiv M, garsideEquiv_garsideSimple M, fun _ he =>
    MulEquiv.toMonoidHom_injective (PresentedMonoid.ext _ fun w => he w)⟩

end Published3.Links.ArtinMonoids
