/-
The pairs of Fox rows and group elements as the official Magnus homomorphism.
-/
import Canon.Lemmas.TwistedAlexander.Detection.Derivations
import Canon.Published3.Alexander.MagnusHom

/-!
# The Magnus homomorphism

`TwistedAlexanderB.Detection.foxPair x` sends the generators of a free group to the pairs of a basis
vector and an element `x j` of a group.  It is the official Magnus homomorphism of the homomorphism
that sends the generators to the elements `x j`; the two semidirect products are the same group.

## Main results

* `Published3.Links.MagnusHom.moduleAut_eq`: the actions on the free module agree.
* `Published3.Links.MagnusHom.foxPair_eq`: the homomorphisms agree.
-/

namespace Published3.Links.MagnusHom

open TwistedAlexanderB.Detection

variable {α G : Type*} [Group G]

/-- The group acts on the free module over its group ring in the same way. -/
theorem moduleAut_eq : moduleAut (α → MonoidAlgebra ℤ G) = groupRingAction α G :=
  rfl

variable [DecidableEq α]

/-- The homomorphism of the proofs is the official Magnus homomorphism. -/
theorem foxPair_eq (x : α → G) : foxPair x = magnusHom (FreeGroup.lift x) :=
  FreeGroup.ext_hom _ _ fun j => by
    rw [foxPair, FreeGroup.lift_apply_of]
    refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_) FreeGroup.lift_apply_of.symm
    exact (Alexander.foxRow_of (FreeGroup.lift x) j).symm

end Published3.Links.MagnusHom
