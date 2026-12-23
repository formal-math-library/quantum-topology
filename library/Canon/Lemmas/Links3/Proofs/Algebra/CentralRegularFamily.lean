import Canon.Lemmas.Links3.Proofs.Algebra.CentralQuotientClass
import Canon.Lemmas.RingTheory.RegularQuotientExt.Iterate

/-!
# The classes of degree two of a quotient by a central regular family

For a cyclic module over the quotient of an algebra by a central regular family, the proofs have a
class of degree two for every member of the family.  It is the official obstruction class of the
module over the quotient by this member of the quotient by the other members.

## Main result

* `Published3.Links.CentralQuotientClass.memberClass_eq`
-/

noncomputable section

universe u

open CentralRegular

namespace Published3.Links.CentralQuotientClass

/-- **The class of a member** of a central regular family is the obstruction class for the quotient
by this member of the quotient by the other members. -/
theorem memberClass_eq {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] {ι : Type*}
    [DecidableEq ι] {f : ι → Subalgebra.center k A} {H : Type u} [Ring H] [Algebra k H]
    {π : A →ₐ[k] H} {s : Finset ι} {X : ModuleCat.{u} H} (g : ModuleCat.of H H ⟶ X)
    [CategoryTheory.Epi g] (hreg : IsRegularFamily f) (h : IsQuotientBy f π s) {i : ι}
    (hi : i ∈ s) :
    memberClass g hreg h hi =
      (isNormalQuotient (isCentralQuotient_lift hreg h hi)).obstructionClass (AddEquiv.refl X)
        (refl_twist (isCentralQuotient_lift hreg h hi)) :=
  classTwo_eq _ g

end Published3.Links.CentralQuotientClass
