/-
Homomorphisms and automorphisms of split Grothendieck groups induced by functors.
-/
import Canon.Bridge.Proofs.KTheory.SplitK0
import Canon.Published3.Category.SplitK0Map

/-!
# Functoriality of the split Grothendieck group, two definitions

Under the isomorphism `KTheory.SplitK0.equivOther` of the official split Grothendieck group of an
additive category with the group `Canon.SplitK0` of the proofs, an additive functor induces the
same homomorphism, and an additive self-equivalence the same automorphism.

## Main results

* `Published3.Links.SplitK0Map.equivOther_splitK0Map`: the homomorphisms agree.
* `Published3.Links.SplitK0Map.equivOther_splitK0Aut`,
  `Published3.Links.SplitK0Map.equivOther_splitK0Aut_symm`: the automorphisms agree, and so do
  their inverses.
-/

open CategoryTheory CategoryTheory.Limits KTheory.SplitK0

namespace Published3.Links.SplitK0Map

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]

/-- **Induced homomorphisms.**  An additive functor induces the same homomorphism on the two
versions of the split Grothendieck group. -/
theorem equivOther_splitK0Map {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Additive] (x : KTheory.SplitK0 C) :
    equivOther D (splitK0Map F x) = Canon.SplitK0.map F (equivOther C x) :=
  equivOther_map F x

/-- **Induced automorphisms.**  An additive self-equivalence induces the same automorphism of the
two versions of the split Grothendieck group. -/
theorem equivOther_splitK0Aut (e : C ≌ C) [e.functor.Additive] (x : KTheory.SplitK0 C) :
    equivOther C (splitK0Aut e x) =
      (Canon.SplitK0.autOfEquivalence e : AddMonoid.End (Canon.SplitK0 C)) (equivOther C x) :=
  equivOther_map e.functor x

/-- The inverse automorphisms agree as well. -/
theorem equivOther_splitK0Aut_symm (e : C ≌ C) [e.functor.Additive] (x : KTheory.SplitK0 C) :
    equivOther C ((splitK0Aut e).symm x) =
      (↑(Canon.SplitK0.autOfEquivalence e)⁻¹ : AddMonoid.End (Canon.SplitK0 C))
        (equivOther C x) :=
  equivOther_map e.inverse x

end Published3.Links.SplitK0Map
