import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Class

/-!
# The members of the class of manifolds glued from disks

The proofs about factorization homology use the category of the members of a class of manifolds and
their embeddings. For the class of the manifolds glued from disks, the members are the official
manifolds glued from disks, and the category is that of finitary manifolds.

## Main results

* `Published3.Links.GluedMembers.mfld_gluedClass`
* `Published3.Links.GluedMembers.cat_mfld_gluedClass`
-/

universe u

open CategoryTheory FurtherTheory

namespace Published3.Links.GluedMembers

/-- The members of the class of the manifolds glued from disks are the spaces that satisfy the
official predicate. -/
theorem mfld_gluedClass (n : ℕ) :
    GluedHomology.Mfld (gluedClass.{u} n) = {M : TopCat.{u} // IsGluedManifold n M} :=
  rfl

/-- The members of the class of the manifolds glued from disks form, with their embeddings, the
category of finitary manifolds. -/
theorem cat_mfld_gluedClass (n : ℕ) :
    Cat.of (GluedHomology.Mfld (gluedClass.{u} n)) = Cat.of (GluedMfld.{u} n) :=
  rfl

end Published3.Links.GluedMembers
