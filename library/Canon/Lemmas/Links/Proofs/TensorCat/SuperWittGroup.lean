import Canon.Lemmas.TensorCat.WittGroup.SuperClassGroup

/-!
# The super Witt group as a group of classes

The super Witt group is described in the library in two ways. `TensorCat.SuperWittGroup k` is given
by generators and relations. `TensorCat.SuperBraidedFusionCat.SuperClass k` consists of the braided
fusion categories over super vector spaces up to braided equivalence, multiplied by the tensor
product over super vector spaces, modulo the relative centres; it is defined for a field `k` in the
universe of the morphisms. For such a field the two groups are isomorphic, in exactly one way that
keeps the classes of the categories.

## Main results

* `Published.Links.SuperWittGroup.equiv`: the isomorphism.
* `Published.Links.SuperWittGroup.existsUnique_equiv`: it is the only one that keeps the classes.
-/

noncomputable section

universe v

open TensorCat TensorCat.SuperBraidedFusionCat

attribute [local instance] TensorCat.SuperBraidedFusionCat.category
  TensorCat.SuperBraidedFusionCat.preadditive TensorCat.SuperBraidedFusionCat.linear
  TensorCat.SuperBraidedFusionCat.monoidalCategory
  TensorCat.SuperBraidedFusionCat.braidedCategory TensorCat.SuperBraidedFusionCat.embBraided
  TensorCat.SuperBraidedFusionCat.isFusion TensorCat.SuperBraidedFusionCat.embAdditive
  TensorCat.SuperBraidedFusionCat.embLinear TensorCat.SuperBraidedFusionCat.embFull
  TensorCat.SuperBraidedFusionCat.embFaithful

namespace Published.Links.SuperWittGroup

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]

/-- The group `TensorCat.SuperBraidedFusionCat.SuperClass` of classes modulo relative centres is
the super Witt group `TensorCat.SuperWittGroup` given by generators and relations. -/
def equiv : SuperClass k ≃* TensorCat.SuperWittGroup.{v, v} k :=
  (MulEquiv.ofBijective (superClassHom k)
    ⟨fun x y h => by
      obtain ⟨C, rfl⟩ := of_surjective x
      obtain ⟨D, rfl⟩ := of_surjective y
      rw [superClassHom_of, superClassHom_of, superClass_eq_iff] at h
      exact of_eq_of_iff.2 h,
    fun x => by
      obtain ⟨C, rfl⟩ := superClass_surjective x
      exact ⟨_, superClassHom_of C⟩⟩).symm

variable {k}

/-- The isomorphism `equiv` sends the class of a braided fusion category over super vector spaces
modulo relative centres to its super Witt class `TensorCat.superWittClass`. -/
theorem equiv_superClass (C : SuperBraidedFusionCat.{v, v} k) :
    equiv k (superClass C) = superWittClass k C.emb (essImage_emb_eq_mugerCenter C) :=
  (MulEquiv.symm_apply_eq _).2 (superClassHom_of C).symm

variable (k)

/-- The group `TensorCat.SuperBraidedFusionCat.SuperClass` is the super Witt group
`TensorCat.SuperWittGroup`: exactly one isomorphism of groups sends the class of every braided
fusion category over super vector spaces to its super Witt class. -/
theorem existsUnique_equiv :
    ∃! e : SuperClass k ≃* TensorCat.SuperWittGroup.{v, v} k,
      ∀ C : SuperBraidedFusionCat.{v, v} k,
        e (superClass C) = superWittClass k C.emb (essImage_emb_eq_mugerCenter C) :=
  ⟨equiv k, equiv_superClass, fun e he => MulEquiv.ext fun x => by
    obtain ⟨C, rfl⟩ := superClass_surjective x
    rw [he, equiv_superClass]⟩

end Published.Links.SuperWittGroup
