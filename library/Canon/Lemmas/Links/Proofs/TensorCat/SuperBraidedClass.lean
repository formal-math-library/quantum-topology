import Canon.Lemmas.TensorCat.WittGroup.SuperClassGroup
import Canon.Published.WittGroup.SuperBraidedClass

/-!
# Braided fusion categories over super vector spaces up to braided equivalence

The braided fusion categories over super vector spaces, up to braided equivalence, form the set
`TensorCat.SuperBraidedFusionCat.BraidedClass k`, and also the set
`Published.WittGroup.SuperBraidedClass k`. Here the two sets are identified, with their
multiplications by the tensor product over super vector spaces and with their submonoids of relative
centres. The congruence by which the first monoid is divided to give the super Witt group is Witt
equivalence over super vector spaces.

## Main results

* `Published.Links.SuperBraidedClass.equiv`: the bijection, for every field.
* `Published.Links.SuperBraidedClass.mulEquiv`: it is an isomorphism of monoids.
* `Published.Links.SuperBraidedClass.map_centers`: the relative centres correspond.
* `Published.Links.SuperBraidedClass.superWittCon_iff`: the congruence is Witt equivalence.
-/

noncomputable section

universe v

open TensorCat TensorCat.SuperBraidedFusionCat
open Published.WittGroup (SuperBraidedClass)

attribute [local instance] TensorCat.SuperBraidedFusionCat.category
  TensorCat.SuperBraidedFusionCat.preadditive TensorCat.SuperBraidedFusionCat.linear
  TensorCat.SuperBraidedFusionCat.monoidalCategory
  TensorCat.SuperBraidedFusionCat.braidedCategory TensorCat.SuperBraidedFusionCat.embBraided
  TensorCat.SuperBraidedFusionCat.isFusion TensorCat.SuperBraidedFusionCat.embAdditive
  TensorCat.SuperBraidedFusionCat.embLinear TensorCat.SuperBraidedFusionCat.embFull
  TensorCat.SuperBraidedFusionCat.embFaithful

namespace Published.Links.SuperBraidedClass

variable (k : Type v) [Field k]

/-- The braided equivalence classes `TensorCat.SuperBraidedFusionCat.BraidedClass` are the braided
equivalence classes `Published.WittGroup.SuperBraidedClass`. -/
def equiv : BraidedClass k ≃ SuperBraidedClass k :=
  Quotient.congrRight fun _ _ => Iff.rfl

variable {k}

/-- The class of a category corresponds to its class. -/
@[simp]
theorem equiv_mk (D : SuperBraidedFusionCat.{v, v} k) :
    equiv k (BraidedClass.mk D) = SuperBraidedClass.mk D := rfl

variable (k) [IsAlgClosed k] [CharZero k]

/-- **The two monoids of braided fusion categories over super vector spaces are isomorphic**: the
bijection of `TensorCat.SuperBraidedFusionCat.BraidedClass` with
`Published.WittGroup.SuperBraidedClass` that keeps the class of every category respects the tensor
product over super vector spaces. -/
def mulEquiv : BraidedClass k ≃* SuperBraidedClass k :=
  { equiv k with
    map_mul' := fun x y => by
      obtain ⟨C, rfl⟩ := BraidedClass.mk_surjective x
      obtain ⟨D, rfl⟩ := BraidedClass.mk_surjective y
      obtain ⟨P, hP⟩ := exists_isSuperTensorProduct C D
      rw [BraidedClass.mk_mul_mk_eq_iff.2 hP]
      exact (SuperBraidedClass.mk_mul_mk_eq_iff.2 hP).symm }

variable {k}

/-- The isomorphism of monoids keeps the class of every category. -/
@[simp]
theorem mulEquiv_mk (D : SuperBraidedFusionCat.{v, v} k) :
    mulEquiv k (BraidedClass.mk D) = SuperBraidedClass.mk D := rfl

variable (k)

/-- There is exactly one isomorphism of the two monoids that keeps the class of every category. -/
theorem existsUnique_mulEquiv :
    ∃! e : BraidedClass k ≃* SuperBraidedClass k,
      ∀ D : SuperBraidedFusionCat.{v, v} k, e (BraidedClass.mk D) = SuperBraidedClass.mk D :=
  ⟨mulEquiv k, mulEquiv_mk, fun e he => MulEquiv.ext fun x => by
    obtain ⟨D, rfl⟩ := BraidedClass.mk_surjective x
    rw [he, mulEquiv_mk]⟩

/-- **The relative centres correspond**: the isomorphism carries the submonoid
`TensorCat.SuperBraidedFusionCat.BraidedClass.centers` onto the submonoid
`Published.WittGroup.SuperBraidedClass.relativeCenters`. -/
theorem map_centers :
    (BraidedClass.centers k).map (mulEquiv k) = SuperBraidedClass.relativeCenters k := by
  ext x
  constructor
  · rintro ⟨_, ⟨D, rfl, hD⟩, rfl⟩
    exact ⟨D, rfl, hD⟩
  · rintro ⟨D, rfl, hD⟩
    exact ⟨_, ⟨D, rfl, hD⟩, rfl⟩

variable {k}

/-- **The congruence is Witt equivalence over super vector spaces**: two classes are congruent for
`TensorCat.SuperBraidedFusionCat.superWittCon` exactly when the categories are equivalent in the
sense of `TensorCat.IsSuperWittEquivalent`. -/
theorem superWittCon_iff {C D : SuperBraidedFusionCat.{v, v} k} :
    superWittCon k (BraidedClass.mk C) (BraidedClass.mk D) ↔
      IsSuperWittEquivalent k C.emb D.emb :=
  (Con.eq _).symm.trans superClass_eq_iff

end Published.Links.SuperBraidedClass
