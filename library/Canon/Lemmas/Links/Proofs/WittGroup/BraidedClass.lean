import Canon.Lemmas.TensorCat.WittGroup.ClassGroup
import Canon.Published.WittGroup.BraidedClass

/-!
# Non-degenerate braided fusion categories up to braided equivalence

The non-degenerate braided fusion categories over a field, up to braided equivalence, form the set
`TensorCat.NondegenerateBraidedFusionCat.BraidedClass k`, and also the set
`Published.WittGroup.BraidedClass k`. Here the two sets are identified, with their multiplications
by the Deligne product and with their submonoids of Drinfeld centres.

## Main results

* `Published.Links.BraidedClass.braidedSetoid_eq`: the two equivalence relations are equal.
* `Published.Links.BraidedClass.equiv`, `equiv_mk`: the bijection of the classes, for every field.
* `Published.Links.BraidedClass.mulEquiv`: it is an isomorphism of monoids.
* `Published.Links.BraidedClass.map_centers`: the submonoids of the Drinfeld centres correspond.
-/

noncomputable section

universe v

open TensorCat TensorCat.NondegenerateBraidedFusionCat

attribute [local instance] TensorCat.NondegenerateBraidedFusionCat.category
  TensorCat.NondegenerateBraidedFusionCat.preadditive TensorCat.NondegenerateBraidedFusionCat.linear
  TensorCat.NondegenerateBraidedFusionCat.monoidalCategory
  TensorCat.NondegenerateBraidedFusionCat.braidedCategory

namespace Published.Links.BraidedClass

variable (k : Type v) [Field k]

/-- The equivalence relation `TensorCat.NondegenerateBraidedFusionCat.braidedSetoid` is the
equivalence relation `Published.WittGroup.braidedSetoid`: both are braided equivalence. -/
theorem braidedSetoid_eq :
    NondegenerateBraidedFusionCat.braidedSetoid k = Published.WittGroup.braidedSetoid k :=
  rfl

/-- The classes `TensorCat.NondegenerateBraidedFusionCat.BraidedClass` are the classes
`Published.WittGroup.BraidedClass`. -/
def equiv :
    NondegenerateBraidedFusionCat.BraidedClass k ≃ Published.WittGroup.BraidedClass.{v, v} k :=
  Quotient.congrRight fun _ _ => Iff.rfl

variable {k}

/-- The class `TensorCat.NondegenerateBraidedFusionCat.BraidedClass.mk` of a category corresponds to
its class `Published.WittGroup.braidedClass`. -/
theorem equiv_mk (C : NondegenerateBraidedFusionCat.{v, v} k) :
    equiv k (.mk C) = Published.WittGroup.braidedClass C :=
  rfl

variable (k) [IsAlgClosed k] [CharZero k]

/-- **The two monoids of non-degenerate braided fusion categories are isomorphic**: the bijection of
`TensorCat.NondegenerateBraidedFusionCat.BraidedClass` with `Published.WittGroup.BraidedClass` that
keeps the class of every category respects the Deligne product. -/
def mulEquiv :
    NondegenerateBraidedFusionCat.BraidedClass k ≃* Published.WittGroup.BraidedClass.{v, v} k :=
  { equiv k with
    map_mul' := fun x y => by
      obtain ⟨C, rfl⟩ := NondegenerateBraidedFusionCat.BraidedClass.mk_surjective x
      obtain ⟨D, rfl⟩ := NondegenerateBraidedFusionCat.BraidedClass.mk_surjective y
      obtain ⟨P, hP⟩ := exists_isProduct C D
      rw [NondegenerateBraidedFusionCat.BraidedClass.mk_mul_mk_eq_iff.2 hP]
      exact (Published.WittGroup.braidedClass_mul hP).symm }

variable {k} in
/-- The isomorphism of monoids keeps the class of every category. -/
theorem mulEquiv_mk (C : NondegenerateBraidedFusionCat.{v, v} k) :
    mulEquiv k (.mk C) = Published.WittGroup.braidedClass C :=
  rfl

/-- **The Drinfeld centres correspond**: the isomorphism carries the submonoid
`TensorCat.NondegenerateBraidedFusionCat.BraidedClass.centers` onto the submonoid
`Published.WittGroup.drinfeldCenters`. -/
theorem map_centers :
    (NondegenerateBraidedFusionCat.BraidedClass.centers k).map (mulEquiv k) =
      Published.WittGroup.drinfeldCenters k := by
  ext x
  constructor
  · rintro ⟨_, ⟨C, rfl, hC⟩, rfl⟩
    exact ⟨C, isCenter_iff_isFusionCenter.1 hC, rfl⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨_, ⟨C, rfl, isCenter_iff_isFusionCenter.2 hC⟩, rfl⟩

end Published.Links.BraidedClass
