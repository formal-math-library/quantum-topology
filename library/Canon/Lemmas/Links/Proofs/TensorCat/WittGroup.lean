import Canon.Lemmas.TensorCat.WittGroup.ClassHom

/-!
# The Witt group as a group of classes

The Witt group of non-degenerate braided fusion categories is described in the library in two ways.
`TensorCat.WittGroup k` consists of the categories up to Witt equivalence.
`TensorCat.NondegenerateBraidedFusionCat.WittClass k` consists of the categories up to braided
equivalence, multiplied by the Deligne product, modulo the Drinfeld centres; it is defined for a
field `k` of characteristic zero in the universe of the morphisms. For such a field the two groups
are isomorphic, in exactly one way that keeps the classes of the categories, and the homomorphism
`TensorCat.NondegenerateBraidedFusionCat.wittClassHom` is the inverse of this isomorphism.

## Main results

* `Published.Links.WittGroup.equiv`: the isomorphism.
* `Published.Links.WittGroup.existsUnique_equiv`: it is the only one that keeps the classes.
* `Published.Links.WittGroup.wittClassHom_eq`: the homomorphism `wittClassHom` is its inverse.
-/

noncomputable section

universe v

open TensorCat TensorCat.NondegenerateBraidedFusionCat

attribute [local instance] TensorCat.NondegenerateBraidedFusionCat.category
  TensorCat.NondegenerateBraidedFusionCat.preadditive
  TensorCat.NondegenerateBraidedFusionCat.linear
  TensorCat.NondegenerateBraidedFusionCat.monoidalCategory
  TensorCat.NondegenerateBraidedFusionCat.braidedCategory

namespace Published.Links.WittGroup

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]

/-- The group `TensorCat.NondegenerateBraidedFusionCat.WittClass` of classes modulo Drinfeld centres
is the Witt group `TensorCat.WittGroup`. -/
def equiv : WittClass k ≃* TensorCat.WittGroup.{v, v} k :=
  (MulEquiv.ofBijective (wittClassHom k) (wittClassHom_bijective k)).symm

variable {k}

/-- The isomorphism `equiv` sends the class of a non-degenerate braided fusion category modulo
Drinfeld centres to its Witt class `TensorCat.wittClass`. -/
theorem equiv_wittClass (C : NondegenerateBraidedFusionCat.{v, v} k) :
    equiv k (NondegenerateBraidedFusionCat.wittClass C) =
      TensorCat.wittClass k C.Obj (isFusion_obj C) (hasTrivialMugerCenter_obj C) :=
  (MulEquiv.symm_apply_eq _).2 (wittClassHom_mk C).symm

variable (k)

/-- The group `TensorCat.NondegenerateBraidedFusionCat.WittClass` of classes modulo Drinfeld centres
is the Witt group `TensorCat.WittGroup`: exactly one isomorphism of groups sends the class of every
non-degenerate braided fusion category to its Witt class `TensorCat.wittClass`. -/
theorem existsUnique_equiv :
    ∃! e : WittClass k ≃* TensorCat.WittGroup.{v, v} k,
      ∀ C : NondegenerateBraidedFusionCat.{v, v} k,
        e (NondegenerateBraidedFusionCat.wittClass C) =
          TensorCat.wittClass k C.Obj (isFusion_obj C) (hasTrivialMugerCenter_obj C) :=
  ⟨equiv k, equiv_wittClass, fun e he => MulEquiv.ext fun x => by
    obtain ⟨C, rfl⟩ := wittClass_surjective x
    rw [he, equiv_wittClass]⟩

/-- The homomorphism `TensorCat.NondegenerateBraidedFusionCat.wittClassHom` from the Witt group
`TensorCat.WittGroup` to the group of classes modulo Drinfeld centres is the inverse of the
isomorphism `equiv`. -/
theorem wittClassHom_eq : wittClassHom k = (equiv k).symm.toMonoidHom :=
  rfl

/-- The homomorphism `TensorCat.NondegenerateBraidedFusionCat.wittClassHom` is the only one from the
Witt group `TensorCat.WittGroup` that sends the Witt class `TensorCat.wittClass` of every
non-degenerate braided fusion category to its class modulo Drinfeld centres. -/
theorem eq_wittClassHom_iff (f : TensorCat.WittGroup.{v, v} k →* WittClass k) :
    f = wittClassHom k ↔ ∀ C : NondegenerateBraidedFusionCat.{v, v} k,
      f (TensorCat.wittClass k C.Obj (isFusion_obj C) (hasTrivialMugerCenter_obj C)) =
        NondegenerateBraidedFusionCat.wittClass C := by
  refine ⟨fun h C => h ▸ wittClassHom_mk C, fun h => MonoidHom.ext fun x => ?_⟩
  obtain ⟨C, rfl⟩ := TensorCat.WittGroup.mk_surjective x
  exact (h C).trans (wittClassHom_mk C).symm

end Published.Links.WittGroup
