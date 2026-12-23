import Canon.CategoryTheory.Idempotents.SplitGrothendieck
import Canon.Other.Proofs.Category.SplitGrothendieckGroup

/-!
# Homomorphisms out of the split Grothendieck group

The official split Grothendieck group of a preadditive category with binary biproducts has the
relations `[M] = [N] + [P]` for `M ≅ N ⊞ P`.  The proofs use the group `Canon.SplitK0` with the
relations `[X] = [Y]` for isomorphic objects and `[Z] = [X] + [Y]` for direct sums.  The groups are
the same, and so are the homomorphisms that a function on objects induces.

## Main results

* `Published3.Links.existsUnique_splitGrothendieckGroup_equiv`: the groups are isomorphic.
* `Published3.Links.forall_iso_biprod_iff`: the functions on objects that induce homomorphisms are
  the same.
* `Published3.Links.splitK0_lift_comp_eq`: they induce the same homomorphisms.
-/

open CategoryTheory CategoryTheory.Limits

namespace Published3.Links

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C] {A : Type*}
  [AddCommGroup A]

/-- A function on the objects is additive on the objects isomorphic to `N ⊞ P` exactly when it is
constant on isomorphism classes and additive on direct sums. -/
theorem forall_iso_biprod_iff (f : C → A) :
    (∀ M N P : C, (M ≅ N ⊞ P) → f M = f N + f P) ↔ (∀ ⦃X Y : C⦄, (X ≅ Y) → f X = f Y) ∧
      ∀ ⦃X Y : C⦄ (b : BinaryBicone X Y), b.IsBilimit → f b.pt = f X + f Y := by
  refine ⟨fun h => ⟨fun X Y e => ?_, fun X Y b hb => h _ _ _ (biprod.uniqueUpToIso X Y hb)⟩,
    fun h M N P e => (h.1 e).trans (h.2 _ (BinaryBiproduct.isBilimit N P))⟩
  exact add_right_cancel ((h _ X X (Iso.refl _)).symm.trans
    (h _ Y X (biprod.mapIso e (Iso.refl X))))

/-- Two homomorphisms out of the official group agree when they agree on the classes of objects. -/
theorem splitGrothendieckGroup_hom_ext {f g : SplitGrothendieckGroup C →+ A}
    (h : ∀ X : C, f (SplitGrothendieckGroup.of X) = g (SplitGrothendieckGroup.of X)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)

variable (C) in
/-- **Split Grothendieck groups.**  There is exactly one isomorphism between the official group and
that of the proofs that sends the class of each object to the class of the same object. -/
theorem existsUnique_splitGrothendieckGroup_equiv :
    ∃! e : SplitGrothendieckGroup C ≃+ Canon.SplitK0 C,
      ∀ X : C, e (SplitGrothendieckGroup.of X) = Canon.SplitK0.of X := by
  have h₁ := (forall_iso_biprod_iff (Canon.SplitK0.of (C := C))).2
    ⟨fun _ _ => Canon.SplitK0.of_eq_of_iso, fun _ _ => Canon.SplitK0.of_bicone⟩
  have h₂ := (forall_iso_biprod_iff (SplitGrothendieckGroup.of (C := C))).1 fun M N P e =>
    sub_eq_zero.1 ((QuotientAddGroup.eq_zero_iff _).2
      (AddSubgroup.subset_closure ⟨M, N, P, ⟨e⟩, rfl⟩))
  refine ⟨AddMonoidHom.toAddEquiv (SplitGrothendieckGroup.lift _ h₁)
    (Canon.SplitK0.lift _ h₂.1 h₂.2) (splitGrothendieckGroup_hom_ext fun X => ?_)
    (Canon.SplitK0.hom_ext fun X => ?_), SplitGrothendieckGroup.lift_of _ h₁, fun e he => ?_⟩
  · simp
  · simp
  · refine AddEquiv.toAddMonoidHom_injective (splitGrothendieckGroup_hom_ext fun X => ?_)
    exact (he X).trans (SplitGrothendieckGroup.lift_of _ h₁ X).symm

/-- **Induced homomorphisms.**  A function on the objects induces the same homomorphism on the two
groups. -/
theorem splitK0_lift_comp_eq (f : C → A) (hf : ∀ M N P : C, (M ≅ N ⊞ P) → f M = f N + f P)
    (hiso : ∀ ⦃X Y : C⦄, (X ≅ Y) → f X = f Y)
    (hsum : ∀ ⦃X Y : C⦄ (b : BinaryBicone X Y), b.IsBilimit → f b.pt = f X + f Y)
    (e : SplitGrothendieckGroup C →+ Canon.SplitK0 C)
    (he : ∀ X : C, e (SplitGrothendieckGroup.of X) = Canon.SplitK0.of X) :
    (Canon.SplitK0.lift f hiso hsum).comp e = SplitGrothendieckGroup.lift f hf :=
  splitGrothendieckGroup_hom_ext fun X => by simp [he]

end Published3.Links
