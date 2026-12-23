import Canon.KTheory.Functoriality
import Canon.Lemmas.KTheory.AdditiveCategory

/-!
# Basic properties of the split Grothendieck group

Lemmas on `KTheory.SplitK0`: additivity of classes, invariance under isomorphism, the
universal property, functoriality, and the description of equality of classes as stable
isomorphism.
-/

universe v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits ZeroObject

namespace KTheory

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

namespace SplitK0

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- The defining relation: an isomorphism `X ≅ Y ⊞ Z` gives `[X] = [Y] + [Z]`. -/
theorem of_eq_add_of_iso {X Y Z : C} (e : X ≅ Y ⊞ Z) : of X = of Y + of Z :=
  (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.subset_closure ⟨X, Y, Z, ⟨e⟩, rfl⟩)

/-- The class of a biproduct is the sum of the classes. -/
theorem of_biprod (X Y : C) : of (X ⊞ Y) = of X + of Y :=
  of_eq_add_of_iso (Iso.refl _)

/-- The class of the point of a biproduct bicone of `Y` and `Z` is `[Y] + [Z]`. -/
theorem of_eq_add_of_isBilimit {Y Z : C} (b : BinaryBicone Y Z) (hb : b.IsBilimit) :
    of b.pt = of Y + of Z :=
  of_eq_add_of_iso (biprod.uniqueUpToIso Y Z hb)

/-- The class of a zero object is zero. -/
theorem of_isZero {X : C} (h : IsZero X) : of X = 0 := by
  have := of_eq_add_of_iso (isoBiprodZero (X := X) h)
  simpa using this

/-- Isomorphic objects have the same class. -/
theorem of_iso {X Y : C} (e : X ≅ Y) : of X = of Y := by
  have h0 : IsZero (0 : C) := isZero_zero C
  have := of_eq_add_of_iso (e ≪≫ isoBiprodZero h0)
  rwa [of_isZero h0, add_zero] at this

/-- The homomorphism given by an additive invariant takes the value of the invariant on
classes. -/
@[simp]
theorem lift_of {G : Type*} [AddCommGroup G] (d : C → G)
    (hd : ∀ X Y Z : C, Nonempty (X ≅ Y ⊞ Z) → d X = d Y + d Z) (X : C) :
    lift d hd (of X) = d X :=
  FreeAbelianGroup.lift_apply_of d X

/-- Every element of the split Grothendieck group is an integer combination of classes:
a property that holds for classes and is preserved by sums and negation holds everywhere. -/
theorem induction_on {p : SplitK0 C → Prop} (x : SplitK0 C) (h0 : p 0)
    (hof : ∀ X, p (of X)) (hneg : ∀ x, p x → p (-x)) (hadd : ∀ x y, p x → p y → p (x + y)) :
    p x := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => exact h0
    | of X => exact hof X
    | neg X h => exact hneg _ h
    | add x y hx hy => exact hadd _ _ hx hy

/-- Two homomorphisms out of the split Grothendieck group that agree on classes are equal. -/
theorem hom_ext {G : Type*} [AddCommGroup G] {f g : SplitK0 C →+ G}
    (h : ∀ X, f (of X) = g (of X)) : f = g := by
  ext x
  induction x using induction_on with
  | h0 => simp
  | hof X => exact h X
  | hneg x hx => simp [hx]
  | hadd x y hx hy => simp [hx, hy]

/-- Every element is a difference of two classes. -/
theorem exists_of_sub_of (x : SplitK0 C) : ∃ X Y : C, x = of X - of Y := by
  induction x using induction_on with
  | h0 => exact ⟨0, 0, by simp⟩
  | hof X => exact ⟨X, 0, by simp [of_isZero (isZero_zero C)]⟩
  | hneg x hx =>
    obtain ⟨X, Y, rfl⟩ := hx
    exact ⟨Y, X, by abel⟩
  | hadd x y hx hy =>
    obtain ⟨X, Y, rfl⟩ := hx
    obtain ⟨X', Y', rfl⟩ := hy
    exact ⟨X ⊞ X', Y ⊞ Y', by rw [of_biprod, of_biprod]; abel⟩

section Map

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
variable {E : Type u''} [Category.{v''} E] [Preadditive E] [HasFiniteBiproducts E]

/-- The induced homomorphism sends `[X]` to `[F X]`. -/
@[simp]
theorem map_of (F : C ⥤ D) [F.Additive] (X : C) : map F (of X) = of (F.obj X) :=
  lift_of _ _ X

/-- The identity functor induces the identity. -/
theorem map_id : map (𝟭 C) = AddMonoidHom.id (SplitK0 C) :=
  hom_ext fun X => by simp

/-- The homomorphism induced by a composite is the composite of the induced homomorphisms. -/
theorem map_comp (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive] :
    map (F ⋙ G) = (map G).comp (map F) :=
  hom_ext fun X => by simp

/-- Naturally isomorphic additive functors induce the same homomorphism. -/
theorem map_congr {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G) : map F = map G :=
  hom_ext fun X => by simpa using of_iso (e.app X)

end Map

section Stable

/-- Two objects have the same class in the split Grothendieck group exactly when they
become isomorphic after adding a common summand. -/
theorem of_eq_of_iff {X Y : C} : of X = of Y ↔ ∃ Z : C, Nonempty (X ⊞ Z ≅ Y ⊞ Z) := by
  constructor
  · intro h
    let _ := isoClassAddCommMonoid (C := C)
    have h' := congrArg (lift (fun X : C => Algebra.GrothendieckAddGroup.of
      (Quotient.mk (isIsomorphicSetoid C) X)) (fun X Y Z ⟨e⟩ => isoClass_of_eq_add e)) h
    rw [lift_of, lift_of] at h'
    exact isoClass_of_eq_iff.1 h'
  · rintro ⟨Z, ⟨e⟩⟩
    have := of_iso e
    rw [of_biprod, of_biprod] at this
    exact add_right_cancel this

end Stable

end SplitK0

end KTheory
