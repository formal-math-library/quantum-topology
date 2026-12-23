import Canon.DefectTQFT.RTDefect.SplitSemisimple
import Canon.TensorCat.Ribbon
import Mathlib.Algebra.Module.PUnit
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The zero category as a region

The category with one object and one morphism is a semisimple braided linear category with duals,
the Deligne product of any category with it is again zero, and so a region labelled by it hides
the laws of the other regions.

* `FurtherTheory.ZeroRegion`: the category.
* `FurtherTheory.toZeroRegion`: the functor to it.
* `FurtherTheory.WithZeroRegion A`: the pair of a category `A` and the zero category.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe w

namespace FurtherTheory

/-- The category with one object and one morphism. -/
inductive ZeroRegion : Type 1
  | point

namespace ZeroRegion

/-- The category has one morphism between any two objects. -/
instance instCategory : Category.{0} ZeroRegion where
  Hom _ _ := PUnit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

/-- Every morphism space is a point. -/
instance instUniqueHom (X Y : ZeroRegion) : Unique (X ⟶ Y) := inferInstanceAs (Unique PUnit)

/-- The zero group of morphisms. -/
instance instAddCommGroupHom (X Y : ZeroRegion) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup PUnit)

/-- The category is preadditive. -/
instance instPreadditive : Preadditive ZeroRegion where
  add_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  comp_add _ _ _ _ _ _ := Subsingleton.elim _ _

variable (k : Type) [Field k]

/-- The zero module of morphisms. -/
instance instModuleHom (X Y : ZeroRegion) : Module k (X ⟶ Y) :=
  inferInstanceAs (Module k PUnit)

/-- The category is linear over every field. -/
instance instLinear : Linear k ZeroRegion where
  smul_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  comp_smul _ _ _ _ _ _ := Subsingleton.elim _ _

/-- The category is monoidal. -/
instance instMonoidalCategory : MonoidalCategory ZeroRegion where
  tensorObj X _ := X
  whiskerLeft _ _ _ _ := ⟨⟩
  whiskerRight _ _ := ⟨⟩
  tensorHom _ _ := ⟨⟩
  tensorUnit := .point
  associator _ _ _ := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
  leftUnitor _ := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
  rightUnitor _ := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩

/-- The tensor product is additive. -/
instance instMonoidalPreadditive : MonoidalPreadditive ZeroRegion where
  whiskerLeft_zero := Subsingleton.elim _ _
  zero_whiskerRight := Subsingleton.elim _ _
  whiskerLeft_add _ _ := Subsingleton.elim _ _
  add_whiskerRight _ _ := Subsingleton.elim _ _

/-- The tensor product is linear. -/
instance instMonoidalLinear : MonoidalLinear k ZeroRegion where
  whiskerLeft_smul _ _ _ _ _ := Subsingleton.elim _ _
  smul_whiskerRight _ _ _ _ _ := Subsingleton.elim _ _

/-- The category is braided. -/
instance instBraidedCategory : BraidedCategory ZeroRegion where
  braiding _ _ := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩

/-- The category has duals. -/
instance instRightRigidCategory : RightRigidCategory ZeroRegion where
  rightDual _ := { rightDual := .point, exact :=
    { coevaluation' := ⟨⟩
      evaluation' := ⟨⟩ } }

/-- The category has finite direct sums. -/
instance instHasFiniteBiproducts : Limits.HasFiniteBiproducts ZeroRegion :=
  ⟨fun _ => ⟨fun _ => ⟨⟨{ pt := .point, π := fun _ => ⟨⟩, ι := fun _ => ⟨⟩ },
    Limits.isBilimitOfTotal _ (Subsingleton.elim _ _)⟩⟩⟩⟩

/-- The category is semisimple and has no simple objects. -/
theorem isSplitSemisimple : DefectTQFT.RTDefect.IsSplitSemisimple k ZeroRegion :=
  ⟨⟨fun X => ⟨0, fun i => i.elim0,
      { pt := X, π := fun i => i.elim0, ι := fun i => i.elim0, ι_π := fun i => i.elim0 },
      fun i => i.elim0, ⟨Limits.isBilimitOfTotal _ (Subsingleton.elim _ _)⟩, ⟨Iso.refl X⟩⟩⟩,
    fun X h => by
      have := h
      exact absurd (Subsingleton.elim (𝟙 X) 0) (id_nonzero X),
    fun _ _ _ _ _ h => absurd (Subsingleton.elim _ _) h⟩

end ZeroRegion

/-- The constant functor to the zero category. -/
def toZeroRegion (A : Type 1) [Category.{0} A] : A ⥤ ZeroRegion where
  obj _ := .point
  map _ := ⟨⟩

/-- The functor to the zero category is braided. -/
@[instance_reducible]
def toZeroRegionBraided (A : Type 1) [Category.{0} A] [MonoidalCategory A] [BraidedCategory A] :
    (toZeroRegion A).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
      μIso := fun _ _ => ⟨⟨⟩, ⟨⟩, rfl, rfl⟩ }

/-- The functor to the zero category is additive. -/
theorem toZeroRegion_additive (A : Type 1) [Category.{0} A] [Preadditive A] :
    (toZeroRegion A).Additive :=
  { map_add := Subsingleton.elim _ _ }

/-- The functor to the zero category is linear. -/
theorem toZeroRegion_linear (k : Type) [Field k] (A : Type 1) [Category.{0} A] [Preadditive A]
    [Linear k A] : (toZeroRegion A).Linear k :=
  { map_smul := fun _ _ => Subsingleton.elim _ _ }

/-- The pair of a category and the zero category. -/
def WithZeroRegion (A : Type 1) : Fin 2 → Type 1
  | 0 => A
  | 1 => ZeroRegion

namespace WithZeroRegion

variable (A : Type 1) [Category.{0} A]

/-- Both members are categories. -/
instance instCategory : ∀ i, Category.{0} (WithZeroRegion A i)
  | 0 => inferInstanceAs (Category.{0} A)
  | 1 => inferInstanceAs (Category.{0} ZeroRegion)

/-- Both members are preadditive. -/
instance instPreadditive [Preadditive A] : ∀ i, Preadditive (WithZeroRegion A i)
  | 0 => inferInstanceAs (Preadditive A)
  | 1 => inferInstanceAs (Preadditive ZeroRegion)

/-- Both members are linear. -/
instance instLinear (k : Type) [Field k] [Preadditive A] [Linear k A] :
    ∀ i, Linear k (WithZeroRegion A i)
  | 0 => inferInstanceAs (Linear k A)
  | 1 => inferInstanceAs (Linear k ZeroRegion)

/-- Both members are monoidal. -/
instance instMonoidalCategory [MonoidalCategory A] : ∀ i, MonoidalCategory (WithZeroRegion A i)
  | 0 => inferInstanceAs (MonoidalCategory A)
  | 1 => inferInstanceAs (MonoidalCategory ZeroRegion)

/-- Both members are braided. -/
instance instBraidedCategory [MonoidalCategory A] [BraidedCategory A] :
    ∀ i, BraidedCategory (WithZeroRegion A i)
  | 0 => inferInstanceAs (BraidedCategory A)
  | 1 => inferInstanceAs (BraidedCategory ZeroRegion)

/-- The tensor products of both members are additive. -/
instance instMonoidalPreadditive [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A] :
    ∀ i, MonoidalPreadditive (WithZeroRegion A i)
  | 0 => inferInstanceAs (MonoidalPreadditive A)
  | 1 => inferInstanceAs (MonoidalPreadditive ZeroRegion)

/-- The tensor products of both members are linear. -/
instance instMonoidalLinear (k : Type) [Field k] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [MonoidalPreadditive A] [MonoidalLinear k A] : ∀ i, MonoidalLinear k (WithZeroRegion A i)
  | 0 => inferInstanceAs (MonoidalLinear k A)
  | 1 => inferInstanceAs (MonoidalLinear k ZeroRegion)

/-- The identities of the two members. -/
def idTwist : ∀ i, 𝟭 (WithZeroRegion A i) ≅ 𝟭 (WithZeroRegion A i) :=
  fun _ => Iso.refl _

/-- The pure tensors of morphisms of a pair with the zero category vanish. -/
theorem subsingleton_piTensor (k : Type) [Field k] [Preadditive A] [Linear k A]
    (X Y : ∀ i, WithZeroRegion A i) :
    Subsingleton (PiTensorProduct k fun i => X i ⟶ Y i) := by
  refine subsingleton_of_forall_eq 0 fun z => ?_
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    have h : f 1 = 0 := @Subsingleton.elim (PUnit : Type) _ _ _
    rw [MultilinearMap.map_coord_zero _ 1 h, smul_zero]
  | add a b ha hb => rw [ha, hb, add_zero]

end WithZeroRegion

end FurtherTheory

end
