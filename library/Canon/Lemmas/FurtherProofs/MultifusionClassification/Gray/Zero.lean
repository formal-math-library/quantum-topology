/-
The zero linear Gray category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Central
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.GrayCore

/-!
# The zero linear Gray category

The linear Gray category with one object, one 1-morphism and one 2-morphism between any two members
of the set of objects.

## Main definitions

* `FurtherProofs.GrayCategories.zeroGray`: the zero linear Gray category.
* `FurtherProofs.GrayCategories.zeroCat`: the same with the central functor from a braided
  category.
-/

universe w u v₁ u₁

open CategoryTheory HigherFusion

namespace FurtherProofs.GrayCategories

/-- The only 1-morphism of the zero linear Gray category. -/
structure ZeroArrow : Type u

instance : Category.{u} ZeroArrow.{u} where
  Hom _ _ := PUnit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

instance : Preadditive ZeroArrow.{u} where
  homGroup _ _ := inferInstanceAs (AddCommGroup PUnit)

variable (k : Type w) [Field k] (ι : Type)

instance : Linear k ZeroArrow.{u} where
  homModule _ _ := inferInstanceAs (Module k PUnit)

/-- The 2-category with one object, one 1-morphism and one 2-morphism. -/
abbrev zeroCore : TwoCatCore.{w, u} k where
  Obj := PUnit
  Hom _ _ := ZeroArrow
  homFinite _ _ := ⟨fun _ _ => inferInstanceAs (Module.Finite k PUnit)⟩
  one _ := ⟨⟩
  mul _ _ := ⟨⟩
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl
  left _ _ _ _ := ⟨⟩
  right _ _ := ⟨⟩
  left_id _ _ := rfl
  left_comp _ _ _ _ _ _ := rfl
  right_id _ _ := rfl
  right_comp _ _ _ := rfl
  left_add _ _ _ _ _ := rfl
  left_smul _ _ _ _ _ := rfl
  right_add _ _ _ := rfl
  right_smul _ _ _ := rfl
  exchange _ _ := rfl
  one_left _ := HEq.rfl
  right_one _ := HEq.rfl
  mul_left _ _ _ _ _ := HEq.rfl
  right_mul _ _ _ := HEq.rfl
  left_right _ _ _ _ _ := HEq.rfl

/-- The zero linear Gray category. -/
def zeroGray : LinearGrayCat.{w, u} k ι :=
  GrayBox.toGrayCat <| GrayCore.toGrayBox
    { hom := fun _ _ => zeroCore k
      unit := fun _ => ⟨⟩
      tensor := fun _ _ => ⟨⟩
      box := fun _ _ => ⟨⟩
      map := fun _ _ => ⟨⟩
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ _ => rfl
      map_add_left := fun _ _ _ => rfl
      map_add_right := fun _ _ _ => rfl
      map_smul_left := fun _ _ _ => rfl
      map_smul_right := fun _ _ _ => rfl
      box_one := fun _ _ => rfl
      comp := fun _ _ _ _ => ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
      comp_natural := fun _ _ _ _ => rfl
      comp_assoc := fun _ _ _ _ _ _ => rfl
      comp_one_left := fun _ _ _ => rfl
      comp_one_right := fun _ _ _ => rfl
      unit_map := fun _ => rfl
      map_unit := fun _ => rfl
      map_assoc := fun _ _ _ => rfl
      comp_tensor := fun _ _ _ _ _ _ => rfl }

variable (E : Type u₁) [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

/-- All 2-morphisms between two 1-morphisms of the zero linear Gray category are equal. -/
theorem eq_of_zeroGray {k : Type w} [Field k] {ι : Type} {i j : ι}
    {x y : (zeroGray.{w, u} k ι).hom i j} {f g : x ⟶ y} (θ κ : f ⟶ g) : θ = κ := rfl

/-- The only functor to the endomorphisms of a unit of the zero linear Gray category. -/
def zeroFunctor (i : ι) : E ⥤ (zeroGray.{w, u} k ι).EndUnit i where
  obj _ := ZeroArrow.mk
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

instance (i : ι) : (zeroFunctor.{w, u} k ι E i).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
      μIso := fun _ _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
      μIso_hom_natural_left := fun _ _ => rfl
      μIso_hom_natural_right := fun _ _ => rfl
      associativity := fun _ _ _ => rfl
      left_unitality := fun _ => rfl
      right_unitality := fun _ => rfl }
  braided _ _ := rfl

/-- The zero linear Gray category with the central functor from a braided category. -/
def zeroCat : CentralCat.{w, u} k ι E where
  toGrayCat := zeroGray k ι
  central :=
    { fn := zeroFunctor k ι E
      linear := fun _ => ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩
      halfBraiding := fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
      natural := fun _ _ _ _ _ _ => rfl
      tensor := fun _ _ _ _ _ _ => rfl
      natural_hom := fun _ _ _ _ => rfl
      monoidal := fun _ _ _ _ _ => rfl }

end FurtherProofs.GrayCategories
