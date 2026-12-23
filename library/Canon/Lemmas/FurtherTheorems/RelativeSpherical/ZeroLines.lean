/-
Lines over the zero ring, and categories without objects of generic degree.
-/
import Canon.Lemmas.TensorCat.PointedFiber
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.RelativeModular.Spherical.BasicData
import Mathlib.Algebra.Field.Rat
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Categories without generic simple objects

The lines over the zero ring indexed by the integers are a pivotal category, linear over the
rationals, in which all morphisms are zero. When there are no objects of the degrees outside a set,
the empty family has basic data and generates them.

## Main results

* `FurtherTheorems.RelativeSpherical.Null`: the lines over the zero ring.
* `FurtherTheorems.RelativeSpherical.exists_basicData_of_not`: the empty family.
-/

namespace FurtherTheorems.RelativeSpherical

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

/-- When there are no objects of the degrees outside a set, the empty family has basic data and
generates them. -/
theorem exists_basicData_of_not (k : Type*) [CommRing k] {C : Type*} [Category* C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {G : Type*}
    {𝒞 : G → ObjectProperty C} {X : Set G} (h : ∀ g, g ∉ X → ∀ V, ¬𝒞 g V) (A : ObjectProperty C) :
    ∃ (I : Type*) (V : I → C), (∀ i, A (V i)) ∧ Nonempty (FurtherTheory.BasicData k V) ∧
      ∀ g, g ∉ X → {i | 𝒞 g (V i)}.Finite ∧ ∀ W : C, 𝒞 g W →
        ∃ (n : ℕ) (s : Fin n → {i | 𝒞 g (V i)}) (b : Bicone fun q => V (s q)),
          b.pt = W ∧ Nonempty b.IsBilimit :=
  ⟨PEmpty, PEmpty.elim, fun i => i.elim,
    ⟨⟨id, fun _ => rfl, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩⟩,
    fun g hg => ⟨Set.toFinite _, fun W hW => (h g hg W hW).elim⟩⟩

/-- A category in which all morphisms are zero: lines over the zero ring. -/
abbrev Null : Type := Pointed (trivialBicharacter ℤ PUnit.{1})

/-- All morphisms of `Null` agree. -/
theorem null_hom_eq {x y : Null} (f g : x ⟶ y) : f = g :=
  Pointed.hom_ext (Subsingleton.elim _ _)

/-- The category `Null` is linear over the rationals. -/
@[reducible] def nullLinear : Linear ℚ Null where
  homModule _ _ :=
    { smul := fun _ f => f
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => null_hom_eq _ _
      add_smul := fun _ _ _ => null_hom_eq _ _
      zero_smul := fun _ => null_hom_eq _ _ }
  smul_comp _ _ _ _ _ _ := null_hom_eq _ _
  comp_smul _ _ _ _ _ _ := null_hom_eq _ _

/-- The trivial pivotal structure of `Null`. -/
noncomputable abbrev nullPivotal : PivotalCategoryB Null :=
  Pointed.pivotalOfCharacter (fun _ => 1) fun _ _ => (mul_one 1).symm

/-- The tensor product of `Null` is linear over the rationals. -/
theorem nullMonoidalLinear :
    letI := nullLinear
    MonoidalLinear ℚ Null := by
  let _ := nullLinear
  exact ⟨fun _ _ _ _ _ => null_hom_eq _ _, fun _ _ _ _ _ => null_hom_eq _ _⟩

end FurtherTheorems.RelativeSpherical
