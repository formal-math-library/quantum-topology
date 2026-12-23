import Canon.CategoryTheory.Bicategory.Semistrict.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Gray monoids with exactly one 2-morphism between any two 1-morphisms

Two monoids `Q` and `G` give a strict 2-category whose objects are the elements of `Q`, whose
1-morphisms between any two objects are the elements of `G`, and which has exactly one 2-morphism
between any two of them. All diagrams of 2-morphisms commute there, so the multiplication of `Q`
makes it a Gray monoid, while its 1-morphisms need not commute.

## Main definitions

* `Published2.GrayMonoid.Chaotic Q G`: the 2-category.
* `Published2.GrayMonoid.chaotic Q G`: the Gray monoid on it.
-/

namespace Published2.GrayMonoid

open CategoryTheory Bicategory

universe u

/-- The 2-category whose objects are the elements of `Q`, whose 1-morphisms between any two objects
are the elements of `G`, and which has exactly one 2-morphism between any two of them. -/
@[ext]
structure Chaotic (Q G : Type u) where
  /-- The element of an object. -/
  as : Q

variable (Q G : Type u) [Monoid G]

instance : Bicategory (Chaotic Q G) where
  Hom _ _ := Codiscrete G
  id _ := ⟨1⟩
  comp f g := ⟨f.as * g.as⟩
  whiskerLeft _ _ _ _ := ()
  whiskerRight _ _ := ()
  associator _ _ _ := Codiscrete.iso _ _
  leftUnitor _ := Codiscrete.iso _ _
  rightUnitor _ := Codiscrete.iso _ _

instance : Bicategory.Strict (Chaotic Q G) where
  id_comp f := congrArg Codiscrete.mk (one_mul f.as)
  comp_id f := congrArg Codiscrete.mk (mul_one f.as)
  assoc f g h := congrArg Codiscrete.mk (mul_assoc f.as g.as h.as)

/-- The Gray monoid on `Chaotic Q G`: the tensor product of objects is the multiplication of `Q`,
and tensoring with an object keeps the elements of the 1-morphisms. -/
def chaotic [Monoid Q] : SemistrictMonoidal (Chaotic Q G) where
  tensorObj x y := ⟨x.as * y.as⟩
  tensorUnit := ⟨1⟩
  tensorLeft _ _ _ := 𝟭 (Codiscrete G)
  tensorRight _ _ _ := 𝟭 (Codiscrete G)
  tensorLeft_id _ _ := rfl
  tensorLeft_comp _ _ _ _ _ _ := rfl
  tensorLeft_whiskerLeft _ _ _ _ _ _ _ _ := rfl
  tensorLeft_whiskerRight _ _ _ _ _ _ _ _ := rfl
  tensorRight_id _ _ := rfl
  tensorRight_comp _ _ _ _ _ _ := rfl
  tensorRight_whiskerLeft _ _ _ _ _ _ _ _ := rfl
  tensorRight_whiskerRight _ _ _ _ _ _ _ _ := rfl
  tensorObj_unit_left x := congrArg Chaotic.mk (one_mul x.as)
  tensorObj_unit_right x := congrArg Chaotic.mk (mul_one x.as)
  tensorObj_assoc x y z := congrArg Chaotic.mk (mul_assoc x.as y.as z.as)
  tensorLeft_unit _ _ := HEq.rfl
  tensorRight_unit _ _ := HEq.rfl
  tensorLeft_tensorLeft _ _ _ _ := HEq.rfl
  tensorRight_tensorRight _ _ _ _ := HEq.rfl
  tensorLeft_tensorRight _ _ _ _ := HEq.rfl
  interchange _ _ := Codiscrete.iso _ _
  interchange_id_left _ _ _ _ := rfl
  interchange_id_right _ _ := rfl
  interchange_comp_left _ _ _ := rfl
  interchange_comp_right _ _ _ := rfl
  interchange_naturality_left _ _ := rfl
  interchange_naturality_right _ _ _ _ := rfl
  interchange_tensorLeft _ _ _ _ _ _ _ := HEq.rfl
  interchange_tensorRight_tensorLeft _ _ _ _ _ _ _ := HEq.rfl
  interchange_tensorRight _ _ _ _ _ _ _ := HEq.rfl

end Published2.GrayMonoid
