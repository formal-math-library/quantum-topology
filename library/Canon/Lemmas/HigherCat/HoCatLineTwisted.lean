import Canon.Lemmas.CategoryTheory.BraidedTensorator
import Canon.Lemmas.HigherCat.HoCatLine

/-!
# A second symmetric monoidal structure on the homotopy category of the lines

The homotopy category of the even and odd lines carries the symmetric monoidal structure
`lineSymmetric` of the commutative monoid of the lines, in which the associativity constraint,
the unit constraints and the symmetry are transport isomorphisms. This file builds a second
symmetric monoidal structure with the same tensor product of objects and of morphisms in which
they are not: the associativity constraint of three lines has the degree of the third line as
its sign, the left unit constraint of a line has its degree as its sign, and the symmetry of
two lines has the sum of their degrees as its sign. The two structures are isomorphic: the
identity functor has a braided monoidal structure from the first to the second, whose
comparison of the tensor products of `X` and `Y` has sign `1` exactly when `X` is even and `Y`
is odd.

## Main definitions and results

* `HigherCat.lineLoopIso`, `HigherCat.lineSignedIso`: isomorphisms of lines with a given sign.
* `HigherCat.lineTwistedMonoidal`, `HigherCat.lineTwistedSymmetric`: the second structure.
* `HigherCat.lineTwistIso`, `HigherCat.lineTwistUnitIso`: the comparison of the two tensor
  products and of the two units.
* `HigherCat.nonempty_braided_id_lineTwisted`: the identity functor is braided monoidal from
  the structure of the commutative monoid of the lines to the second structure.
-/

namespace HigherCat

open CategoryTheory MonoidalCategory Simplicial Opposite NUpleSimplicialSpace

/-- The automorphism of a line with a given sign, as an isomorphism: it is its own inverse. -/
noncomputable def lineLoopIso (p : hoCat (lineGamma.obj (1 : ℕ))) (s : ZMod 2) : p ≅ p where
  hom := lineLoop p s
  inv := lineLoop p s
  hom_inv_id := lineHom_ext (by
    rw [lineSgn_comp, lineSgn_lineLoop, lineSgn_id]
    exact CharTwo.add_self_eq_zero _)
  inv_hom_id := lineHom_ext (by
    rw [lineSgn_comp, lineSgn_lineLoop, lineSgn_id]
    exact CharTwo.add_self_eq_zero _)

/-- The sign of the automorphism with a given sign. -/
theorem lineSgn_lineLoopIso_hom (p : hoCat (lineGamma.obj (1 : ℕ))) (s : ZMod 2) :
    lineSgn 0 (lineLoopIso p s).hom = s :=
  lineSgn_lineLoop p s

/-- The sign of the inverse of the automorphism with a given sign. -/
theorem lineSgn_lineLoopIso_inv (p : hoCat (lineGamma.obj (1 : ℕ))) (s : ZMod 2) :
    lineSgn 0 (lineLoopIso p s).inv = s :=
  lineSgn_lineLoop p s

/-- The isomorphism between two equal lines with a given sign: the transport isomorphism
followed by the automorphism with that sign. -/
noncomputable def lineSignedIso {p q : hoCat (lineGamma.obj (1 : ℕ))} (h : p = q) (s : ZMod 2) :
    p ≅ q :=
  eqToIso h ≪≫ lineLoopIso q s

/-- The sign of the isomorphism with a given sign. -/
theorem lineSgn_lineSignedIso_hom {p q : hoCat (lineGamma.obj (1 : ℕ))} (h : p = q)
    (s : ZMod 2) : lineSgn 0 (lineSignedIso h s).hom = s := by
  unfold lineSignedIso
  rw [Iso.trans_hom, lineSgn_comp, lineSgn_eqToIso_hom, lineSgn_lineLoopIso_hom, zero_add]

/-- The sign of the inverse of the isomorphism with a given sign. -/
theorem lineSgn_lineSignedIso_inv {p q : hoCat (lineGamma.obj (1 : ℕ))} (h : p = q)
    (s : ZMod 2) : lineSgn 0 (lineSignedIso h s).inv = s := by
  unfold lineSignedIso
  rw [Iso.trans_inv, lineSgn_comp, lineSgn_eqToIso_inv, lineSgn_lineLoopIso_inv, add_zero]

/-- A second tensor product structure on the homotopy category of the lines, with the tensor
product of `lineMonoidalStruct` and other constraints: the associativity constraint of three
lines has the degree of the third line as its sign, and the left unit constraint of a line has
its degree as its sign. -/
@[instance_reducible]
noncomputable def lineTwistedStruct :
    MonoidalCategoryStruct (hoCat (lineGamma.obj (1 : ℕ))) where
  tensorObj p q := lineObj (lineEl p + lineEl q)
  whiskerLeft p _ _ f := lineTensorHom (𝟙 p) f
  whiskerRight f q := lineTensorHom f (𝟙 q)
  tensorHom f g := lineTensorHom f g
  tensorUnit := lineObj 0
  associator p q r :=
    lineSignedIso (congrArg lineObj (add_assoc (lineEl p) (lineEl q) (lineEl r))) (lineDeg r)
  leftUnitor p := lineSignedIso (congrArg lineObj (zero_add (lineEl p))) (lineDeg p)
  rightUnitor p := eqToIso (congrArg lineObj (add_zero (lineEl p)))

section Struct

attribute [local instance] lineTwistedStruct

variable {p p' q q' : hoCat (lineGamma.obj (1 : ℕ))}

/-- In the second structure the sign of a tensor product of morphisms is the sum of the
signs. -/
theorem lineSgn_twisted_tensorHom (f : p ⟶ p') (g : q ⟶ q') :
    lineSgn 0 (f ⊗ₘ g) = lineSgn 0 f + lineSgn 0 g :=
  lineSgn_lineTensorHom f g

/-- In the second structure tensoring with a line on the left does not change the sign of a
morphism. -/
theorem lineSgn_twisted_whiskerLeft (p : hoCat (lineGamma.obj (1 : ℕ))) (g : q ⟶ q') :
    lineSgn 0 (p ◁ g) = lineSgn 0 g :=
  (lineSgn_lineTensorHom (𝟙 p) g).trans (by rw [lineSgn_id, zero_add])

/-- In the second structure tensoring with a line on the right does not change the sign of a
morphism. -/
theorem lineSgn_twisted_whiskerRight (f : p ⟶ p') (q : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (f ▷ q) = lineSgn 0 f :=
  (lineSgn_lineTensorHom f (𝟙 q)).trans (by rw [lineSgn_id, add_zero])

/-- The sign of the associativity constraint of the second structure is the degree of the
third line. -/
theorem lineSgn_twisted_associator_hom (p q r : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (α_ p q r).hom = lineDeg r :=
  lineSgn_lineSignedIso_hom _ _

/-- The sign of the inverse of the associativity constraint of the second structure is the
degree of the third line. -/
theorem lineSgn_twisted_associator_inv (p q r : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (α_ p q r).inv = lineDeg r :=
  lineSgn_lineSignedIso_inv _ _

/-- The sign of the left unit constraint of the second structure is the degree of the line. -/
theorem lineSgn_twisted_leftUnitor_hom (p : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (λ_ p).hom = lineDeg p :=
  lineSgn_lineSignedIso_hom _ _

/-- The right unit constraint of the second structure has sign `0`. -/
theorem lineSgn_twisted_rightUnitor_hom (p : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (ρ_ p).hom = 0 :=
  lineSgn_eqToHom 0 (congrArg lineObj (add_zero (lineEl p)))

/-- In the second structure the degree of a tensor product of lines is the sum of the
degrees. -/
theorem lineDeg_twisted_tensorObj (p q : hoCat (lineGamma.obj (1 : ℕ))) :
    lineDeg (p ⊗ q) = lineDeg p + lineDeg q :=
  rfl

/-- The unit of the second structure is the even line. -/
theorem lineDeg_twisted_tensorUnit : lineDeg (𝟙_ (hoCat (lineGamma.obj (1 : ℕ)))) = 0 :=
  rfl

end Struct

/-- The second monoidal structure of the homotopy category of the lines. -/
@[instance_reducible]
noncomputable def lineTwistedMonoidal : MonoidalCategory (hoCat (lineGamma.obj (1 : ℕ))) :=
  { lineTwistedStruct with
    tensorHom_def := fun f g => lineHom_ext (by
      simp [lineSgn_twisted_tensorHom, lineSgn_twisted_whiskerLeft,
        lineSgn_twisted_whiskerRight, lineSgn_comp])
    id_tensorHom_id := fun p q => lineHom_ext (by
      simp [lineSgn_twisted_tensorHom, lineSgn_id])
    tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => lineHom_ext (by
      simp only [lineSgn_twisted_tensorHom, lineSgn_comp]
      exact add_add_add_comm _ _ _ _)
    whiskerLeft_id := fun p q => lineHom_ext (by
      simp [lineSgn_twisted_whiskerLeft, lineSgn_id])
    id_whiskerRight := fun p q => lineHom_ext (by
      simp [lineSgn_twisted_whiskerRight, lineSgn_id])
    associator_naturality := fun {p₁ p₂ p₃ q₁ q₂ q₃} f₁ f₂ f₃ => by
      obtain rfl := eq_of_lineHom f₃
      exact lineHom_ext (by
        simp only [lineSgn_twisted_tensorHom, lineSgn_comp, lineSgn_twisted_associator_hom]
        ring)
    leftUnitor_naturality := fun {p q} f => by
      obtain rfl := eq_of_lineHom f
      exact lineHom_ext (by
        simp only [lineSgn_twisted_whiskerLeft, lineSgn_comp, lineSgn_twisted_leftUnitor_hom]
        ring)
    rightUnitor_naturality := fun f => lineHom_ext (by
      simp [lineSgn_twisted_whiskerRight, lineSgn_comp, lineSgn_twisted_rightUnitor_hom])
    pentagon := fun p q r t => lineHom_ext (by
      simp only [lineSgn_twisted_whiskerLeft, lineSgn_twisted_whiskerRight, lineSgn_comp,
        lineSgn_twisted_associator_hom, lineDeg_twisted_tensorObj]
      ring)
    triangle := fun p q => lineHom_ext (by
      simp only [lineSgn_twisted_whiskerLeft, lineSgn_twisted_whiskerRight, lineSgn_comp,
        lineSgn_twisted_associator_hom, lineSgn_twisted_leftUnitor_hom,
        lineSgn_twisted_rightUnitor_hom]
      exact CharTwo.add_self_eq_zero _) }

section Braiding

attribute [local instance] lineTwistedMonoidal

/-- The symmetry of the second monoidal structure: its sign is the sum of the degrees of the
two lines, so that it exchanges the even and the odd line with sign `1` and two odd lines with
sign `0`. -/
noncomputable def lineTwistedBraiding (p q : hoCat (lineGamma.obj (1 : ℕ))) : p ⊗ q ≅ q ⊗ p :=
  lineSignedIso (congrArg lineObj (add_comm (lineEl p) (lineEl q))) (lineDeg p + lineDeg q)

/-- The sign of the symmetry of the second monoidal structure. -/
theorem lineSgn_lineTwistedBraiding_hom (p q : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (lineTwistedBraiding p q).hom = lineDeg p + lineDeg q :=
  lineSgn_lineSignedIso_hom _ _

/-- The second symmetric monoidal structure of the homotopy category of the lines. -/
@[instance_reducible]
noncomputable def lineTwistedSymmetric : SymmetricCategory (hoCat (lineGamma.obj (1 : ℕ))) where
  braiding := lineTwistedBraiding
  braiding_naturality_right p _ _ f := by
    obtain rfl := eq_of_lineHom f
    exact lineHom_ext (by
      simp only [lineSgn_twisted_whiskerLeft, lineSgn_twisted_whiskerRight, lineSgn_comp,
        lineSgn_lineTwistedBraiding_hom]
      exact add_comm _ _)
  braiding_naturality_left f p := by
    obtain rfl := eq_of_lineHom f
    exact lineHom_ext (by
      simp only [lineSgn_twisted_whiskerLeft, lineSgn_twisted_whiskerRight, lineSgn_comp,
        lineSgn_lineTwistedBraiding_hom]
      exact add_comm _ _)
  hexagon_forward p q r := lineHom_ext (by
    simp only [lineSgn_twisted_whiskerLeft, lineSgn_twisted_whiskerRight, lineSgn_comp,
      lineSgn_lineTwistedBraiding_hom, lineSgn_twisted_associator_hom,
      lineDeg_twisted_tensorObj]
    ring)
  hexagon_reverse p q r := lineHom_ext (by
    simp only [lineSgn_twisted_whiskerLeft, lineSgn_twisted_whiskerRight, lineSgn_comp,
      lineSgn_lineTwistedBraiding_hom, lineSgn_twisted_associator_inv,
      lineDeg_twisted_tensorObj]
    ring)
  symmetry p q := lineHom_ext (by
    simp only [lineSgn_comp, lineSgn_lineTwistedBraiding_hom, lineSgn_id]
    have key : ∀ a b : ZMod 2, a + b + (b + a) = 0 := by decide
    exact key _ _)

end Braiding

/-- The sign of the symmetry of the second symmetric monoidal structure is the sum of the
degrees. -/
theorem lineSgn_twisted_braiding_hom (p q : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (@BraidedCategory.braiding _ _ lineTwistedMonoidal
      lineTwistedSymmetric.toBraidedCategory p q).hom = lineDeg p + lineDeg q :=
  lineSgn_lineTwistedBraiding_hom p q

/-- The comparison of the tensor products of two lines in the second monoidal structure and in
the structure of the commutative monoid of the lines: the automorphism of the line whose degree
is the sum of the degrees that has sign `1` when the first line is even and the second is odd,
and sign `0` otherwise. -/
noncomputable def lineTwistIso (X Y : hoCat (lineGamma.obj (1 : ℕ))) :
    @tensorObj _ _ lineTwistedStruct X Y ≅ @tensorObj _ _ lineMonoidalStruct X Y :=
  lineLoopIso (lineObj (lineEl X + lineEl Y)) ((1 + lineDeg X) * lineDeg Y)

/-- The sign of the comparison of the two tensor products. -/
theorem lineSgn_lineTwistIso_hom (X Y : hoCat (lineGamma.obj (1 : ℕ))) :
    lineSgn 0 (lineTwistIso X Y).hom = (1 + lineDeg X) * lineDeg Y :=
  lineSgn_lineLoop _ _

/-- The comparison of the units of the second monoidal structure and of the structure of the
commutative monoid of the lines: both are the even line. -/
noncomputable def lineTwistUnitIso :
    @tensorUnit _ _ lineTwistedStruct ≅ @tensorUnit _ _ lineMonoidalStruct :=
  Iso.refl (lineObj 0)

/-- The comparison of the two units has sign `0`. -/
theorem lineSgn_lineTwistUnitIso_hom : lineSgn 0 lineTwistUnitIso.hom = 0 :=
  lineSgn_id 0 _

/-- The identity functor of the homotopy category of the lines has a braided monoidal structure
from the structure of the commutative monoid of the lines to the second structure. -/
theorem nonempty_braided_id_lineTwisted :
    Nonempty (@Functor.Braided _ _ lineMonoidal lineSymmetric.toBraidedCategory _ _
      lineTwistedMonoidal lineTwistedSymmetric.toBraidedCategory
      (𝟭 (hoCat (lineGamma.obj (1 : ℕ))))) := by
  refine @Functor.nonempty_braided_of_tensorator _ _ lineMonoidal
    lineSymmetric.toBraidedCategory _ _ lineTwistedMonoidal lineTwistedSymmetric.toBraidedCategory
    (𝟭 _) lineTwistIso lineTwistUnitIso ?_ ?_ ?_ ?_
  · intro X X' Y Y' f g
    obtain rfl := eq_of_lineHom f
    obtain rfl := eq_of_lineHom g
    refine lineHom_ext ?_
    simp only [Functor.id_map, lineSgn_comp, lineSgn_twisted_tensorHom, lineSgn_tensorHom,
      lineSgn_lineTwistIso_hom]
    ring
  · intro X Y Z
    refine lineHom_ext ?_
    simp only [Functor.id_map, Functor.id_obj, lineSgn_comp, lineSgn_twisted_whiskerLeft,
      lineSgn_twisted_whiskerRight, lineSgn_twisted_associator_hom, lineSgn_associator_hom,
      lineSgn_lineTwistIso_hom, lineDeg_tensorObj]
    have key : ∀ a b c : ZMod 2,
        (1 + a) * b + ((1 + (a + b)) * c + 0) = c + ((1 + b) * c + (1 + a) * (b + c)) := by
      decide
    exact key _ _ _
  · intro X
    refine lineHom_ext ?_
    simp only [Functor.id_map, Functor.id_obj, lineSgn_comp, lineSgn_twisted_whiskerRight,
      lineSgn_twisted_leftUnitor_hom, lineSgn_leftUnitor_hom, lineSgn_lineTwistIso_hom,
      lineSgn_lineTwistUnitIso_hom]
    have h0 : lineDeg (@tensorUnit _ _ lineMonoidalStruct) = 0 := rfl
    rw [h0]
    ring
  · intro X Y
    refine lineHom_ext ?_
    simp only [Functor.id_map, Functor.id_obj, lineSgn_comp, lineSgn_lineTwistIso_hom,
      lineSgn_twisted_braiding_hom, lineSgn_braiding_hom]
    have key : ∀ a b : ZMod 2, (1 + a) * b + 0 = a + b + (1 + b) * a := by decide
    exact key _ _

end HigherCat
