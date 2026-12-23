import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Sheaf theories with pullback, pushforward and base change

Let `S` be a cartesian monoidal category and `C` a monoidal category.  A contravariant strong
monoidal functor `F` from `S` to `C` attaches an object `F X` to every `X : S`, a pullback
`F Z ⟶ F X` to every `f : X ⟶ Z`, and an invertible exterior product `F X ⊗ F Z ⟶ F (X ⊗ Z)`.
We record what is needed in addition for correspondences to act: a functorial pushforward that
satisfies base change along cartesian squares and commutes with exterior products, and deduce
the first consequences.

## Main definitions

* `IntegralTransform.PushPull F`: pushforwards for `F` with base change and compatibility with
  exterior products.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open Functor.LaxMonoidal

noncomputable section

namespace IntegralTransform

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  (F : Sᵒᵖ ⥤ C) [F.Monoidal]

/-- The exterior product of `F` on two objects of `S`. -/
abbrev box (X Z : S) : F.obj (op X) ⊗ F.obj (op Z) ≅ F.obj (op (X ⊗ Z)) :=
  Functor.Monoidal.μIso F (op X) (op Z)

/-- The isomorphism of the unit of `C` with the value of `F` at the terminal object. -/
abbrev point : 𝟙_ C ≅ F.obj (op (𝟙_ S)) :=
  Functor.Monoidal.εIso F

/-- Pushforwards for the contravariant monoidal functor `F`: a morphism `F X ⟶ F Z` for every
`f : X ⟶ Z`, functorial in `f`, satisfying base change for every cartesian square and commuting
with exterior products in each variable. -/
structure PushPull where
  /-- The pushforward along a morphism. -/
  push {X Z : S} (f : X ⟶ Z) : F.obj (op X) ⟶ F.obj (op Z)
  push_id (X : S) : push (𝟙 X) = 𝟙 _
  push_comp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) : push (f ≫ g) = push f ≫ push g
  baseChange {P X Z Z' : S} {a : P ⟶ X} {b : P ⟶ Z'} {f : X ⟶ Z} {g : Z' ⟶ Z}
    (h : IsPullback a b f g) : push f ≫ F.map g.op = F.map a.op ≫ push b
  push_box_right {X Z : S} (f : X ⟶ Z) (W : S) :
    push f ▷ F.obj (op W) ≫ (box F Z W).hom = (box F X W).hom ≫ push (f ▷ W)
  push_box_left {X Z : S} (f : X ⟶ Z) (W : S) :
    F.obj (op W) ◁ push f ≫ (box F W Z).hom = (box F W X).hom ≫ push (W ◁ f)

variable {F}

/-- Pullback commutes with exterior products in the first variable. -/
@[reassoc]
theorem pull_box_right {X Z : S} (f : X ⟶ Z) (W : S) :
    F.map f.op ▷ F.obj (op W) ≫ (box F X W).hom = (box F Z W).hom ≫ F.map (f ▷ W).op :=
  μ_natural_left F f.op (op W)

/-- Pullback commutes with exterior products in the second variable. -/
@[reassoc]
theorem pull_box_left {X Z : S} (f : X ⟶ Z) (W : S) :
    F.obj (op W) ◁ F.map f.op ≫ (box F W X).hom = (box F W Z).hom ≫ F.map (W ◁ f).op :=
  μ_natural_right F (op W) f.op

omit [CartesianMonoidalCategory S] [MonoidalCategory C] [F.Monoidal] in
/-- Pullbacks along an isomorphism and along its inverse cancel. -/
@[reassoc]
theorem pull_inv_hom {X Z : S} (e : X ≅ Z) : F.map e.inv.op ≫ F.map e.hom.op = 𝟙 _ := by
  rw [← F.map_comp, ← op_comp, e.hom_inv_id, op_id, F.map_id]

/-- Exterior products are associative, read from the right bracketing to the left. -/
theorem box_assoc (X Y Z : S) :
    F.obj (op X) ◁ (box F Y Z).hom ≫ (box F X (Y ⊗ Z)).hom ≫ F.map (α_ X Y Z).hom.op =
      (α_ (F.obj (op X)) (F.obj (op Y)) (F.obj (op Z))).inv ≫
        (box F X Y).hom ▷ F.obj (op Z) ≫ (box F (X ⊗ Y) Z).hom := by
  have h := associativity F (op X) (op Y) (op Z)
  rw [Iso.eq_inv_comp]
  have e : F.map (α_ (op X) (op Y) (op Z)).hom ≫ F.map (α_ X Y Z).hom.op = 𝟙 _ := by
    rw [← F.map_comp]
    exact (congrArg F.map (Quiver.Hom.unop_inj (α_ X Y Z).hom_inv_id)).trans (F.map_id _)
  have h' := congrArg (fun t => t ≫ F.map (α_ X Y Z).hom.op) h
  simp only [Category.assoc] at h'
  rw [e] at h'
  exact h'.symm.trans ((_ ≫= Category.comp_id _))

/-- The exterior product with the value at the terminal object is the left unitor. -/
theorem box_point_left (X : S) :
    (point F).hom ▷ F.obj (op X) ≫ (box F (𝟙_ S) X).hom ≫ F.map (λ_ X).inv.op =
      (λ_ (F.obj (op X))).hom := by
  exact (left_unitality F (op X)).symm

/-- The exterior product with the value at the terminal object is the right unitor. -/
theorem box_point_right (X : S) :
    F.obj (op X) ◁ (point F).hom ≫ (box F X (𝟙_ S)).hom ≫ F.map (ρ_ X).inv.op =
      (ρ_ (F.obj (op X))).hom := by
  exact (right_unitality F (op X)).symm

namespace PushPull

variable (P : PushPull F)

/-- Pushforward along an isomorphism is pullback along its inverse. -/
theorem push_iso {X Z : S} (e : X ≅ Z) : P.push e.hom = F.map e.inv.op := by
  have h : IsPullback (𝟙 X) (𝟙 X) e.hom e.hom := IsPullback.of_horiz_isIso ⟨rfl⟩
  have h' := P.baseChange h
  rw [P.push_id, op_id, F.map_id, Category.id_comp] at h'
  calc P.push e.hom = P.push e.hom ≫ F.map e.hom.op ≫ F.map e.inv.op := by
        rw [← F.map_comp, ← op_comp, e.inv_hom_id, op_id, F.map_id, Category.comp_id]
    _ = F.map e.inv.op := by rw [← Category.assoc, h', Category.id_comp]

end PushPull

end IntegralTransform
