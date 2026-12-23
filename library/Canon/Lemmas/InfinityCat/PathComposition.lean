/-
Paths of morphisms composed with morphisms.
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Topology.Path

/-!
# Paths of morphisms composed with morphisms

Let `C` be a category with spaces of morphisms and continuous composition.

* `FactorizationHomology.Bridge.ContinuousComp`: composition is continuous.
* `FactorizationHomology.Bridge.pathPostcomp`, `pathPrecomp`: a path of morphisms composed with a
  morphism on the right or on the left.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge

universe vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]

variable (C) in
/-- Composition of morphisms is continuous. -/
abbrev ContinuousComp : Prop :=
  ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2

/-- A path of morphisms composed with a morphism on the right. -/
def pathPostcomp (hC : ContinuousComp C) {X Y Z : C} {a a' : X ⟶ Y} (α : Path a a') (g : Y ⟶ Z)
    {h h' : X ⟶ Z} (w : a ≫ g = h) (w' : a' ≫ g = h') : Path h h' :=
  (α.map ((hC X Y Z).comp (continuous_id.prodMk continuous_const) :
    Continuous fun x : X ⟶ Y => x ≫ g)).cast w.symm w'.symm

/-- A path of morphisms composed with a morphism on the left. -/
def pathPrecomp (hC : ContinuousComp C) {X Y Z : C} (f : X ⟶ Y) {g g' : Y ⟶ Z} (β : Path g g')
    {h h' : X ⟶ Z} (w : f ≫ g = h) (w' : f ≫ g' = h') : Path h h' :=
  (β.map ((hC X Y Z).comp (continuous_const.prodMk continuous_id) :
    Continuous fun y : Y ⟶ Z => f ≫ y)).cast w.symm w'.symm

theorem pathPostcomp_apply (hC : ContinuousComp C) {X Y Z : C} {a a' : X ⟶ Y} (α : Path a a')
    (g : Y ⟶ Z) {h h' : X ⟶ Z} (w : a ≫ g = h) (w' : a' ≫ g = h') (t : unitInterval) :
    pathPostcomp hC α g w w' t = α t ≫ g :=
  rfl

theorem pathPrecomp_apply (hC : ContinuousComp C) {X Y Z : C} (f : X ⟶ Y) {g g' : Y ⟶ Z}
    (β : Path g g') {h h' : X ⟶ Z} (w : f ≫ g = h) (w' : f ≫ g' = h') (t : unitInterval) :
    pathPrecomp hC f β w w' t = f ≫ β t :=
  rfl

end FactorizationHomology.Bridge

end
