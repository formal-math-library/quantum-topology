/-
Monoidal functors on actions of algebras.
-/
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Monoidal functors on actions

A monoidal functor carries an algebra with an action on an object, and a linear section of the
action, to such.  It carries the action of the endomorphisms of an object with a dual to one.

* `FurtherProofs.MultifusionClassification.map_action`,
  `FurtherProofs.MultifusionClassification.map_section`: actions and their sections.
* `FurtherProofs.MultifusionClassification.map_dual`: the endomorphisms of an object.
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace FurtherProofs.MultifusionClassification

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] (J : C ⥤ D) [J.Monoidal] {a m : C} {q : a ⊗ a ⟶ a} {e : a ⊗ m ⟶ m}
  {s : m ⟶ a ⊗ m}

/-- A monoidal functor on the action of an algebra. -/
theorem map_action (h : q ▷ m ≫ e = (α_ a a m).hom ≫ a ◁ e ≫ e) :
    (μ J a a ≫ J.map q) ▷ J.obj m ≫ μ J a m ≫ J.map e =
      (α_ _ _ _).hom ≫ J.obj a ◁ (μ J a m ≫ J.map e) ≫ μ J a m ≫ J.map e := by
  have h' := congrArg J.map h
  simp only [Functor.map_comp] at h'
  rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, h',
    Functor.LaxMonoidal.associativity_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, μ_natural_right_assoc]

/-- A monoidal functor on a linear section of an action. -/
theorem map_section (h : e ≫ s = a ◁ s ≫ (α_ a a m).inv ≫ q ▷ m) :
    (μ J a m ≫ J.map e) ≫ J.map s ≫ δ J a m =
      J.obj a ◁ (J.map s ≫ δ J a m) ≫ (α_ _ _ _).inv ≫ (μ J a a ≫ J.map q) ▷ J.obj m := by
  have h' := congrArg J.map h
  simp only [Functor.map_comp] at h'
  rw [← cancel_mono (μ J a m)]
  simp only [Category.assoc, comp_whiskerRight, Functor.Monoidal.δ_μ, Category.comp_id,
    μ_natural_left, h', MonoidalCategory.whiskerLeft_comp]
  rw [← Functor.LaxMonoidal.associativity_inv_assoc, Functor.Monoidal.whiskerLeft_δ_μ_assoc,
    μ_natural_right_assoc]

variable (m) (m' : C) [ExactPairing m m']

/-- A monoidal functor on the action of the endomorphisms of an object: the unit. -/
theorem map_dual_unit : (ε J ≫ J.map (η_ m m')) ▷ J.obj m ≫ μ J (m ⊗ m') m ≫
    J.map ((α_ m m' m).hom ≫ m ◁ ε_ m m' ≫ (ρ_ m).hom) = (λ_ _).hom := by
  rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← J.map_comp,
    ExactPairing.evaluation_coevaluation_assoc]
  simp

/-- A monoidal functor on the action of the endomorphisms of an object. -/
theorem map_dual : μ J m m' ▷ J.obj m ≫ μ J (m ⊗ m') m ≫
    J.map ((α_ m m' m).hom ≫ m ◁ ε_ m m' ≫ (ρ_ m).hom) =
      (α_ _ _ _).hom ≫ J.obj m ◁ (μ J m' m ≫ J.map (ε_ m m') ≫ η J) ≫ (ρ_ _).hom := by
  rw [J.map_comp, Functor.LaxMonoidal.associativity_assoc]
  simp

/-- A monoidal functor on a morphism to an object with a dual. -/
theorem map_homEquiv (e : a ⊗ m ⟶ m) : J.map (tensorRightHomEquiv a m m' m e) ▷ J.obj m ≫
    μ J (m ⊗ m') m ≫ J.map ((α_ m m' m).hom ≫ m ◁ ε_ m m' ≫ (ρ_ m).hom) = μ J a m ≫ J.map e := by
  rw [μ_natural_left_assoc, ← J.map_comp]
  exact congrArg (μ J a m ≫ J.map ·) ((tensorRightHomEquiv a m m' m).left_inv e)

end FurtherProofs.MultifusionClassification
