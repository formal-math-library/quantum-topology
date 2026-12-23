/-
Evaluations with a linear section for monoidal functors between multifusion categories.
-/
import Canon.Lemmas.Ostrik.ModuleSection

/-!
# Evaluations with linear sections

A monoidal functor `F : C ⥤ D` of multifusion categories makes `D` a module category over `C`.  Let
`m` generate it, with the algebra `A` of internal endomorphisms, so that the morphisms
`F.obj X ⊗ m ⟶ m` are the morphisms `X ⟶ A`.  Averaging over `C` gives a section of the evaluation
`F.obj A ⊗ m ⟶ m` that is linear over `A`.

* `FurtherProofs.MultifusionClassification.exists_evaluation_section`: the evaluation and its
  section.
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace FurtherProofs.MultifusionClassification

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsMultifusion k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsMultifusion k D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]

include k in
/-- For a monoidal functor `F` of multifusion categories there are a generator `m` of the target,
its algebra `A` of internal endomorphisms and a linear section of the evaluation. -/
theorem exists_evaluation_section :
    ∃ (m : D) (A : C) (q : A ⊗ A ⟶ A) (e : F.obj A ⊗ m ⟶ m) (s : m ⟶ F.obj A ⊗ m),
      (∀ d : D, ∃ X : C, Nonempty (Retract d (F.obj X ⊗ m))) ∧
      (∀ X : C, Function.Bijective fun g : X ⟶ A => F.map g ▷ m ≫ e) ∧
      (μ F A A ≫ F.map q) ▷ m ≫ e = (α_ _ _ _).hom ≫ F.obj A ◁ e ≫ e ∧
      s ≫ e = 𝟙 m ∧
      e ≫ s = F.obj A ◁ s ≫ (α_ _ _ _).inv ≫ (μ F A A ≫ F.map q) ▷ m := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalPreadditive D := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k D := IsMultitensor.monoidalLinear
  have hreg : ActionLinear k D D :=
    { add_actionHomLeft := fun f g m => MonoidalPreadditive.add_whiskerRight f g
      actionHomRight_add := fun c _ _ f g => MonoidalPreadditive.whiskerLeft_add f g
      smul_actionHomLeft := fun r _ _ f m => MonoidalLinear.smul_whiskerRight r f m
      actionHomRight_smul := fun r c _ _ f => MonoidalLinear.whiskerLeft_smul c r f }
  let N := RestrictAlong F D
  have : IsFiniteAbelian k N := inferInstanceAs (IsFiniteAbelian k D)
  have : IsSemisimple N := inferInstanceAs (IsSemisimple D)
  obtain ⟨m, A, q, e, s, h₁, h₂, h₃, h₄, h₅⟩ : ∃ (m : D) (A : C) (q : A ⊗ A ⟶ A)
      (e : F.obj A ⊗ m ⟶ m) (s : m ⟶ F.obj A ⊗ m),
      (∀ d : D, ∃ X : C, Nonempty (Retract d (F.obj X ⊗ m))) ∧
      (∀ X : C, Function.Bijective fun g : X ⟶ A => F.map g ▷ m ≫ e) ∧
      F.map q ▷ m ≫ e = (δ F A A ▷ m ≫ (α_ _ _ _).hom) ≫ F.obj A ◁ e ≫ e ∧ s ≫ e = 𝟙 m ∧
      e ≫ s = F.obj A ◁ s ≫ ((α_ _ _ _).inv ≫ μ F A A ▷ m) ≫ F.map q ▷ m :=
    Ostrik.exists_module_section k C N
  exact ⟨m, A, q, e, s, h₁, h₂, by simp [h₃], h₄, by simp [h₅]⟩

end FurtherProofs.MultifusionClassification
