/-
Endomorphisms of an algebra as a bimodule over itself.
-/
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Endomorphisms of an algebra as a bimodule

A full and faithful monoidal functor keeps the endomorphisms of an algebra as a bimodule over
itself.

* `FurtherTheory.RTDefect.IsBimoduleEnd A g`: the endomorphism `g` commutes with both actions.
* `FurtherTheory.RTDefect.isBimoduleEnd_conj_iff`: its image under a functor.
-/

open CategoryTheory MonoidalCategory MonObj

universe v₁ v₂ u₁ u₂

namespace FurtherTheory.RTDefect

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The endomorphism `g` of the algebra `A` is one of bimodules. -/
def IsBimoduleEnd (A : Mon C) (g : A.X ⟶ A.X) : Prop :=
  A.X ◁ g ≫ μ = μ ≫ g ∧ g ▷ A.X ≫ μ = μ ≫ g

/-- Morphisms that commute with actions can be composed. -/
theorem action_comp {A X Y Z : C} {a : A ⊗ X ⟶ X} {b : A ⊗ Y ⟶ Y} {c : A ⊗ Z ⟶ Z} {f : X ⟶ Y}
    {g : Y ⟶ Z} (hf : A ◁ f ≫ b = a ≫ f) (hg : A ◁ g ≫ c = b ≫ g) :
    A ◁ (f ≫ g) ≫ c = a ≫ f ≫ g := by
  rw [whiskerLeft_comp_assoc, hg, reassoc_of% hf]

theorem IsBimoduleEnd.comp {A : Mon C} {f g : A.X ⟶ A.X} (hf : IsBimoduleEnd A f)
    (hg : IsBimoduleEnd A g) : IsBimoduleEnd A (f ≫ g) :=
  ⟨action_comp hf.1 hg.1, by rw [comp_whiskerRight_assoc, hg.2, reassoc_of% hf.2]⟩

/-- A faithful functor carries bimodule endomorphisms to such, and only those. -/
theorem isBimoduleEnd_conj_iff (F : C ⥤ D) [F.Monoidal] [F.Faithful] {A : Mon D} {B : Mon C}
    (φ : A ≅ F.mapMon.obj B) (g : B.X ⟶ B.X) :
    IsBimoduleEnd A (φ.hom.hom ≫ F.map g ≫ φ.inv.hom) ↔ IsBimoduleEnd B g := by
  let e : A.X ≅ F.obj B.X := (Mon.forget D).mapIso φ
  have hμ : μ[A.X] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ Functor.LaxMonoidal.μ F _ _ ≫ F.map μ[B.X] :=
    IsMonHom.mul_hom φ.hom.hom
  have key {u v : A.X ⊗ A.X ⟶ A.X} {a b : B.X ⊗ B.X ⟶ B.X}
      (hu : (e.inv ⊗ₘ e.inv) ≫ u ≫ e.hom = Functor.LaxMonoidal.μ F _ _ ≫ F.map a)
      (hv : (e.inv ⊗ₘ e.inv) ≫ v ≫ e.hom = Functor.LaxMonoidal.μ F _ _ ≫ F.map b) :
      u = v ↔ a = b := by
    rw [← F.map_injective.eq_iff, ← cancel_epi (Functor.LaxMonoidal.μ F _ _), ← hu, ← hv,
      cancel_epi, cancel_mono]
  have hr : (e.inv ⊗ₘ e.inv) ≫ (μ[A.X] ≫ e.hom ≫ F.map g ≫ e.inv) ≫ e.hom =
      Functor.LaxMonoidal.μ F _ _ ≫ F.map (μ[B.X] ≫ g) := by
    simp [reassoc_of% hμ]
  refine and_congr (key ?_ hr) (key ?_ hr)
  · change (e.inv ⊗ₘ e.inv) ≫ (A.X ◁ (e.hom ≫ F.map g ≫ e.inv) ≫ μ) ≫ e.hom = _
    rw [Category.assoc, hμ, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp
  · change (e.inv ⊗ₘ e.inv) ≫ ((e.hom ≫ F.map g ≫ e.inv) ▷ A.X ≫ μ) ≫ e.hom = _
    rw [Category.assoc, hμ, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp

end FurtherTheory.RTDefect
