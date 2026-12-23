/-
Readings of bimodule categories carried along pseudofunctors.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.Reading
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Readings along pseudofunctors

A pseudofunctor that is fully faithful on the categories of 1-morphisms carries a reading of
bimodule categories in a bicategory to one in its target.

## Main definitions

* `FusionFieldTheory.Dualizable.TCReading.push`
-/

namespace FusionFieldTheory.Dualizable.TCReading

open CategoryTheory Bicategory TensorCat TensorCat.FinBimodCat

universe w w₁ v₁ u₁ w₂ v₂ u₂

variable {k : Type w} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂}
  [Bicategory.{w₂, v₂} B'] (R : TCReading k B) (F : Pseudofunctor B B')
  [∀ a b, (F.mapFunctor a b).Full] [∀ a b, (F.mapFunctor a b).Faithful]

/-- The reading carried along a pseudofunctor that is fully faithful on 1-morphisms. -/
noncomputable def push : TCReading k B' where
  pt C := F.obj (R.pt C)
  one M := F.map (R.one M)
  two f := F.map₂ (R.two f)
  two_id M := by rw [R.two_id, F.map₂_id]
  two_comp f g := by rw [R.two_comp, F.map₂_comp]
  two_eq_iff {C D M N f g} :=
    (F.mapFunctor (R.pt C) (R.pt D)).map_injective.eq_iff.trans R.two_eq_iff
  exists_two {C D M N} φ := by
    obtain ⟨ψ, hψ⟩ := (F.mapFunctor (R.pt C) (R.pt D)).map_surjective φ
    obtain ⟨f, rfl⟩ := R.exists_two ψ
    exact ⟨f, hψ⟩
  unit C := (F.mapFunctor (R.pt C) (R.pt C)).mapIso (R.unit C) ≪≫ F.mapId _
  comp {C _ E _ _ _} c :=
    (F.mapComp _ _).symm ≪≫ (F.mapFunctor (R.pt C) (R.pt E)).mapIso (R.comp c)
  comp_natural {C D E M M' N N' P P' c c' f g h} e := by
    have n := congrArg F.map₂ (R.comp_natural e)
    simp only [F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right, Category.assoc] at n
    change (F.map₂ (R.two f) ▷ F.map (R.one N) ≫ F.map (R.one M') ◁ F.map₂ (R.two g)) ≫
        (F.mapComp (R.one M') (R.one N')).inv ≫ F.map₂ (R.comp c').hom =
      ((F.mapComp (R.one M) (R.one N)).inv ≫ F.map₂ (R.comp c).hom) ≫ F.map₂ (R.two h)
    rw [← cancel_epi (F.mapComp (R.one M) (R.one N)).hom]
    simpa using n

end FusionFieldTheory.Dualizable.TCReading
