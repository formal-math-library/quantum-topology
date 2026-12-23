/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Undoing an endomorphism on classes

An endomorphism which is bijective on finite-dimensional classes need not be invertible, but some
endomorphism undoes it on classes: the inverse of an invertible linear map lies in every algebra
that contains the map. So a comparison of modules known only on classes can be removed.

## Main results

* `LanglandsSatake.exists_endo_map_comp_eq_id`
* `LanglandsSatake.exists_hom_undo`: the two comparisons of an exchange removed at once.
-/

universe w v u

open CategoryTheory

namespace LanglandsSatake

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (F : C ⥤ ModuleCat.{w} k) [F.Additive] [F.Linear k]

/-- **An endomorphism bijective on classes is undone there by another one.** -/
theorem exists_endo_map_comp_eq_id {X : C} [Module.Finite k (F.obj X)] (u : X ⟶ X)
    (hu : Function.Bijective (F.map u).hom) :
    ∃ v : X ⟶ X, F.map v ≫ F.map u = 𝟙 (F.obj X) ∧ F.map u ≫ F.map v = 𝟙 (F.obj X) := by
  have : IsIso (F.map u) := (ConcreteCategory.isIso_iff_bijective _).2 hu
  let L := F.mapLinearMap k (X := X) (Y := X)
  have : FiniteDimensional k (F.obj X ⟶ F.obj X) :=
    Module.Finite.equiv ModuleCat.homLinearEquiv.symm
  let T : L.range →ₗ[k] L.range :=
    ((Linear.rightComp k (F.obj X) (F.map u)).comp L.range.subtype).codRestrict L.range
      fun a => by
        obtain ⟨_, b, rfl⟩ := a
        exact ⟨b ≫ u, F.map_comp b u⟩
  have hT : Function.Injective T := fun a a' h =>
    Subtype.ext ((cancel_mono (F.map u)).1 (congrArg Subtype.val h))
  obtain ⟨⟨_, v, rfl⟩, hv⟩ := LinearMap.surjective_of_injective hT ⟨L (𝟙 X), 𝟙 X, rfl⟩
  have h : F.map v ≫ F.map u = 𝟙 (F.obj X) := (congrArg Subtype.val hv).trans (F.map_id X)
  exact ⟨v, h, (cancel_mono (F.map u)).1 (by rw [Category.assoc, h, Category.comp_id,
    Category.id_comp])⟩

variable {C' : Type*} [Category C'] [Preadditive C'] [Linear k C']
  (F' : C' ⥤ ModuleCat.{w} k) [F'.Additive] [F'.Linear k] (S : C' ⥤ C)
  (τ : S ⋙ F ⟶ F')

omit [Preadditive C] [Linear k C] [F.Additive] [F.Linear k] in
/-- **The comparisons of an exchange removed.** If the classes are read through `u` and `u'`, the
latter bijective, then for each map `w₀` some map is, read so, `w₀` on classes. -/
theorem exists_hom_undo {X : C} {X' : C'} [Module.Finite k (F'.obj X')] (u : X ⟶ X) (u' : X' ⟶ X')
    (hu' : Function.Bijective (F'.map u').hom) (w₀ : X ⟶ S.obj X') :
    ∃ w : X ⟶ S.obj X', F.map w ≫ τ.app X' ≫ F'.map u' = F.map u ≫ F.map w₀ ≫ τ.app X' := by
  obtain ⟨v, hv, -⟩ := exists_endo_map_comp_eq_id F' u' hu'
  refine ⟨u ≫ w₀ ≫ S.map v, ?_⟩
  have hn : F.map (S.map v) ≫ τ.app X' = τ.app X' ≫ F'.map v := τ.naturality v
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn, hv]
  exact congrArg (fun f => _ ≫ _ ≫ f) (Category.comp_id _)

end LanglandsSatake
