/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Classes that lift along one class for dimension reasons

Let `F` be an exact functor and `κ : F M ⟶ Y` a class such that following the images of classes
out of `O` by `κ` loses nothing and maps of `M` are seen by these classes.  When the classes
`F M ⟶ Y` of the degree of `κ` have at most the dimension of the endomorphisms of `M`, following
maps into `F M` by `κ` reaches every class out of every object isomorphic to `F M`: with
`F = O_J ⊠ -` and `κ` the restriction to a point this is how classes of invariant modules lift
from the point to the jets.

## Main results

* `LanglandsSatake.injective_map_comp_of_injective`
* `LanglandsSatake.exists_mk₀_comp_eq_of_finrank_le`
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

variable {B : Type u} [Category.{v} B] [Abelian B] [HasExt.{w} B] {C : Type u'} [Category.{v'} C]
  [Abelian C] [HasExt.{w'} C] (F : B ⥤ C) [F.Additive] {O M : B} {Y : C} {m : ℕ}
  (κ : Ext.{w'} (F.obj M) Y m)

/-- Maps followed by a class are injective when classes followed by it are and see the maps. -/
theorem injective_map_comp_of_injective [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hκ : ∀ n, Function.Injective fun x : Ext.{w} O M n =>
      (x.mapExactFunctor F).comp κ (rfl : n + m = n + m))
    (hM : ∀ z : M ⟶ M, (∀ (n : ℕ) (x : Ext.{w} O M n),
      x.comp (Ext.mk₀ z) (add_zero n) = 0) → z = 0) :
    Function.Injective fun z : M ⟶ M => (Ext.mk₀ (F.map z)).comp κ (zero_add m) := by
  intro z z' h
  refine sub_eq_zero.1 (hM _ fun n x => hκ n ?_)
  change ((x.comp (Ext.mk₀ (z - z')) (add_zero n)).mapExactFunctor F).comp κ rfl =
    ((0 : Ext.{w} O M n).mapExactFunctor F).comp κ rfl
  rw [show ((0 : Ext.{w} O M n).mapExactFunctor F) = 0 from (F.mapExtAddHom O M n).map_zero,
    Ext.zero_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc _ _ _ (add_zero n) (zero_add m) (by omega)]
  have h' : (Ext.mk₀ (F.map (z - z'))).comp κ (zero_add m) = 0 := by
    rw [Functor.map_sub, sub_eq_add_neg, Ext.mk₀_add, Ext.add_comp, Ext.mk₀_neg, Ext.neg_comp,
      ← sub_eq_add_neg, sub_eq_zero]
    exact h
  rw [h', Ext.comp_zero]

variable (k : Type*) [Field k] [Linear k B] [Linear k C] [F.Linear k]

omit [HasExt.{w} B] in
/-- **Lifting for dimension reasons.** -/
theorem exists_mk₀_comp_eq_of_finrank_le [FiniteDimensional k (M ⟶ M)]
    [FiniteDimensional k (Ext.{w'} (F.obj M) Y m)]
    (hinj : Function.Injective fun z : M ⟶ M => (Ext.mk₀ (F.map z)).comp κ (zero_add m))
    (hle : Module.finrank k (Ext.{w'} (F.obj M) Y m) ≤ Module.finrank k (M ⟶ M))
    {P : C} (θ : P ≅ F.obj M) (χ : Ext.{w'} P Y m) :
    ∃ z : P ⟶ F.obj M, (Ext.mk₀ z).comp κ (zero_add m) = χ := by
  let L : (M ⟶ M) →ₗ[k] Ext.{w'} (F.obj M) Y m :=
    { toFun := fun z => (Ext.mk₀ (F.map z)).comp κ (zero_add m)
      map_add' := fun z z' => by rw [Functor.map_add, Ext.mk₀_add, Ext.add_comp]
      map_smul' := fun r z => by
        rw [Functor.map_smul, Ext.mk₀_smul, Ext.smul_comp, RingHom.id_apply] }
  have hinj' : Function.Injective L := hinj
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj') hle)).1 hinj'
      ((Ext.mk₀ θ.inv).comp χ (zero_add m))
  refine ⟨θ.hom ≫ F.map z, ?_⟩
  rw [← Ext.mk₀_comp_mk₀_assoc, show (Ext.mk₀ (F.map z)).comp κ (zero_add m) = _ from hz,
    Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]

end LanglandsSatake

end
