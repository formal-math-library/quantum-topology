/-
Objects of finite length from a fibre functor.
-/
import Canon.Lemmas.TensorCat.FiniteLength
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite length from an exact faithful functor to finite-dimensional spaces

An exact faithful functor to finite-dimensional vector spaces turns a strict inclusion of
subobjects into a strict inequality of dimensions. So all objects have finite length, and an
object with one-dimensional image is simple.

## Main results

* `LanglandsSatake.hasFiniteLength_of_faithful`: finite length.
* `LanglandsSatake.simple_of_finrank_eq_one`: lines are simple.
-/

universe w v u

open CategoryTheory Limits

namespace LanglandsSatake

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C]
  (F : C ⥤ ModuleCat.{w} k) [PreservesFiniteLimits F] [∀ Y, Module.Finite k (F.obj Y)]

omit [Abelian C] in
/-- The dimension of the image grows along monomorphisms. -/
theorem finrank_obj_le_of_mono {Y Z : C} (f : Y ⟶ Z) [Mono f] :
    Module.finrank k (F.obj Y) ≤ Module.finrank k (F.obj Z) :=
  LinearMap.finrank_le_finrank_of_injective
    ((ModuleCat.mono_iff_injective (F.map f)).1 inferInstance)

variable [F.Faithful]

/-- A monomorphism between objects with images of the same dimension is an isomorphism. -/
theorem isIso_of_finrank_obj_eq {Y Z : C} (f : Y ⟶ Z) [Mono f]
    (h : Module.finrank k (F.obj Y) = Module.finrank k (F.obj Z)) : IsIso f := by
  have hinj := (ModuleCat.mono_iff_injective (F.map f)).1 inferInstance
  have : IsIso (F.map f) := (ConcreteCategory.isIso_iff_bijective _).2
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 hinj⟩
  exact isIso_of_reflects_iso f F

/-- The dimension of the image is strictly monotone on subobjects. -/
theorem strictMono_finrank_subobject (Y : C) :
    StrictMono fun P : Subobject Y => Module.finrank k (F.obj (P : C)) := by
  intro P Q hPQ
  refine (finrank_obj_le_of_mono F (Subobject.ofLE P Q hPQ.le)).lt_of_ne fun h => hPQ.not_ge ?_
  have := isIso_of_finrank_obj_eq F (Subobject.ofLE P Q hPQ.le) h
  exact Subobject.le_of_comm (inv (Subobject.ofLE P Q hPQ.le)) (by simp)

include F in
/-- **All objects have finite length.** -/
theorem hasFiniteLength_of_faithful (Y : C) : TensorCat.HasFiniteLength Y := by
  have hmono := strictMono_finrank_subobject F Y
  refine (TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject Y).2 ⟨?_, ?_⟩
  · have : WellFoundedLT (Subobject Y) := hmono.wellFoundedLT
    exact ⟨this⟩
  · let d := fun P : Subobject Y => Module.finrank k (F.obj Y) - Module.finrank k (F.obj (P : C))
    have hd : StrictAnti d := fun P Q h =>
      Nat.sub_lt_sub_left ((hmono h).trans_le (finrank_obj_le_of_mono F Q.arrow)) (hmono h)
    have : WellFoundedGT (Subobject Y) := hd.wellFoundedGT
    exact ⟨this⟩

/-- An object with one-dimensional image is simple. -/
theorem simple_of_finrank_eq_one {Y : C} (hY : Module.finrank k (F.obj Y) = 1) : Simple Y := by
  refine ⟨fun {Z} f _ => ⟨fun _ hf => ?_, fun hf => ?_⟩⟩
  · subst hf
    have hid : (𝟙 Y : Y ⟶ Y) = 0 :=
      (IsIso.inv_hom_id (0 : Z ⟶ Y)).symm.trans comp_zero
    have hY0 : IsZero Y := (IsZero.iff_id_eq_zero Y).2 hid
    have : Subsingleton (F.obj Y) := ModuleCat.subsingleton_of_isZero (F.map_isZero hY0)
    exact one_ne_zero (hY.symm.trans Module.finrank_zero_of_subsingleton)
  · refine isIso_of_finrank_obj_eq F f (le_antisymm (finrank_obj_le_of_mono F f) ?_)
    rw [hY, Nat.one_le_iff_ne_zero]
    intro h0
    have : Subsingleton (F.obj Z) := Module.finrank_zero_iff.1 h0
    exact hf (F.map_injective (by ext z; rw [Subsingleton.elim z 0]; simp))

end LanglandsSatake
