/-
Tensor products of non-zero objects of a tensor category.
-/
import Canon.Lemmas.TensorCat.ComponentRing
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.Shimizu.Multiplication
import Canon.TensorCat.Basic

/-!
# Tensor products of non-zero objects

In a tensor category over a field the unit object is simple, and the tensor product of two objects
that are not zero is not zero.

* `Published2.simple_unit_of_isTensor`, `Published2.not_isZero_tensor_of_isTensor`.
-/

namespace Published2

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsTensor k C]

variable (C) in
include k in
/-- The unit object of a tensor category is simple. -/
theorem simple_unit_of_isTensor : Simple (𝟙_ C) := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  have := fun X : C => preservesFiniteColimits_tensorLeft_of_hasLeftDual X
  have := fun X : C => preservesFiniteLimits_tensorRight_of_hasLeftDual X
  have : IsArtinianObject (𝟙_ C) :=
    ((hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject _).1
      (IsLocallyFinite.hasFiniteLength k _)).1
  have hend := IsTensor.unit_end (k := k) (C := C)
  refine simple_unit_of_rightDuals (fun h => one_ne_zero (α := k) (hend.1 (h.eq_of_src _ _)))
    fun f hf => ?_
  obtain ⟨c, rfl⟩ := hend.2 f
  have hc : c ≠ 0 := fun hc => hf (by rw [hc, map_zero])
  exact (isUnit_iff_isIso _).1 ((Ne.isUnit hc).map (algebraMap k (End (𝟙_ C))))

include k in
/-- In a tensor category the tensor product of two objects that are not zero is not zero. -/
theorem not_isZero_tensor_of_isTensor {X Y : C} (hX : ¬ IsZero X) (hY : ¬ IsZero Y) :
    ¬ IsZero (X ⊗ Y) := by
  have := simple_unit_of_isTensor k C
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  exact not_isZero_tensor hX hY

end Published2
