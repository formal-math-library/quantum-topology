import Canon.Lemmas.SharedLemmasB.Presemisimple
import Canon.Lemmas.TensorCat.SimpleBicone
import Canon.Other.Proofs.Category.Semisimple.Defs
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Preadditive.SingleObj

/-!
# Semisimple objects and semisimple categories

`Canon.IsSemisimpleObject` and `TensorCat.IsSemisimpleObject` both say that an object is a direct
sum of finitely many simple objects, in a category with zero morphisms.

`Canon.IsSemisimpleCategory` asks that all objects are semisimple and that Schur's lemma holds.
`CategoryTheory.IsSemisimpleCategory` asks moreover for finite biproducts; idempotents then split
by themselves.  So the two agree for additive categories, in particular for abelian ones, and the
one-object category of a field is semisimple in the first sense alone.

## Main statements

* `Published.Links.Semisimple.isSemisimpleObject_iff`: the two notions of a semisimple object agree.
* `Published.Links.Semisimple.isSemisimpleCategory_iff`: a preadditive category is semisimple in the
  second sense exactly when it is so in the first and has finite biproducts.
* `Published.Links.Semisimple.isSemisimpleCategory_iff_of_hasFiniteBiproducts`: the two notions of a
  semisimple category agree for additive categories.
* `Published.Links.Semisimple.isSemisimpleCategory_singleObj`,
  `Published.Links.Semisimple.not_isSemisimpleCategory_singleObj`: they differ for the one-object
  category of a field.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace Published.Links.Semisimple

/-- **The two notions of a semisimple object agree**: `Canon.IsSemisimpleObject` and
`TensorCat.IsSemisimpleObject` hold for the same objects of a category with zero morphisms. -/
theorem isSemisimpleObject_iff {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {X : C} :
    Canon.IsSemisimpleObject X ↔ TensorCat.IsSemisimpleObject X :=
  ⟨fun ⟨n, S, hS, b, hb⟩ => ⟨n, S, b, hS, hb⟩, fun ⟨n, S, b, hS, hb⟩ => ⟨n, S, hS, b, hb⟩⟩

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- `Canon.IsSemisimpleObject` and `CategoryTheory.IsSemisimpleObject` hold for the same objects of
a preadditive category. -/
theorem isSemisimpleObject_iff_of_preadditive {X : C} :
    Canon.IsSemisimpleObject X ↔ CategoryTheory.IsSemisimpleObject X :=
  ⟨fun ⟨n, S, hS, b, hb, ⟨e⟩⟩ => ⟨n, S, b, hS, hb, ⟨e.symm⟩⟩,
    fun ⟨n, S, b, hS, hb, ⟨e⟩⟩ => ⟨n, S, hS, b, hb, ⟨e.symm⟩⟩⟩

/-- A preadditive category satisfies `Canon.IsSemisimpleCategory` exactly when it is
presemisimple. -/
theorem isSemisimpleCategory_iff_isPresemisimple :
    Canon.IsSemisimpleCategory C ↔ IsPresemisimple C := by
  rw [SharedLemmasB.isPresemisimple_iff]
  exact ⟨fun h => ⟨fun X => isSemisimpleObject_iff_of_preadditive.1 (h.isSemisimpleObject X),
    h.isIso_of_ne_zero⟩,
    fun h => ⟨fun X => isSemisimpleObject_iff_of_preadditive.2 (h.1 X), h.2⟩⟩

/-- **The two notions of a semisimple category**: a preadditive category satisfies
`CategoryTheory.IsSemisimpleCategory` exactly when it satisfies `Canon.IsSemisimpleCategory` and
has finite biproducts. -/
theorem isSemisimpleCategory_iff :
    CategoryTheory.IsSemisimpleCategory C ↔
      Canon.IsSemisimpleCategory C ∧ HasFiniteBiproducts C := by
  rw [isSemisimpleCategory_iff_isPresemisimple,
    SharedLemmasB.isSemisimpleCategory_iff_isPresemisimple]

/-- **The two notions of a semisimple category agree for additive categories**, in particular for
abelian ones: `CategoryTheory.IsSemisimpleCategory` and `Canon.IsSemisimpleCategory` hold for the
same preadditive categories with finite biproducts. -/
theorem isSemisimpleCategory_iff_of_hasFiniteBiproducts [h : HasFiniteBiproducts C] :
    CategoryTheory.IsSemisimpleCategory C ↔ Canon.IsSemisimpleCategory C := by
  rw [isSemisimpleCategory_iff, and_iff_left h]

end Preadditive

section SingleObj

variable (K : Type u) [Field K]

/-- The one-object category of a field satisfies `Canon.IsSemisimpleCategory`: every nonzero
morphism is invertible, so the object is simple. -/
theorem isSemisimpleCategory_singleObj : Canon.IsSemisimpleCategory (SingleObj K) := by
  have hiso {X Y : SingleObj K} {f : X ⟶ Y} (hf : f ≠ 0) : IsIso f :=
    ⟨(f : K)⁻¹, inv_mul_cancel₀ (G₀ := K) hf, mul_inv_cancel₀ (G₀ := K) hf⟩
  have hsimple (X : SingleObj K) : Simple X :=
    ⟨fun {Y} f _ => ⟨fun ⟨g, _, hg⟩ h => one_ne_zero (α := K) <| by
      rw [h, comp_zero] at hg
      exact hg.symm, hiso⟩⟩
  refine ⟨fun X => isSemisimpleObject_iff.2 ?_, fun _ _ _ => hiso⟩
  have := hsimple X
  exact TensorCat.exists_bicone_simple_of_simple X

/-- The one-object category of a field does not satisfy `CategoryTheory.IsSemisimpleCategory`: it
has no zero object. -/
theorem not_isSemisimpleCategory_singleObj :
    ¬CategoryTheory.IsSemisimpleCategory (SingleObj K) := fun h => by
  have := (isSemisimpleCategory_iff.1 h).2
  obtain ⟨X, hX⟩ := (inferInstance : HasZeroObject (SingleObj K))
  exact one_ne_zero (α := K) ((IsZero.iff_id_eq_zero X).1 hX)

end SingleObj

end Published.Links.Semisimple
