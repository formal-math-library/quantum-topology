import Canon.InfinityCat.DerivedCategory
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.RestrictionHomology

/-!
# Homological bounds of objects of the derived infinity-category, read on cochain complexes

The objects without homology below `n`, respectively above `n`, are those whose reindexed cochain
complex has cohomology in degrees at most `-n`, respectively at least `-n`.

## Main results

* `InfinityCat.mem_derivedGE_iff`, `InfinityCat.mem_derivedLE_iff`
-/

universe v u

open CategoryTheory CategoryTheory.Limits Simplicial EnrichedDGCategory

noncomputable section

namespace InfinityCat

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The cohomology of the reindexed complex in degree `i` is the homology in degree `-i`. -/
def homologyReindexIso (M : ChainComplex A ℤ) (i j : ℤ) (h : -i = j) :
    (reindexUp A M).homology i ≅ M.homology j :=
  M.restrictionHomologyIso ComplexShape.embeddingUpIntDownInt (i - 1) i (i + 1) (by simp)
    (by simp) (i' := j + 1) (j' := j) (k' := j - 1)
    (by show -(i - 1) = j + 1; omega) h (by show -(i + 1) = j - 1; omega) (by simp) (by simp)

/-- The objects without homology below `n` are those whose reindexed complex has cohomology in
degrees at most `-n`. -/
theorem mem_derivedGE_iff (x : (derivedInfinityCategory A) _⦋0⦌) (n m : ℤ) (h : -n = m) :
    x ∈ derivedGE A n ↔ (reindexUp A (derivedUnderlying A x)).IsLE m := by
  rw [CochainComplex.isLE_iff]
  refine ⟨fun hx i hi => ?_, fun hx i hi => ?_⟩
  · rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (hx (-i) (by omega)).of_iso (homologyReindexIso _ i _ rfl)
  · exact ((hx (-i) (by omega)).isZero_homology).of_iso (homologyReindexIso _ (-i) i (by omega)).symm

/-- The objects without homology above `n` are those whose reindexed complex has cohomology in
degrees at least `-n`. -/
theorem mem_derivedLE_iff (x : (derivedInfinityCategory A) _⦋0⦌) (n m : ℤ) (h : -n = m) :
    x ∈ derivedLE A n ↔ (reindexUp A (derivedUnderlying A x)).IsGE m := by
  rw [CochainComplex.isGE_iff]
  refine ⟨fun hx i hi => ?_, fun hx i hi => ?_⟩
  · rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (hx (-i) (by omega)).of_iso (homologyReindexIso _ i _ rfl)
  · exact ((hx (-i) (by omega)).isZero_homology).of_iso (homologyReindexIso _ (-i) i (by omega)).symm

/-- The reindexed complex of an object of the derived infinity-category is K-injective. -/
theorem isKInjective_derivedUnderlying (x : (derivedInfinityCategory A) _⦋0⦌) :
    (reindexUp A (derivedUnderlying A x)).IsKInjective :=
  ((isFibrantComplex_iff_isKInjective _).1
    ((vertex_mem_fullSubcomplex_iff x.1).1 x.2)).1

end InfinityCat

end
