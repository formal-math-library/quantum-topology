import Canon.HigherCat.UnderlyingEm
import Mathlib.CategoryTheory.Products.Basic

/-!
# Splitting multi-indices

A multi-index of length `m + k` is a pair of multi-indices of lengths `m` and `k`.  The functors in
both directions are inverse to each other.

## Main definitions and results

* `HigherCat.joinIndex m k`: the multi-index made of two.
* `HigherCat.joinArrow m k`, `HigherCat.splitArrow m k`: joining and splitting the multi-indices
  of a diagram on the product with an arrow, and `HigherCat.joinArrow_comp_splitArrow`,
  `HigherCat.splitArrow_comp_joinArrow`.
-/

open CategoryTheory Opposite

namespace HigherCat

variable (m k : ℕ)

/-- The multi-index of length `m + k` with given first `m` and last `k` entries. -/
def joinIndex :
    (Fin m → SimplexCategory) × (Fin k → SimplexCategory) ⥤ (Fin (m + k) → SimplexCategory) :=
  Functor.pi' (Fin.addCases (fun i => CategoryTheory.Prod.fst _ _ ⋙ Pi.eval _ i)
    fun j => CategoryTheory.Prod.snd _ _ ⋙ Pi.eval _ j)

/-- The first entries of a joined multi-index. -/
theorem joinIndex_comp_headIndex :
    joinIndex m k ⋙ headIndex m k = CategoryTheory.Prod.fst _ _ := by
  refine Functor.pi_ext _ _ fun i => ?_
  rw [Functor.assoc, headIndex, selectIndex_comp_eval]
  exact (Functor.pi'_eval _ _).trans (Fin.addCases_left i)

/-- The last entries of a joined multi-index. -/
theorem joinIndex_comp_tailIndex :
    joinIndex m k ⋙ tailIndex m k = CategoryTheory.Prod.snd _ _ := by
  refine Functor.pi_ext _ _ fun j => ?_
  rw [Functor.assoc, tailIndex, selectIndex_comp_eval]
  exact (Functor.pi'_eval _ _).trans (Fin.addCases_right j)

/-- Joining the parts of a multi-index. -/
theorem prod'_comp_joinIndex : (headIndex m k).prod' (tailIndex m k) ⋙ joinIndex m k = 𝟭 _ := by
  refine Functor.pi_ext _ _ fun i => ?_
  rw [Functor.assoc, joinIndex, Functor.pi'_eval]
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.addCases_left]
    rfl
  | right j =>
    rw [Fin.addCases_right]
    rfl

/-- Multi-indices of length `m` over an arrow, and of length `k`, joined. -/
def joinArrow : (Fin 2 × (Fin m → SimplexCategory)ᵒᵖ) × (Fin k → SimplexCategory)ᵒᵖ ⥤
    Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ :=
  Functor.prod' (CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.fst _ _)
    ((CategoryTheory.Prod.snd _ _).prod (𝟭 _) ⋙ (prodOpEquiv _).inverse ⋙ (joinIndex m k).op)

/-- Multi-indices of length `m + k` over an arrow, split. -/
def splitArrow : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤
    (Fin 2 × (Fin m → SimplexCategory)ᵒᵖ) × (Fin k → SimplexCategory)ᵒᵖ :=
  Functor.prod' ((𝟭 _).prod (headIndex m k).op)
    (CategoryTheory.Prod.snd _ _ ⋙ (tailIndex m k).op)

/-- Functors to a product with equal components are equal. -/
theorem functor_prod_ext {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {F G : C ⥤ A × B} (h : F ⋙ CategoryTheory.Prod.fst A B = G ⋙ CategoryTheory.Prod.fst A B)
    (h' : F ⋙ CategoryTheory.Prod.snd A B = G ⋙ CategoryTheory.Prod.snd A B) : F = G :=
  congrArg₂ Functor.prod' h h'

/-- Splitting undoes joining. -/
theorem joinArrow_comp_splitArrow : joinArrow m k ⋙ splitArrow m k = 𝟭 _ := by
  refine functor_prod_ext (functor_prod_ext rfl ?_) ?_
  · exact congrArg (fun F => (CategoryTheory.Prod.snd (Fin 2) _).prod (𝟭 _) ⋙
      (prodOpEquiv _).inverse ⋙ Functor.op F) (joinIndex_comp_headIndex m k)
  · exact congrArg (fun F => (CategoryTheory.Prod.snd (Fin 2) _).prod (𝟭 _) ⋙
      (prodOpEquiv _).inverse ⋙ Functor.op F) (joinIndex_comp_tailIndex m k)

/-- Joining undoes splitting. -/
theorem splitArrow_comp_joinArrow : splitArrow m k ⋙ joinArrow m k = 𝟭 _ :=
  functor_prod_ext rfl (congrArg (fun F => CategoryTheory.Prod.snd (Fin 2) _ ⋙ Functor.op F)
    (prod'_comp_joinIndex m k))

end HigherCat
