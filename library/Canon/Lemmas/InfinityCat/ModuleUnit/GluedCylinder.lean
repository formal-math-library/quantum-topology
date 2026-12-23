import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.CompStructTruncated
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Gluing on a product with a simplicial set

Two maps out of `K ⊗ T` that agree over the intersection of two simplicial subsets of `K` give a
map out of the product of their union with `T`.

## Main results

* `SSet.Subcomplex.exists_glue_tensor`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.Subcomplex

variable {K T X : SSet.{u}}

/-- Maps out of `K ⊗ T` that agree over an intersection glue over the union. -/
theorem exists_glue_tensor (P P' : K.Subcomplex) (F F' : K ⊗ T ⟶ X)
    (h : ∀ d x, x ∈ P.obj d → x ∈ P'.obj d → ∀ t, F.app d (x, t) = F'.app d (x, t)) :
    ∃ g : ((P ⊔ P' : K.Subcomplex) : SSet.{u}) ⊗ T ⟶ X,
      (∀ d (x : K.obj d) hx t, x ∈ P.obj d → g.app d (⟨x, hx⟩, t) = F.app d (x, t)) ∧
      ∀ d (x : K.obj d) hx t, x ∈ P'.obj d → g.app d (⟨x, hx⟩, t) = F'.app d (x, t) := by
  classical
  refine ⟨{
    app := fun d => ↾fun z => if z.1.1 ∈ P.obj d then F.app d (z.1.1, z.2)
      else F'.app d (z.1.1, z.2)
    naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun z => ?_ },
    fun d x hx t hP => if_pos hP, fun d x hx t hP' => ?_⟩
  · change (if K.map φ z.1.1 ∈ P.obj d' then F.app d' (K.map φ z.1.1, T.map φ z.2)
      else F'.app d' (K.map φ z.1.1, T.map φ z.2)) =
        X.map φ (if z.1.1 ∈ P.obj d then F.app d (z.1.1, z.2) else F'.app d (z.1.1, z.2))
    have hF := NatTrans.naturality_apply F φ ((z.1.1, z.2) : (K ⊗ T : SSet.{u}).obj d)
    have hF' := NatTrans.naturality_apply F' φ ((z.1.1, z.2) : (K ⊗ T : SSet.{u}).obj d)
    by_cases hz : z.1.1 ∈ P.obj d
    · rw [if_pos hz]
      exact (if_pos (P.map φ hz)).trans hF
    · rw [if_neg hz]
      have hz' : z.1.1 ∈ P'.obj d := z.1.2.resolve_left hz
      by_cases hy : K.map φ z.1.1 ∈ P.obj d'
      · rw [if_pos hy]
        exact (h _ _ hy (P'.map φ hz') _).trans hF'
      · rw [if_neg hy]
        exact hF'
  · by_cases hP : x ∈ P.obj d
    · exact (if_pos hP).trans (h d x hP hP' t)
    · exact if_neg hP

end SSet.Subcomplex
