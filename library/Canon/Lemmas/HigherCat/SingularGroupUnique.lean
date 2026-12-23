import Canon.HigherCat.SingularGroup

/-!
# Uniqueness of the simplicial group of a topological group

## Main statements

* `HigherCat.extSing.eq_grpObj_iff`: among the group object structures on the extended singular
  complex of a topological group, the simplicial group of the topological group is the one that
  multiplies simplices pointwise.
-/

universe u

open CategoryTheory MonoidalCategory

namespace HigherCat

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- A group object structure on the extended singular complex of a topological group is the
simplicial group of the topological group if and only if it multiplies the simplices of each
dimension pointwise. -/
theorem extSing.eq_grpObj_iff (h : GrpObj (ContinuousMap.yonedaPresheaf extSimplexTop G)) :
    h = extSing.grpObj G ↔ ∀ (n : SimplexCategoryᵒᵖ)
      (a b : C(HigherBord.ExtSimplex n.unop.len, G)),
      h.mul.app n (a, b) = extSing.mulSimplex G a b := by
  refine ⟨fun hG n a b => by rw [hG]; rfl, fun hG => GrpObj.ext _ _ (MonObj.ext _ _ ?_)⟩
  ext n p
  exact hG n p.1 p.2

end HigherCat
