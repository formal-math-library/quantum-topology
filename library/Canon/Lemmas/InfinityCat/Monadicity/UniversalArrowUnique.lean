import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.UniversalArrowEdges

/-!
# Universal arrows are unique

The objects of two universal arrows from one vertex to one map are joined by an invertible edge
compatible with the arrows.

## Main results

* `InfinityCat.IsUniversalArrow.exists_isInvertibleEdge`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {U : D ⟶ C} {x : C _⦋0⦌}
  {m m' : D _⦋0⦌} {e : Edge x (U.app _ m)} {e' : Edge x (U.app _ m')}

/-- The comparison edges between two universal arrows compose to the identity. -/
theorem IsUniversalArrow.homMk_comp_eq_id (he : IsUniversalArrow U e) {g : Edge m m'}
    {g' : Edge m' m} (hg : Nonempty (Edge.CompStruct e (g.map U) e'))
    (hg' : Nonempty (Edge.CompStruct e' (g'.map U) e)) :
    Truncated.HomotopyCategory.homMk g.toTruncated ≫
      Truncated.HomotopyCategory.homMk g'.toTruncated = 𝟙 _ := by
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk g.toTruncated ≫
    Truncated.HomotopyCategory.homMk g'.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff g g' c).2 hc.symm
  have hU := (TwoCells.nonempty_compStruct_iff (g.map U) (g'.map U) (c.map U)).1 ⟨s.map U⟩
  rw [TwoCells.nonempty_compStruct_iff] at hg hg'
  have h₁ : Nonempty (Edge.CompStruct e (c.map U) e) := by
    rw [TwoCells.nonempty_compStruct_iff, ← hU, ← Category.assoc, hg, hg']
  have h₂ : Nonempty (Edge.CompStruct e ((Edge.id m).map U) e) := by
    refine ⟨?_⟩
    exact (Edge.CompStruct.compId e).ofEq rfl (congrArg Edge.edge (Edge.map_id _ _)).symm rfl
  exact hc.symm.trans ((he.homotopic h₁ h₂).trans (Truncated.HomotopyCategory.homMk_id _))

/-- The objects of two universal arrows from one vertex are joined by an invertible edge. -/
theorem IsUniversalArrow.exists_isInvertibleEdge (he : IsUniversalArrow U e)
    (he' : IsUniversalArrow U e') : ∃ g : Edge m m', IsInvertibleEdge g := by
  obtain ⟨g, hg⟩ := he.exists_compStruct e'
  obtain ⟨g', hg'⟩ := he'.exists_compStruct e
  exact exists_isInvertibleEdge_of_iso ⟨_, _, he.homMk_comp_eq_id hg hg',
    he'.homMk_comp_eq_id hg' hg⟩

end InfinityCat
