import Canon.InfinityCat.FamilyColimit
import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Cocones under a family of infinity-categories

Composing a cocone in `Pr^L` under a family with a map that preserves small colimits gives a cocone.

## Main result

* `InfinityCat.IsFamilyCocone.comp`
-/

universe w u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {R S C E : SSet.{u}} {p : R ⟶ S}

/-- Composing a cocone with a map that preserves small colimits gives a cocone. -/
theorem IsFamilyCocone.comp {j : R ⟶ C} (hj : IsFamilyCocone.{w} p j) {F : C ⟶ E}
    (hF : SSet.PreservesSmallColimits.{w} F) : IsFamilyCocone.{w} p (j ≫ F) := by
  refine ⟨fun s => ?_, fun e he => ?_⟩
  · rw [← Category.assoc]
    exact PresentableObj.preservesSmallColimits_comp (hj.1 s) hF
  · exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' (j.app _ e)).map F) rfl ((hj.2 e he).map F)

end InfinityCat
