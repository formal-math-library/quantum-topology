import Canon.Lemmas.HigherFusion.Ribbon.Examples.GroupExample
import Canon.Lemmas.HigherFusion.Ribbon.FixedPointValues

/-!
# The homotopy fixed points that the ribbon category of a group presents

The labels of the ribbon category of an abelian group can be read off any homotopy fixed point that
it presents, so the ribbon categories of two groups with different numbers of elements present no
common fixed point.

## Main results

* `HigherFusion.GroupExample.nonempty_equiv_of_presents`
-/

open CategoryTheory Simplicial Opposite HigherCat Supplements

namespace HigherFusion.GroupExample

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- If the ribbon categories of two groups present one homotopy fixed point, the groups have equally
many elements. -/
theorem nonempty_equiv_of_presents {x : (homotopyFixedPoints rotations Brd) _⦋0⦌}
    (hA : Presents (ribbon A).G x) (hB : Presents (ribbon B).G x) : Nonempty (A ≃ B) := by
  let J : BoxCell := Cell.standard fun _ => 1
  have := (ribbon B).kanComplex (op (BoxCell.toPicture.obj J))
  obtain ⟨f, hf⟩ := exists_isWeakEquivalence_of_presents hA hB J
  let g : (boxes A).obj (op J) ⟶ (boxes B).obj (op J) := f.app (op ⦋0⦌)
  have hg : f = discrete.map g := discrete_source_hom_ext fun _ => rfl
  rw [hg] at hf
  exact ⟨(barSet.cubeEquiv (k := 2) A).symm.trans ((Equiv.ofBijective _
    ((isWeakEquivalence_discrete_map_iff g).1 hf)).trans (barSet.cubeEquiv (k := 2) B))⟩

end HigherFusion.GroupExample
