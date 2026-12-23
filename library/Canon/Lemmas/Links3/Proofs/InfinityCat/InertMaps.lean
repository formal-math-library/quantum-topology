import Canon.Other.Proofs.HigherCategory.EnAlgebra.Algebra
import Canon.Published3.InfinityCat.MultiSimplexMaps

/-!
# Inert maps of multi-simplices

A map of multi-simplices is inert iff each of its components sends consecutive vertices to
consecutive vertices, that is iff each component is the inclusion of an interval.

## Main results

* `Published3.Links.InertMaps.isInert_iff`: the two conditions on a map agree.
* `Published3.Links.InertMaps.inert_eq`: the two classes of maps in the opposite category agree.
-/

open CategoryTheory

namespace Published3.Links.InertMaps

variable {n : ℕ}

/-- A map preserves successors iff it is the inclusion of an interval. -/
theorem isInert_iff {k l : Canon.MultiSimplex n} (g : k ⟶ l) :
    Canon.MultiSimplex.IsInert g ↔ MultiSimplex.inert n g := by
  refine forall_congr' fun i => ⟨fun h j => ?_, fun h j => ?_⟩
  · induction j using Fin.induction with
    | zero => rfl
    | succ j ih => rw [h, ih, Fin.val_succ, Fin.val_castSucc, add_assoc]
  · rw [h, h j.castSucc, Fin.val_succ, Fin.val_castSucc, add_assoc]

/-- The inert maps of the opposite category are the opposites of the inert maps. -/
theorem inert_eq (n : ℕ) : Canon.MultiSimplex.inert n = (MultiSimplex.inert n).op :=
  MorphismProperty.ext _ _ fun _ _ f => isInert_iff f.unop

end Published3.Links.InertMaps
