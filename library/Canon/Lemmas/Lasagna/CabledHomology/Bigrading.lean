/-
The bigrading of cabled homology.
-/
import Canon.Lemmas.Lasagna.CabledHomology.Homogeneous

/-!
# The bigrading of cabled homology

The cabled homology is the direct sum of its parts of all bidegrees.

## Main result

* `Lasagna.CabledHomology.isInternal_gradedPiece`
-/

open scoped Manifold DirectSum
open Metric

namespace Lasagna.CabledHomology

universe v w

/-- **The cabled homology is the direct sum of its parts** of all bidegrees. -/
theorem isInternal_gradedPiece {R : Type w} [CommRing R] {N m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (A : Theory.{v} R N)
    (T : Knot.Tube L) (α : Fin m → ℤ) : DirectSum.IsInternal (gradedPiece A T α) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_gradedPiece_of_homogeneous A T α) (eq_top_iff.2 fun y _ => ?_)
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  induction z using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of q v => exact Submodule.mem_iSup_of_mem _ (Submodule.subset_span ⟨_, q.1.2, q.2, v, rfl, rfl⟩)
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)

end Lasagna.CabledHomology
