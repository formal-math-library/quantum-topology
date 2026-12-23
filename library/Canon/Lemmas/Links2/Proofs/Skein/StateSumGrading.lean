/-
The grading of the stated skein algebra by the sums of the states over boundary edges.
-/
import Canon.Lemmas.Links2.StatedSkein.Grading

/-!
# The grading by state sums

The proofs decompose the stated skein module of a surface by the sum of the states of the ends over
a union of boundary edges.  Their parts and projections are those of the official grading.

## Main results

* `Published2.Links.Skein.stateSumPiece_eq`: the parts.
* `Published2.Links.Skein.stateSumProj_eq`: the projections.
-/

open scoped Manifold ContDiff

open Published2.StatedSkein

namespace Published2.Links.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ) (C : Set S)

/-- For any set `C` of points, the submodule of the proofs of state sum `m` over `C` is the official
one. -/
theorem stateSumPiece_eq (m : ℤ) :
    _root_.Skein.StatedSkein.stateSumPiece o R r C m = stateSumSubmodule o R r C m := by
  refine congrArg (Submodule.span R) (Set.ext fun x => exists_congr fun T => ?_)
  exact and_congr (by rw [← T.card_sub_card_eq_stateSum C]; rfl) eq_comm

/-- For a union `C` of boundary edges, the projection of the proofs to the part of degree `k` is the
projection of the graded algebra. -/
theorem stateSumProj_eq
    (hC : ∀ x ∈ I.boundary S, x ∈ C → connectedComponentIn (I.boundary S) x ⊆ C)
    [GradedAlgebra (stateSumSubmodule o R r C)] (k : ℤ) :
    _root_.Skein.StatedSkein.stateSumProj o R r C hC k =
      GradedAlgebra.proj (stateSumSubmodule o R r C) k := by
  classical
  refine LinearMap.ext fun x => _root_.Skein.StatedSkein.induction_on o R r
    (p := fun x => _root_.Skein.StatedSkein.stateSumProj o R r C hC k x =
      GradedAlgebra.proj (stateSumSubmodule o R r C) k x) x (fun T => ?_) ?_ ?_ ?_
  · have hT := mk_mem_stateSumSubmodule o R r C T
    rw [_root_.Skein.StatedSkein.stateSumProj_mk, GradedAlgebra.proj_apply,
      ← T.card_sub_card_eq_stateSum C]
    split_ifs with h
    · exact (DirectSum.decompose_of_mem_same _ (h ▸ hT)).symm
    · exact (DirectSum.decompose_of_mem_ne _ hT h).symm
  · rw [map_zero, map_zero]
  · intro _ _ hx hy
    rw [map_add, map_add, hx, hy]
  · intro _ _ hx
    rw [map_smul, map_smul, hx]

end Published2.Links.Skein
