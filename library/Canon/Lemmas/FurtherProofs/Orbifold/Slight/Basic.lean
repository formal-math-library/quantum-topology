/-
Closed subsets of codimension at least two in a manifold.
-/
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Slight sets

A closed subset of a manifold is slight if its Hausdorff dimension is smaller by two, or more, than
the dimension of the manifold.  Curves in a manifold of dimension three are slight.

## Main definition

* `FurtherProofs.Orbifold.IsSlight I S`: the closed set `S` has codimension at least two.

## Main results

* `FurtherProofs.Orbifold.IsSlight.union`, `FurtherProofs.Orbifold.IsSlight.iUnion`: unions of
  finitely many slight sets.
* `FurtherProofs.Orbifold.IsSlight.preimage_val`: open parts.
-/

open Set Module TopologicalSpace

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S S' : Set M}

/-- The closed set `S` has codimension at least two. -/
structure IsSlight (I : ModelWithCorners ℝ E H) (S : Set M) : Prop where
  isClosed : IsClosed S
  dimH_add_two_le (x : M) :
    dimH (extChartAt I x '' ((extChartAt I x).source ∩ S)) + 2 ≤ finrank ℝ E

/-- Unions of two slight sets. -/
theorem IsSlight.union (h : IsSlight I S) (h' : IsSlight I S') : IsSlight I (S ∪ S') := by
  refine ⟨h.isClosed.union h'.isClosed, fun x => ?_⟩
  rw [inter_union_distrib_left, image_union, dimH_union, ← max_add_add_right]
  exact max_le (h.dimH_add_two_le x) (h'.dimH_add_two_le x)

/-- Unions of finitely many slight sets. -/
theorem IsSlight.iUnion {ι : Type*} [Finite ι] [Nonempty ι] {S : ι → Set M}
    (h : ∀ i, IsSlight I (S i)) : IsSlight I (⋃ i, S i) := by
  refine ⟨isClosed_iUnion_of_finite fun i => (h i).isClosed, fun x => ?_⟩
  rw [inter_iUnion, image_iUnion, dimH_iUnion, ENNReal.iSup_add]
  exact iSup_le fun i => (h i).dimH_add_two_le x

/-- The part of a slight set in an open set. -/
theorem IsSlight.preimage_val (h : IsSlight I S) (O : Opens M) :
    IsSlight I (Subtype.val ⁻¹' S : Set O) := by
  refine ⟨h.isClosed.preimage continuous_subtype_val, fun x =>
    (add_le_add_left (dimH_mono ?_) 2).trans (h.dimH_add_two_le x.1)⟩
  rintro _ ⟨z, ⟨hz, hzS⟩, rfl⟩
  refine ⟨z.1, ⟨?_, hzS⟩, rfl⟩
  rw [extChartAt_source] at hz ⊢
  exact hz.2

end FurtherProofs.Orbifold
