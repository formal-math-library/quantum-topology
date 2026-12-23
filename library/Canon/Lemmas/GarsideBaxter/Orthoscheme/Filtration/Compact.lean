import Canon.Lemmas.GarsideBaxter.Orthoscheme.Filtration.Level
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Apartments and compactness

A finite vector space has finitely many apartments, each a copy of Euclidean space, so the
weighted flags form a proper space.

* `GarsideBaxter.Orthoscheme.WeightedFlag.isometry_apartment`: an apartment.
* `GarsideBaxter.Orthoscheme.WeightedFlag.exists_mem_apartment`: every flag lies in one.
-/

open Module Finset

namespace GarsideBaxter.Orthoscheme.WeightedFlag

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V]

/-- An apartment is isometric to Euclidean space. -/
theorem isometry_apartment {ι : Type*} [Fintype ι] (b : Basis ι K V) :
    Isometry fun x : EuclideanSpace ℝ ι => ofBasis b fun i => x i :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_eq_of_adapted (adapted_ofBasis b _) (adapted_ofBasis b _), EuclideanSpace.dist_eq]
    simp [Real.dist_eq, sq_abs]

/-- Every flag lies in an apartment. -/
theorem exists_mem_apartment (v : WeightedFlag K V) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (x : EuclideanSpace ℝ (Fin (finrank K V))),
      v = ofBasis b fun i => x i := by
  obtain ⟨b, a, c, hv, -⟩ := exists_common_adapted v v
  exact ⟨b, WithLp.toLp 2 a, hv.eq (adapted_ofBasis b _)⟩

instance : ProperSpace (WeightedFlag K V) where
  isCompact_closedBall c r := by
    have : Finite (Basis (Fin (finrank K V)) K V) :=
      Finite.of_injective (fun b => ⇑b) DFunLike.coe_injective
    let A := fun (b : Basis (Fin (finrank K V)) K V)
      (x : EuclideanSpace ℝ (Fin (finrank K V))) => ofBasis b fun i => x i
    refine IsCompact.of_isClosed_subset (isCompact_iUnion fun b =>
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (finrank K V)))
        (r + dist c (A b 0))).image (isometry_apartment b).continuous)
      Metric.isClosed_closedBall fun v hv => ?_
    obtain ⟨b, x, rfl⟩ := exists_mem_apartment v
    refine Set.mem_iUnion.2 ⟨b, x, ?_, rfl⟩
    rw [Metric.mem_closedBall, ← (isometry_apartment b).dist_eq x 0]
    exact (dist_triangle _ c _).trans (add_le_add (Metric.mem_closedBall.1 hv) le_rfl)

end GarsideBaxter.Orthoscheme.WeightedFlag
