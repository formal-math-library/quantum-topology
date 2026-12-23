/-
The thin families of the surgery triangle approach the cores, the meridian and the longitude.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleCircles

/-!
# The coarse picture of the surgery triangle

The cores, the meridian and the longitude make the coarse picture.  The circles of the middle and
of the third family lie in the thin bands and in the thin cross, so that they miss any given
compact set off the coarse picture as soon as they are thin enough.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.coarseSystem`: the cores, the meridian and the longitude.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.circleSet_coarseSystem` and its companions: the points of
  the families.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open FurtherProofs.RationalSurgery

/-- The points of a system extended by one circle. -/
theorem circleSet_snoc {X : Type*} {n : ℕ} (c : Fin n → Circle → X) (γ : Circle → X) :
    circleSet (Fin.snoc (α := fun _ => Circle → X) c γ) = (⋃ i, range (c i)) ∪ range γ := by
  ext x
  simp only [circleSet, mem_iUnion, mem_union, Fin.exists_fin_succ', Fin.snoc_last,
    Fin.snoc_castSucc]

namespace TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The cores, the meridian and the longitude. -/
def coarseSystem : Fin (t + 1 + 1) → Circle → S :=
  Fin.snoc (α := fun _ => Circle → S) F.meridianSystem (graphCircle F.longitudeChart 0)

/-- The points of a graph in a tunnel. -/
theorem range_band_graph (i : Fin t) {h : ℝ → ℝ} (hper : Periodic h (2 * Real.pi)) :
    range (graphCircle (F.band i) h) = range fun s => F.band i (s, h s) :=
  range_graphCircle ((F.isBand i).periodic_graph hper)

/-- The points of a graph over the longitude. -/
theorem range_longitude_graph {h : ℝ → ℝ} (hh : ∀ u : ℝ, ∃ m : ℤ, h (u + 1) = h u + m) :
    range (graphCircle F.longitudeChart fun s => h (s / (2 * Real.pi))) =
      range fun u => F.torus (u, h u) := by
  rw [range_graphCircle (F.periodic_longitudeChart hh)]
  refine Subset.antisymm (range_subset_iff.2 fun s => ⟨s / (2 * Real.pi), rfl⟩)
    (range_subset_iff.2 fun u => ⟨u * (2 * Real.pi), ?_⟩)
  simp [longitudeChart, Real.two_pi_pos.ne']

/-- The meridian repeats with the period. -/
theorem periodic_meridianChart :
    Periodic (fun s => F.meridianChart (s, (0 : ℝ → ℝ) s)) (2 * Real.pi) := fun s => by
  simp only [meridianChart, Pi.zero_apply, add_div, div_self Real.two_pi_pos.ne']
  simpa using F.torus_periodic ((0 : ℝ), s / (2 * Real.pi)) 0 1

/-- The points of the meridian. -/
theorem range_meridian :
    range (graphCircle F.meridianChart 0) = range fun v => F.torus (0, v) := by
  rw [range_graphCircle F.periodic_meridianChart]
  refine Subset.antisymm (range_subset_iff.2 fun s => ⟨s / (2 * Real.pi), rfl⟩)
    (range_subset_iff.2 fun u => ⟨u * (2 * Real.pi), ?_⟩)
  simp [meridianChart, Real.two_pi_pos.ne']

/-- The points of the longitude. -/
theorem range_longitude :
    range (graphCircle F.longitudeChart 0) = range fun u => F.torus (u, 0) :=
  F.range_longitude_graph (h := fun _ => 0) fun _ => ⟨0, by simp⟩

/-- The points of the cores and the meridian. -/
theorem circleSet_meridianSystem :
    circleSet F.meridianSystem =
      (⋃ i, range fun s => F.band i (s, 0)) ∪ range fun v => F.torus (0, v) := by
  rw [meridianSystem, circleSet_snoc, range_meridian]
  exact congrArg (· ∪ _) (iUnion_congr fun i => F.range_band_graph i (h := 0) fun _ => rfl)

/-- The points of the cores and the longitude. -/
theorem circleSet_coreLongitude :
    circleSet F.coreLongitude =
      (⋃ i, range fun s => F.band i (s, 0)) ∪ range fun u => F.torus (u, 0) := by
  rw [coreLongitude, circleSet_snoc, range_longitude]
  exact congrArg (· ∪ _) (iUnion_congr fun i => F.range_band_graph i (h := 0) fun _ => rfl)

/-- The points of the coarse picture are those of its two families. -/
theorem circleSet_coarseSystem :
    circleSet F.coarseSystem = circleSet F.meridianSystem ∪ circleSet F.coreLongitude := by
  rw [coarseSystem, circleSet_snoc, show (⋃ i, range (F.meridianSystem i)) =
    circleSet F.meridianSystem from rfl, circleSet_meridianSystem, circleSet_coreLongitude,
    range_longitude]
  ext x
  simp only [mem_union]
  tauto

end TriangleFrame

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
