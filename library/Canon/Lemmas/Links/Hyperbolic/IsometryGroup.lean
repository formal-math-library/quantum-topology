/-
The isometry group of a proper metric space is locally compact.
-/
import Canon.Lemmas.Agreement.Mostow.IsometryPointwise
import Canon.Lemmas.Topology.MetricSpace.IsometryGroupTopology

/-!
# The isometry group of a proper metric space

With the compact-open topology, the isometries of a proper metric space that move a given point by a
bounded distance form a compact set. Hence the group of the isometries is locally compact, and it
acts continuously on the space.

## Main results

* `IsometryEquiv.isCompact_setOf_dist_le`: the compact sets of isometries.
* `IsometryEquiv.locallyCompactSpace_compactOpen`: the group is locally compact.
-/

noncomputable section

open Filter Topology

namespace IsometryEquiv

variable {X : Type*} [MetricSpace X]

/-- The isometries of a metric space form a Hausdorff space. -/
theorem t2Space_compactOpen : @T2Space (X ≃ᵢ X) (compactOpenTopology X X) := by
  let _ : TopologicalSpace (X ≃ᵢ X) := compactOpenTopology X X
  refine ⟨fun g h hgh => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ h x := by
    by_contra hne
    exact hgh (IsometryEquiv.ext fun x => not_not.1 fun hx => hne ⟨x, hx⟩)
  exact separated_by_continuous (continuous_eval_compactOpen X x) hx

/-- The isometries of a metric space act continuously. -/
theorem continuous_apply_compactOpen : letI := compactOpenTopology X X
    Continuous fun p : (X ≃ᵢ X) × X => p.1 p.2 := by
  let _ : TopologicalSpace (X ≃ᵢ X) := compactOpenTopology X X
  refine continuous_iff_continuousAt.2 fun ⟨g₀, x₀⟩ => tendsto_iff_dist_tendsto_zero.2 ?_
  have hc : Continuous fun p : (X ≃ᵢ X) × X => dist p.2 x₀ + dist (p.1 x₀) (g₀ x₀) :=
    (continuous_snd.dist continuous_const).add
      (((continuous_eval_compactOpen X x₀).comp continuous_fst).dist continuous_const)
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) (hc.tendsto' (g₀, x₀) 0 (by simp))
  exact (dist_triangle _ (p.1 x₀) _).trans_eq (by rw [p.1.dist_eq])

variable [ProperSpace X]

/-- The isometries of a proper metric space that move a point by a bounded distance form a compact
set. -/
theorem isCompact_setOf_dist_le (x : X) (r : ℝ) :
    @IsCompact (X ≃ᵢ X) (compactOpenTopology X X) {g | dist (g x) x ≤ r} := by
  let _ : TopologicalSpace (X ≃ᵢ X) := compactOpenTopology X X
  refine isCompact_iff_ultrafilter_le_nhds'.2 fun U hU => ?_
  have hlim : ∀ (u : (X ≃ᵢ X) → X) (R : ℝ), (∀ g : X ≃ᵢ X, dist (g x) x ≤ r → dist (u g) x ≤ R) →
      ∃ y, Tendsto u U (𝓝 y) := fun u R hu => by
    obtain ⟨y, -, hy⟩ := isCompact_iff_ultrafilter_le_nhds'.1 (isCompact_closedBall x R) (U.map u)
      (Ultrafilter.mem_map.2 (mem_of_superset hU hu))
    exact ⟨y, hy⟩
  choose f hf using fun y => hlim (fun g => g y) (dist y x + r) fun g hg =>
    (dist_triangle (g y) (g x) x).trans (add_le_add (g.dist_eq y x).le hg)
  choose h hh using fun y => hlim (fun g => g.symm y) (dist y x + r) fun g hg => by
    rw [← g.dist_eq, g.apply_symm_apply]
    exact (dist_triangle_right y (g x) x).trans (add_le_add le_rfl hg)
  have hfh : ∀ y, f (h y) = y := fun y => tendsto_nhds_unique (hf (h y))
    (tendsto_iff_dist_tendsto_zero.2 (((tendsto_iff_dist_tendsto_zero.1 (hh y))).congr fun g => by
      rw [← g.dist_eq, g.apply_symm_apply, dist_comm]))
  have hhf : ∀ y, h (f y) = y := fun y => tendsto_nhds_unique (hh (f y))
    (tendsto_iff_dist_tendsto_zero.2 (((tendsto_iff_dist_tendsto_zero.1 (hf y))).congr fun g => by
      rw [← g.dist_eq (g.symm _), g.apply_symm_apply, dist_comm]))
  let F : X ≃ᵢ X := ⟨⟨f, h, hhf, hfh⟩, Isometry.of_dist_eq fun y z => tendsto_nhds_unique
    ((hf y).dist (hf z)) (tendsto_const_nhds.congr fun g => (g.dist_eq y z).symm)⟩
  refine ⟨F, le_of_tendsto ((hf x).dist tendsto_const_nhds) hU, ?_⟩
  rw [nhds_induced, ← tendsto_iff_comap]
  exact RefAgreement.Mostow.tendsto_continuousMap_isometry_iff_pointwise.2 hf

/-- The isometries of a proper metric space form a locally compact group. -/
theorem locallyCompactSpace_compactOpen :
    @LocallyCompactSpace (X ≃ᵢ X) (compactOpenTopology X X) := by
  let _ : TopologicalSpace (X ≃ᵢ X) := compactOpenTopology X X
  have := isTopologicalGroup_compactOpen X
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · have : Subsingleton (X ≃ᵢ X) := ⟨fun g h => IsometryEquiv.ext fun x => isEmptyElim x⟩
    infer_instance
  · refine (isCompact_setOf_dist_le x 1).locallyCompactSpace_of_mem_nhds_of_group (x := 1) ?_
    have h : Continuous fun g : X ≃ᵢ X => dist (g x) x :=
      (continuous_eval_compactOpen X x).dist continuous_const
    exact mem_of_superset ((isOpen_lt h continuous_const).mem_nhds
      (show dist x x < 1 by rw [dist_self]; exact one_pos)) fun g (hg : dist (g x) x < 1) => hg.le

end IsometryEquiv

end
