/-
Outward vectors of a submanifold that meets the boundary.
-/
import Canon.Lemmas.Lasagna.Transport.TangentCone
import Canon.Lemmas.Manifold.OutwardHalfSpace

/-!
# Outward vectors of submanifolds

A tangent vector of a manifold with boundary which a smooth map into a manifold with corners
carries to an outward vector is outward itself.

## Main results

* `ModelWithCorners.neg_notMem_interior_posTangentConeAt`: at a boundary point the opposite of a
  vector of the tangent cone is not interior to the cone.
* `Manifold.isOutwardPointing_of_neg_mfderiv_mem_interior`: the statement above.
-/

open scoped Manifold ContDiff Topology
open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)

/-- At a boundary point of the model domain the opposite of a vector of the tangent cone is not an
interior vector of the cone. -/
theorem ModelWithCorners.neg_notMem_interior_posTangentConeAt {z : E}
    (hz : z ∉ interior (range I)) {a : E} (ha : a ∈ posTangentConeAt (range I) z) :
    -a ∉ interior (posTangentConeAt (range I) z) := by
  intro hna
  obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_open_point I.convex_range.interior isOpen_interior hz
  have hle : ∀ w ∈ range I, ℓ w ≤ ℓ z := fun w hw => by
    have hcl : w ∈ closure (interior (range I)) := by
      rw [I.convex_range.closure_interior_eq_closure_of_nonempty_interior I.nonempty_interior]
      exact subset_closure hw
    exact (isClosed_le ℓ.continuous continuous_const).closure_subset_iff.2
      (fun w hw => (hℓ w hw).le) hcl
  have hcone : ∀ v ∈ posTangentConeAt (range I) z, ℓ v ≤ 0 := fun v hv =>
    (show IsLocalMaxOn ℓ (range I) z from eventually_nhdsWithin_of_forall hle)
      |>.hasFDerivWithinAt_nonpos ℓ.hasFDerivAt.hasFDerivWithinAt hv
  have h0 : ℓ (-a) = 0 := by
    refine le_antisymm (hcone _ (interior_subset hna)) ?_
    rw [map_neg, Right.nonneg_neg_iff]
    exact hcone a ha
  obtain ⟨w, hw⟩ := I.nonempty_interior
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, -a + t • (z - w) ∈ posTangentConeAt (range I) z := by
    have hc : ContinuousAt (fun t : ℝ => -a + t • (z - w)) 0 := by fun_prop
    refine (hc.eventually ?_).filter_mono nhdsWithin_le_nhds
    show ∀ᶠ y in 𝓝 (-a + (0 : ℝ) • (z - w)), y ∈ posTangentConeAt (range I) z
    rw [zero_smul, add_zero]
    exact mem_interior_iff_mem_nhds.1 hna
  obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have h := hcone _ ht
  rw [map_add, h0, zero_add, map_smul, map_sub, smul_eq_mul] at h
  exact absurd h (not_le.2 (mul_pos ht0 (sub_pos.2 (hℓ w hw))))

namespace Manifold

variable {I} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {m : ℕ} [NeZero m] {S : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace m) S]

/-- A vector whose first coordinate is not negative lies in the tangent cone of the half-space at
every point. -/
theorem mem_posTangentConeAt_halfSpace {s : S} {u : EuclideanSpace ℝ (Fin m)} (hu : 0 ≤ u 0) :
    u ∈ posTangentConeAt (range (𝓡∂ m)) (extChartAt (𝓡∂ m) s s) := by
  have h0 : extChartAt (𝓡∂ m) s s ∈ range (𝓡∂ m) :=
    extChartAt_target_subset_range s (mem_extChartAt_target s)
  refine mem_posTangentConeAt_of_segment_subset ((𝓡∂ m).convex_range.segment_subset h0 ?_)
  rw [range_modelWithCornersEuclideanHalfSpace] at h0 ⊢
  exact add_nonneg h0 hu

/-- A tangent vector at a boundary point which a map carries to an outward vector is outward. -/
theorem isOutwardPointing_of_neg_mfderiv_mem_interior {f : S → W} {s : S}
    (hf : MDifferentiableAt (𝓡∂ m) I f s) (hs : (𝓡∂ m).IsBoundaryPoint s)
    (hfs : I.IsBoundaryPoint (f s)) {u : EuclideanSpace ℝ (Fin m)}
    (hu : -(mfderiv (𝓡∂ m) I f s u : E) ∈
      interior (posTangentConeAt (range I) (extChartAt I (f s) (f s)))) :
    IsOutwardPointing (𝓡∂ m) s u := by
  refine (isOutwardPointing_iff_apply_zero_neg s u).2 ⟨hs, ?_⟩
  by_contra hneg
  rw [not_lt] at hneg
  exact I.neg_notMem_interior_posTangentConeAt
    (fun h => (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 h hfs)
    (hf.mapsTo_posTangentConeAt (mem_posTangentConeAt_halfSpace (s := s) hneg)) hu

end Manifold
