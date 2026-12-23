/-
The feet of the orbits of a flow on a diagram read off from it.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Reading

/-!
# Feet of orbits

In a diagram read off from a flow every orbit between the two graphs crosses the surface once, in
its foot.  A foot lies on the circle of a saddle when the orbit comes from the saddle or goes to it.

## Main definitions

* `FurtherProofs.TautFoliation.FlowReading.foot`

## Main results

* `FurtherProofs.TautFoliation.FlowReading.foot_eq_iff`, `foot_mem_lower_iff`,
  `foot_mem_upper_iff`
-/

noncomputable section

open Set Filter Function Topology
open Canon (LinearZeroFlow ClosedOrientedManifold)
open FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}

/-- An orbit from a zero of index at most one to a zero of index at least two runs between the
graphs. -/
theorem IsFlowCollar.mem_range_of_tendsto {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {C : X × ℝ → M.carrier} (hC : IsFlowCollar E H C)
    {x p p' : M.carrier} {i j : ℕ} (hp : p ∈ H.zeros i) (hi : i ≤ 1) (hp' : p' ∈ H.zeros j)
    (hj : 2 ≤ j) (h : Tendsto (fun t => H.flow t x) atBot (𝓝 p))
    (h' : Tendsto (fun t => H.flow t x) atTop (𝓝 p')) : x ∈ range C := by
  refine hC.mem_range_iff.2 ⟨?_, ?_⟩
  · rintro (hx | ⟨q, hq, hqx⟩)
    · have := LinearZeroFlow.eq_of_mem_zeros hx
        (tendsto_nhds_unique (LinearZeroFlow.tendsto_atTop_self hx) h' ▸ hp')
      omega
    · have := LinearZeroFlow.eq_of_mem_zeros hq (tendsto_nhds_unique hqx h' ▸ hp')
      omega
  · rintro (hx | ⟨q, hq, hqx⟩)
    · have := LinearZeroFlow.eq_of_mem_zeros hx
        (tendsto_nhds_unique (LinearZeroFlow.tendsto_atBot_self hx) h ▸ hp)
      omega
    · have := LinearZeroFlow.eq_of_mem_zeros hq (tendsto_nhds_unique hqx h ▸ hp)
      omega

namespace FlowReading

variable {D : PointedDiagram} (R : FlowReading H D)

/-- The point of the surface on the orbit of a point between the graphs. -/
def foot (x : M.carrier) : D.Surface := (coords R.collar x).1

/-- The foot of a point of the collar is the point of the surface below or above it. -/
@[simp] theorem foot_collar (z : D.Surface × ℝ) : R.foot (R.collar z) = z.1 :=
  congrArg Prod.fst (R.isFlowCollar.coords_collar z)

/-- A point between the graphs lies on the line over its foot. -/
theorem exists_collar_foot {x : M.carrier} (hx : x ∈ range R.collar) :
    ∃ t, R.collar (R.foot x, t) = x :=
  ⟨_, IsFlowCollar.collar_coords hx⟩

/-- Points between the graphs have one foot exactly when they lie on one orbit. -/
theorem foot_eq_iff {x y : M.carrier} (hx : x ∈ range R.collar) (hy : y ∈ range R.collar) :
    R.foot x = R.foot y ↔ ∃ t, H.flow t x = y := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨z', rfl⟩ := hy
  rw [R.foot_collar, R.foot_collar]
  refine ⟨fun h => ⟨z'.2 - z.2, ?_⟩, fun ⟨t, ht⟩ => ?_⟩
  · rw [R.isFlowCollar.flow_collar, sub_add_cancel, h]
  · rw [R.isFlowCollar.flow_collar] at ht
    exact (Prod.ext_iff.1 (R.isFlowCollar.injective ht)).1

/-- The foot lies on a lower circle exactly when the orbit comes from the saddle of the circle. -/
theorem foot_mem_lower_iff {x : M.carrier} (hx : x ∈ range R.collar) (i : Fin D.d) :
    R.foot x ∈ range (D.lower i) ↔ Tendsto (fun t => H.flow t x) atBot (𝓝 (R.lowIndex i)) := by
  obtain ⟨z, rfl⟩ := hx
  rw [R.foot_collar, R.range_lower]
  exact R.isFlowCollar.tendsto_atBot_iff.symm

/-- The foot lies on an upper circle exactly when the orbit goes to the saddle of the circle. -/
theorem foot_mem_upper_iff {x : M.carrier} (hx : x ∈ range R.collar) (i : Fin D.d) :
    R.foot x ∈ range (D.upper i) ↔ Tendsto (fun t => H.flow t x) atTop (𝓝 (R.highIndex i)) := by
  obtain ⟨z, rfl⟩ := hx
  rw [R.foot_collar, R.range_upper]
  exact R.isFlowCollar.tendsto_atTop_iff.symm

end FlowReading

end FurtherProofs.TautFoliation

end
