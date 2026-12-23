/-
Parallel sections over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stabilizer
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv

/-!
# Parallel sections over orbifolds

## Main result

* `FurtherProofs.Orbifold.MetricBundle.norm_eq_of_deriv_eq_zero`: parallel sections have constant
  norm on connected open sets.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {O : Set X} {x y : X}

/-- **Parallel sections have constant norm** on connected open sets. -/
theorem MetricBundle.norm_eq_of_deriv_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {f : X → V}
    (hO : IsOpen O) (hOc : IsPreconnected O) (hf : ∀ x ∈ O, F.IsDiffAt f x)
    (h : ∀ x ∈ O, ∀ i, F.deriv i f x = 0) (hx : x ∈ O) (hy : y ∈ O) : ‖f x‖ = ‖f y‖ := by
  have : LocallyConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  have : LocallyConnectedSpace (Cover I X) := ChartedSpace.locallyConnectedSpace H _
  have : PreconnectedSpace O := Subtype.preconnectedSpace hOc
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun z : O => ‖f z‖)
    ((IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_) ⟨x, hx⟩ ⟨y, hy⟩
  refine continuous_subtype_val.continuousAt.eventually (p := fun w => ‖f w‖ = ‖f z‖) ?_
  rw [← proj_lift (I := I) z.1, ← map_proj_nhds, eventually_map]
  obtain ⟨U, ⟨hU, hz, hUc⟩, hUO⟩ := (LocallyConnectedSpace.open_connected_basis
    (lift z.1 : Cover I X)).mem_iff.1 (continuous_proj.continuousAt.preimage_mem_nhds
      (hO.mem_nhds (by rw [proj_lift]; exact z.2)))
  filter_upwards [hU.mem_nhds hz] with w hw
  exact InstantonKnot.MetricBundle.norm_eq_of_deriv_eq_zero (f := f ∘ proj) hU hUc.isPreconnected
    (fun u hu => (hf _ (hUO hu)).cover)
    (fun u hu i => ((hf _ (hUO hu)).deriv_proj i).trans (h _ (hUO hu) i)) hw hz

end FurtherProofs.Orbifold
