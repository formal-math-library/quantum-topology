/-
The action of an involution on the fibres of a bundle near a fixed point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt

/-!
# Fibres near a fixed point

In a gauge a move acts on the fibres of a bundle by linear maps.  Near a fixed point of a move which
is an involution they are smooth, and they undo each other.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.fibreMove`: the linear maps.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.eventually_turn_move`: their action on the fibres.
* `FurtherProofs.Orbifold.MetricBundle.fibreMove_fibreMove`: at the fixed point.
-/

open scoped Manifold ContDiff Topology
open Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

theorem OrbifoldSpace.tendsto_move {m : Move I X} {y : Cover I X} (hm : y ∈ (move m).source)
    (hy : move m y = y) : Tendsto (move m) (𝓝 y) (𝓝 y) := by
  have h := (move m).continuousAt hm
  rwa [ContinuousAt, hy] at h

namespace MetricBundle

variable {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The linear map by which the move `m` carries the fibre at `u` to that at its image, in the gauge
of `y`. -/
def fibreMove (F : MetricBundle T V) (m : Move I X) (y u : Cover I X) : V →L[ℝ] V :=
  F.cover.change (T.cover.index y) (T.carry m (T.cover.index y)) (move m u)

variable (F : MetricBundle T V) {m : Move I X} {y : Cover I X} (hm : y ∈ (move m).source)
  (hy : move m y = y)
include hm

private theorem eventually_mem :
    ∀ᶠ u in 𝓝 y, u ∈ (move m).source ∧ u ∈ T.cover.source (T.cover.index y) :=
  ((move m).open_source.eventually_mem hm).and
    ((T.cover.isOpen_source _).eventually_mem (T.cover.mem_source_index y))

omit [FiniteDimensional ℝ V] in
/-- **The action of a move on the fibres.** -/
theorem eventually_turn_move : ∀ᶠ u in 𝓝 y, u ∈ regular → ∀ v,
    F.cover.turn (T.cover.index y) (move m u) v =
      F.fibreMove m y u (F.cover.turn (T.cover.index y) u v) := by
  filter_upwards [eventually_mem hm] with u h hu v
  rw [← F.turn_carry ⟨h.1, .inl hu⟩ h.2]
  exact (F.cover.change_read _ _ (fun _ => v) (move m u)).symm

include hy

theorem eventually_contMDiffAt_fibreMove :
    ∀ᶠ u in 𝓝 y, ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ (F.fibreMove m y) u := by
  have h0 : ∀ᶠ u in 𝓝 y, move m u ∈ T.cover.source (T.cover.index y) :=
    (tendsto_move hm hy).eventually ((eventually_mem hm).mono fun _ h => h.2)
  filter_upwards [eventually_mem (T := T) hm, h0] with u h h'
  exact (F.cover.contMDiffAt_change h' (T.mem_source_carry h.1 h.2)).comp u
    ((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds h.1))

variable (hmm : ∀ᶠ u in 𝓝 y, move m (move m u) = u)
include hmm

omit [FiniteDimensional ℝ V] in
theorem eventually_fibreMove_fibreMove :
    ∀ᶠ u in 𝓝 y, u ∈ regular → ∀ v, F.fibreMove m y (move m u) (F.fibreMove m y u v) = v := by
  have h0 := F.eventually_turn_move hm
  filter_upwards [h0, (tendsto_move hm hy).eventually h0, hmm, eventually_mem (T := T) hm]
    with u h1 h2 h3 h4 hu v
  obtain ⟨v, rfl⟩ := (F.cover.turn (T.cover.index y) u).surjective v
  rw [← h1 hu, ← h2 ((move_mem_regular_iff m h4.1).2 hu), h3]

/-- **The action at the fixed point** is an involution. -/
theorem fibreMove_fibreMove [I.Boundaryless] (v : V) :
    F.fibreMove m y y (F.fibreMove m y y v) = v := by
  have hc := (F.eventually_contMDiffAt_fibreMove hm hy).self_of_nhds.continuousAt
  have h1 : ContinuousAt (fun u => F.fibreMove m y (move m u) (F.fibreMove m y u v)) y :=
    (ContinuousAt.comp (g := F.fibreMove m y) (by rwa [hy]) ((move m).continuousAt hm)).clm_apply
      (hc.clm_apply continuousAt_const)
  by_contra h
  obtain ⟨u, hu, hu', hu''⟩ := dense_regular.inter_nhds_nonempty
    ((F.eventually_fibreMove_fibreMove hm hy hmm).and (h1.eventually_ne
      (show F.fibreMove m y (move m y) (F.fibreMove m y y v) ≠ v by rwa [hy])))
  exact hu'' (hu' hu v)

end MetricBundle

end FurtherProofs.Orbifold
