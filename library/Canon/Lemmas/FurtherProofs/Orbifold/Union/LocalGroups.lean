/-
Local groups along partial homeomorphisms of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RegularLift
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Positive
import Canon.Lemmas.FurtherProofs.Orbifold.Order

/-!
# Local groups along partial homeomorphisms of orbifolds

Partial homeomorphisms which lift to the manifolds over the orbifolds keep the orders of the local
groups.  If the source has all regular points, then so has the image.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.IsLift.hasOrderAt`,
  `FurtherProofs.Orbifold.MetricFrame.IsPositive.hasOrderAt`
* `FurtherProofs.Orbifold.MetricFrame.IsPositive.mem_regular`
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X} {q : ℕ}

/-- **Lifts** to the manifolds over the orbifolds keep the orders of the local groups. -/
theorem OrbifoldSpace.IsLift.hasOrderAt {x : X'}
    {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} (h : IsLift j x e)
    (hx : HasOrderAt I' q (lift x)) : HasOrderAt I q (lift (j x)) := by
  have h1 := hx.apply h.lift_mem_source (fun u hu v hv => by
    rw [h.proj_apply hu, h.proj_apply hv,
      j.injOn.eq_iff (h.proj_mem_source hu) (h.proj_mem_source hv)])
        fun u hu => (h.mem_regular_iff hu).1
  rwa [h.apply_lift] at h1

/-- **Partial homeomorphisms of orbifolds** keep the orders of the local groups. -/
theorem MetricFrame.IsPositive.hasOrderAt {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n}
    (h : T'.IsPositive T j) (hX' : HasOrder q I' X') {y : Cover I X} (hy : proj y ∈ j.target) :
    HasOrderAt I q y := by
  obtain ⟨x, hx, hxy⟩ : ∃ x ∈ j.source, j x = proj y := ⟨_, j.map_target hy, j.right_inv hy⟩
  obtain ⟨e, he, -⟩ := h x hx
  exact (he.hasOrderAt (hX' _)).of_proj_eq ((proj_lift _).trans hxy)

/-- **Points near which the projection is injective** are regular in the image of an orbifold with
all regular points. -/
theorem MetricFrame.IsPositive.mem_regular {n : ℕ} {T : MetricFrame I X n}
    {T' : MetricFrame I' X' n} (h : T'.IsPositive T j) (hX' : IsSharp I' X') {y : Cover I X}
    (hy : proj y ∈ j.target) {V : Set (Cover I X)} (hV : V ∈ 𝓝 y)
    (hi : InjOn (proj : Cover I X → X) V) : y ∈ regular := by
  obtain ⟨e, he, -⟩ := h _ (j.map_target hy)
  have h2 : e (lift (j.symm (proj y))) = lift (proj y) := by rw [he.apply_lift, j.right_inv hy]
  let φ := e.trans (move (base y))
  have h3 : lift (j.symm (proj y)) ∈ φ.source :=
    ⟨he.lift_mem_source, (congrArg (· ∈ (move (base y)).source) h2).mpr (lift_mem_source y)⟩
  have h4 : φ (lift (j.symm (proj y))) = y := (congrArg (move (base y)) h2).trans (move_base y)
  have h5 {w : Cover I' X'} (hw : w ∈ φ.source) : proj (φ w) = j (proj w) :=
    (proj_move _ hw.2).trans (he.proj_apply hw.1)
  have h6 : (lift (j.symm (proj y)) : Cover I' X') ∈ regular :=
    hX' _ ⟨φ.source ∩ φ ⁻¹' V, Filter.inter_mem (φ.open_source.mem_nhds h3)
      ((φ.continuousAt h3).preimage_mem_nhds (h4.symm ▸ hV)), fun w hw z hz h6 =>
        φ.injOn hw.1 hz.1 (hi hw.2 hz.2 (by rw [h5 hw.1, h5 hz.1, h6]))⟩
  rw [← h4]
  exact (move_mem_regular_iff _ h3.2).2 ((he.mem_regular_iff h3.1).2 h6)

end FurtherProofs.Orbifold
