/-
Points at which the isotropy of an orbifold acts on the fibres of a bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Moves

/-!
# Points with a twisted fibre

At a singular point of an orbifold the isotropy may act on the fibre of a bundle.  Then the values
of the smooth sections are only the vectors which it keeps.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.IsTwistedAt F x`: the isotropy acts on the fibre over `x`.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.isTwistedAt_of_turn_ne`: a move which keeps the point acts
  on the fibre.
-/

open scoped Topology
open Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (F : MetricBundle T V)

/-- The isotropy acts on the fibre over `x`: not all of its vectors are values of smooth
sections. -/
def MetricBundle.IsTwistedAt (x : X) : Prop := ∃ v, ∀ f, F.IsSmoothAt f x → f x ≠ v

/-- **If a move acts on the fibre** over a point which it keeps, then the fibre is twisted. -/
theorem MetricBundle.isTwistedAt_of_turn_ne [I.Boundaryless] [FiniteDimensional ℝ V] {x : X}
    {m : Move I X} {k : T.cover.Index} {v : V} (hm : lift x ∈ (move m).source)
    (hmx : move m (lift x) = lift x) (hk : lift x ∈ T.cover.source k)
    (h : F.cover.turn (T.carry m k) (lift x) v ≠ F.cover.turn k (lift x) v) :
    F.IsTwistedAt x := by
  refine ⟨v, fun f hf hv => h ?_⟩
  have hk' := T.mem_source_carry hm hk
  rw [hmx] at hk'
  have h1 : Tendsto (move m) (𝓝 (lift x)) (𝓝 (lift x)) := by
    have := (move m).continuousAt hm
    rwa [ContinuousAt, hmx] at this
  have h2 : Tendsto (F.cover.read (T.carry m k) (f ∘ proj) ∘ move m) (𝓝 (lift x))
      (𝓝 (F.cover.read (T.carry m k) (f ∘ proj) (lift x))) :=
    (((InstantonKnot.MetricBundle.isSmoothAt_iff hk').1 hf).continuousAt.tendsto).comp h1
  have h3 := tendsto_nhds_unique_of_frequently_eq h2
    ((InstantonKnot.MetricBundle.isSmoothAt_iff hk).1 hf).continuousAt
    ((mem_closure_iff_frequently.1 (dense_regular (lift x))).mp (by
      filter_upwards [(move m).open_source.mem_nhds hm, (T.cover.isOpen_source k).mem_nhds hk]
        with z hz hzk hzr using read_carry ⟨hz, .inl hzr⟩ hzk f))
  have h4 : f (proj (lift x : Cover I X)) = v := by rw [proj_lift, hv]
  rw [← h4]
  exact h3

end FurtherProofs.Orbifold
