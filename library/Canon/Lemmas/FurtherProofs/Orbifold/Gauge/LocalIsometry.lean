/-
Composites of isometries of orbifolds, and isometries near each point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CompositeIsometry
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Positive

/-!
# Isometries of orbifolds near a point

Composites of isometries are isometries, and a map which is an isometry near each point is one.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsIsometry.trans`: composites.
* `FurtherProofs.Orbifold.MetricFrame.IsIsometry.of_forall`: only the map near each point matters.
-/

open scoped Manifold Topology
open Set Filter

namespace FurtherProofs.Orbifold.MetricFrame.IsIsometry

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}

/-- Composites of isometries. -/
theorem trans {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H'']
    {I'' : ModelWithCorners ℝ E'' H''} {X'' : Type*} [TopologicalSpace X''] [OrbifoldSpace I'' X'']
    {T'' : MetricFrame I'' X'' n} {i : OpenPartialHomeomorph X'' X'} (h : T''.IsIsometry T' i)
    (h' : T'.IsIsometry T j) : T''.IsIsometry T (i.trans j) := fun x hx => by
  obtain ⟨d, hd, h1⟩ := h x hx.1
  obtain ⟨e, he, h2⟩ := h' (i x) hx.2
  exact ⟨_, hd.trans he, h1.trans h2⟩

/-- A map which is an isometry near each point is one. -/
theorem of_forall (h : ∀ x ∈ j.source, ∃ j' : OpenPartialHomeomorph X' X,
    x ∈ j'.source ∧ j' =ᶠ[𝓝 x] j ∧ T'.IsIsometry T j') : T'.IsIsometry T j := fun x hx => by
  obtain ⟨j', hx', h1, h2⟩ := h x hx
  obtain ⟨e, he, h3⟩ := h2 x hx'
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 ((j.open_source.eventually_mem hx).and h1)
  have hs : IsOpen ((proj : Cover I' X' → X') ⁻¹' U) := hUo.preimage continuous_proj
  exact ⟨_, (he.restr hs (by rwa [mem_preimage, proj_lift])).congr fun y hy =>
    ⟨(hU _ hy.2).1, (hU _ hy.2).2.symm⟩, h3.contMDiffOn.mono inter_subset_left,
      h3.contMDiffOn_symm.mono inter_subset_left, fun y hy => h3.exists_turn y hy.1⟩

end FurtherProofs.Orbifold.MetricFrame.IsIsometry
