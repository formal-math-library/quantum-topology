/-
Composites of isomorphisms of bundles near a point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkAt

/-!
# Isomorphisms of bundles near a point

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsCoveredAt.eventually`: the condition is open.
* `FurtherProofs.Orbifold.MetricBundle.IsCoveredAt.trans`: composites.
* `FurtherProofs.Orbifold.MetricBundle.IsCoveredAt.of_eventuallyEq`: only the isometries near the
  point matter.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {X'' : Type*}
  [TopologicalSpace X''] [OrbifoldSpace I'' X''] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {T'' : MetricFrame I'' X'' n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}
  {f : X' → X} {U : X' → V ≃ₗᵢ[ℝ] V} {x : X'}

theorem IsCovered.isCoveredAt {j : OpenPartialHomeomorph X' X} (h : F'.IsCovered F j U)
    (hj : T'.IsPositive T j) (hx : x ∈ j.source) : F'.IsCoveredAt F j U x :=
  ⟨j, hx, .rfl, hj, h⟩

namespace IsCoveredAt

/-- The condition is open. -/
theorem eventually (h : F'.IsCoveredAt F f U x) : ∀ᶠ y in 𝓝 x, F'.IsCoveredAt F f U y := by
  obtain ⟨j, hx, h1, h2, h3⟩ := h
  filter_upwards [j.open_source.mem_nhds hx, h1.eventually_nhds] with y hy h4 using
    ⟨j, hy, h4, h2, h3⟩

/-- Only the isometries near the point matter. -/
theorem of_eventuallyEq (h : F'.IsCoveredAt F f U x) {U' : X' → V ≃ₗᵢ[ℝ] V} (hU : U' =ᶠ[𝓝 x] U) :
    F'.IsCoveredAt F f U' x := by
  obtain ⟨j, hx, h1, h2, h3⟩ := h
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hU
  exact ⟨j.restrOpen O hOo, ⟨hx, hxO⟩, h1, h2.restrOpen hOo, .of_forall fun y hy =>
    ⟨U, (hOo.eventually_mem hy.2).mono fun z hz => (hO z hz).symm, j, hy.1, .rfl, h3⟩⟩

/-- **Composites** of isomorphisms near a point. -/
theorem trans (h : F'.IsCoveredAt F f U x) {a : X'' → X'} {w : X''} {R : X'' → V ≃ₗᵢ[ℝ] V}
    (ha : F''.IsCoveredAt F' a R w) (hw : a w = x) :
    F''.IsCoveredAt F (f ∘ a) (fun z => (R z).trans (U (a z))) w := by
  subst hw
  obtain ⟨j, hj, h1, h2, h3⟩ := h
  obtain ⟨i, hi, h4, h5, h6⟩ := id ha
  have h7 : i w = a w := h4.eq_of_nhds
  have h8 : F''.IsCoveredAt F (f ∘ a) (fun z => (R z).trans (U (i z))) w := by
    refine ⟨i.trans j, ⟨hi, (h7 ▸ hj : i w ∈ j.source)⟩, ?_, h5.trans h2, h6.trans h3⟩
    filter_upwards [h4, ha.continuousAt.eventually h1] with z hz hz'
    exact (congrArg j hz).trans hz'
  exact h8.of_eventuallyEq (h4.mono fun z hz => congrArg (fun y => (R z).trans (U y)) hz.symm)

end IsCoveredAt

end FurtherProofs.Orbifold.MetricBundle
