/-
Identifications of orbifolds after a change of the metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Identification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Stretch

/-!
# Identifications of orbifolds and change of the metric

If parts of two orbifolds with bundles are identified and the metrics are changed in the same way,
the parts are still identified.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.stretch`: the identifications.
* `FurtherProofs.Orbifold.MetricBundle.isIdentification_stretch`: a bundle is the same for two
  metrics where these agree.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X} {x : X'}
  {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} {G : T.Stretch} {G' : T'.Stretch}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F' : MetricBundle T' V}
  {F : MetricBundle T V}

theorem MetricFrame.IsLift.stretch (h : T'.IsLift T j x e)
    (hG : ∀ x ∈ j.source, G.toFun (j x) = G'.toFun x) :
    (T'.stretch G').IsLift (T.stretch G) j x e where
  toIsLift := h.toIsLift
  mfderiv_frame i y hy hy' := by
    show mfderiv I' I e y (∑ l, G'.toFun (proj y) i l • T'.cover.frame l y) =
      ∑ l, G.toFun (proj (e y)) i l • T.cover.frame l (e y)
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => by
      rw [map_smul, h.mfderiv_frame l hy hy', h.proj_apply hy, hG _ (h.proj_mem_source hy)]

/-- Orbifolds are identified after the metrics are changed in the same way. -/
theorem MetricFrame.IsIdentification.stretch (h : T'.IsIdentification T j)
    (hG : ∀ x ∈ j.source, G.toFun (j x) = G'.toFun x) :
    (T'.stretch G').IsIdentification (T.stretch G) j :=
  fun x hx => (h x hx).imp fun _ he => he.stretch hG

/-- **Bundles over orbifolds are identified** after the metrics are changed in the same way. -/
theorem MetricBundle.IsIdentification.stretch (h : F'.IsIdentification F j)
    (hG : ∀ x ∈ j.source, G.toFun (j x) = G'.toFun x) :
    (F'.stretch G').IsIdentification (F.stretch G) j := fun x hx => by
  obtain ⟨e, he⟩ := h x hx
  refine ⟨e, he.toFrameLift.stretch hG, he.isIdentification.stretch fun y hy => ?_,
    he.exists_transition_index⟩
  exact (congrArg G.toFun (he.proj_apply hy.1)).trans (hG _ (he.proj_mem_source hy.1))

/-- A bundle is the same for two metrics where these agree. -/
theorem MetricBundle.isIdentification_stretch [FiniteDimensional ℝ V] (F : MetricBundle T V)
    {U : Set X} (hU : IsOpen U) (h : ∀ x ∈ U, G.toFun x = 1) :
    F.IsIdentification (F.stretch G) (OpenPartialHomeomorph.ofSet U hU) :=
  fun _ hx => ⟨_, .of_cover (isLift_ofSet hU hx) (F.cover.isIdentification_stretch (G := G.cover)
    (hU.preimage continuous_proj) fun y hy => h (proj y) hy)⟩

end FurtherProofs.Orbifold
