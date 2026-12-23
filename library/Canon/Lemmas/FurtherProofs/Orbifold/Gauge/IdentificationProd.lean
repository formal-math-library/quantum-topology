/-
Identifications of sums of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationProd
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prod

/-!
# Identifications of sums over orbifolds

A lift of a partial homeomorphism between orbifolds which identifies two pairs of bundles identifies
their sums.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsLift.prod`: the sums are identified.
-/

open scoped Manifold ContDiff Topology
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X} {x : X'}
  {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {V' : Type*} [NormedAddCommGroup V']
  [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {F' : MetricBundle T' V} {F : MetricBundle T V}
  {G' : MetricBundle T' V'} {G : MetricBundle T V'}

/-- **Identified bundles have identified sums.** -/
theorem IsLift.prod (h : F'.IsLift F j x e) (h' : G'.IsLift G j x e) :
    (F'.prod G').IsLift (F.prod G) j x e where
  toFrameLift := h.toFrameLift
  isIdentification := h.isIdentification.prod h'.isIdentification
  exists_transition_index := by
    obtain ⟨A, hA, hA'⟩ := h.exists_transition_index
    obtain ⟨B, hB, hB'⟩ := h'.exists_transition_index
    let L := prodContinuousLinearEquiv 2 ℝ V V'
    refine ⟨fun y => L.symm ∘L (A y).prodMap (B y) ∘L L, ?_, ?_⟩
    · filter_upwards [hA, hB] with y h1 h2
      exact contMDiffAt_const.clm_comp ((h1.clm_prodMap h2).clm_comp contMDiffAt_const)
    · filter_upwards [hA', hB'] with y h1 h2
      rw [← h1, ← h2]
      rfl

end FurtherProofs.Orbifold.MetricBundle
