/-
The values of the linearised Seiberg-Witten equations for another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Conditions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Linearisation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Stretch
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Equation

/-!
# The linearised equations for another metric

Let a Riemannian metric be changed on a closed set.  Off this set the bundles of the values of the
linearised Seiberg-Witten equations for the two metrics are the same.  So their curvature is bounded
for the new metric, if the set is compact.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.isIdentification_minus`: the negative spinors.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_isCurvatureBound_stretch`: the curvature.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} (S : SpincBundle T)
  {G : T.Stretch} {K : Set M} (hK : IsClosed K) (h : ∀ x ∉ K, G.toFun x = 1)
include h

/-- The negative spinors for another metric. -/
theorem isIdentification_minus :
    S.minus.IsIdentification (S.stretch G).minus (.ofSet Kᶜ hK.isOpen_compl) := by
  refine isIdentification_of_gauge
    ((trivial T ℝ).isIdentification_stretch hK.isOpen_compl h).toIsIdentification id
      (fun k x _ hk => hk) (fun k x hx => rfl) fun k i x hx => ?_
  show ∑ q, G.toFun x i q • S.minus.form k q x + (S.minus.turn k x).toLinearEquiv.conj
    (-(LinearMap.mul ℝ ℍ[ℝ] (rightPart (stretchForm G i x)))) = S.minus.form k i x
  rw [stretchForm_eq_zero (Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hx) h), h x hx]
  simp [Matrix.one_apply]

omit hK in
/-- **The curvature of the values** for another metric. -/
theorem exists_isCurvatureBound_stretch [BoundarylessManifold I M] [T2Space M] (hK : IsCompact K)
    {R : ℝ} (hR : S.targets.IsCurvatureBound R) :
    ∃ R', (S.stretch G).targets.IsCurvatureBound R' :=
  (isIdentification_targets (S.isIdentification_minus hK.isClosed h)).exists_isCurvatureBound hK hR

end FurtherProofs.MonopoleKnot.SpincBundle
