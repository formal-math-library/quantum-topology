/-
The constants of the estimates near glued connections for other metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Edge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedBounds
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedJetField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.MetricBound

/-!
# Constants of the estimates on long necks for other metrics

Let the metric of a manifold with a long neck be changed on both halves, but not on the neck.  Then
the constants of the estimates near a glued connection for the new metric only depend on those on
the halves.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.isJetField`: fields of linear maps.
* `FurtherProofs.InstantonKnot.LongNeck.isMetricBound_glue`: the constants.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R]

variable {T : MetricFrame I M 4} {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {s : L → ℝ}
  {s' : R → ℝ} {r : ℝ} {G : T.Stretch} {G' : T'.Stretch} {G'' : T''.Stretch}
  {X : LongNeck T' s T'' s' T r} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {a : L → FormSpace} {b : R → FormSpace} {ε : ℝ} {K : ℝ≥0}

/-- The change of the components on the left half. -/
private theorem componentMap_left (h : X.IsHalfMetric G G') (x : L) (hx : s x < 2 * r) :
    G.componentMap ℍ[ℝ] (X.left x) = G'.componentMap ℍ[ℝ] x ∧
      G.inv.componentMap ℍ[ℝ] (X.left x) = G'.inv.componentMap ℍ[ℝ] x := by
  have h1 := h.apply_eq hx
  have h2 : G.inv.toFun (X.left x) = G'.inv.toFun x := congrArg (·⁻¹) h1
  simp only [MetricFrame.Stretch.componentMap, h1, h2, and_self]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I' L] [T2Space L] [SigmaCompactSpace L] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I'' R] [T2Space R] [SigmaCompactSpace R]

/-- **The constants of the estimates at the glued connection** for metrics which are changed on the
halves do not depend on the length of the neck. -/
theorem isMetricBound_glue (h' : X.IsHalfMetric G G') (h'' : X.swap.IsHalfMetric G G'')
    (hF' : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hF'' : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right)
    (ha : F'.IsConnection a) (hb : F''.IsConnection b) (hK' : F'.IsMetricBound G' a K)
    (hK'' : F''.IsMetricBound G'' b K)
    (hab : ∀ y, |X.time y| ≤ r / 2 → ‖b (X.right.symm y) - a (X.left.symm y)‖ ≤ ε)
    (hε : ε ∈ Icc 0 1) (hr : neckSlope + 3 < r)
    (hsmall : 4 * (K * (neckSlope / (r - 2) + 2 * ε)) ≤ 1) :
    F.IsMetricBound G (X.glue a b) (neckBound K) := by
  obtain ⟨h1, h2, h3⟩ := isSliceBound_glue h' h'' hF' hF'' ha hb hK'.isSliceBound hK''.isSliceBound
    hK'.hasGap hK''.hasGap hK'.isSobolevPiece hK''.isSobolevPiece hab hε hr hsmall
  have h4 : K ≤ neckBound K := by
    rw [neckBound, add_assoc]
    exact (le_mul_of_one_le_left' (by norm_num)).trans le_self_add
  have h5 := (hF'.stretch (G := G) (G' := G') fun x hx => h'.apply_eq (by
    rwa [X.isNeckHalf_left.source_eq] at hx)).forms
  have h6 := (hF''.stretch (G := G) (G' := G'') fun x hx => h''.apply_eq (by
    rwa [X.isNeckHalf_right.source_eq] at hx)).forms
  exact ⟨h1, h2, h3, (isJetField hF'.forms h5 hF''.forms h6 hK'.isJetField hK''.isJetField
    (fun x hx => (componentMap_left h' x hx).1)
      fun x hx => (componentMap_left (X := X.swap) h'' x hx).1).mono h4,
    (isJetField h5 hF'.forms h6 hF''.forms hK'.isJetField_inv hK''.isJetField_inv
      (fun x hx => (componentMap_left h' x hx).2)
        fun x hx => (componentMap_left (X := X.swap) h'' x hx).2).mono h4⟩

end FurtherProofs.InstantonKnot.LongNeck
