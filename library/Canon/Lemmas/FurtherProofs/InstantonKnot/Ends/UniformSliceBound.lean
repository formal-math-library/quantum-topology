/-
One bound for the constants of the estimates at all solutions on a four-manifold with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.UniformBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.DualGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.MovedDualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.RegularDualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Nearby

/-!
# One bound for the constants of the estimates

The estimates near a solution use bounds of the solution and of its curvature, a gap, and a bound of
the inverse of the linearised equation.  For solutions with regular local limits on a four-manifold
with ends all these constants have one bound, after gauge transformations.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasRegularLimits.exists_isSliceBound`: the
  bound.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {P : Perturbation F} {R : ℝ} {K : Set (M → FormSpace)}

/-- **The constants of the estimates** at the solutions have one bound, after gauge
transformations. -/
theorem HasRegularLimits.exists_isSliceBound (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice)
    (hK : W.HasRegularLimits P K) :
    ∃ C : ℝ≥0, ∀ A ∈ K, ∃ g ∈ F.gaugeGroup, P.IsSliceBound (F.gaugeTransform g A) C ∧
      P.HasDualBound (F.gaugeTransform g A) univ C := by
  have h := W.isEndSystem
  obtain ⟨S, hS⟩ := h.exists_isSobolevPiece_univ
  obtain ⟨B, hB⟩ := h.exists_isCurvatureBound fun k => (W.toEnd k).isSliceBundle_imaginaryForms
  obtain ⟨D, hD⟩ := hK.exists_norm_gaugeTransform_le hP hN hc
  obtain ⟨c, hc'⟩ := hK.exists_hasDualBound hP hN hc (F.imaginaryForms.isEmbedded hS)
  obtain ⟨C, hC⟩ := P.exists_isSliceBound hB (F.imaginaryForms.isEmbedded hS) D P.bound c
  refine ⟨max C c, fun A hA => ?_⟩
  obtain ⟨g, hg, hgD⟩ := hD A hA
  obtain ⟨hAc, hA0⟩ := Perturbation.isSolution_iff.1 (hK.isSolution hA)
  obtain ⟨w, hw, hwA⟩ := IsGaugeEquivalent.symm (F := F) (A := A) ⟨g, hg, rfl⟩
  have h1 := Perturbation.HasDualBound.of_gaugeTransform (u := w) (hwA.symm ▸ hc' A hA)
    (hAc.gaugeTransform hg) hw
  have h2 := hC _ hgD (fun i x => ?_) (h1.hasGap (hAc.gaugeTransform hg))
  · exact ⟨g, hg, ⟨h2.toIsSliceBound.mono (le_max_left _ _), h2.bound_le.trans (le_max_left _ _)⟩,
      h1.mono subset_rfl (le_max_right _ _)⟩
  · rw [selfDualCurvature_gaugeTransform (hAc.1.isDiffAt x) (hg.1.isSmoothAt x)
      (ne_zero_of_mem_gaugeGroup hg x)]
    have h2 : ‖F.selfDualCurvature A i x‖ ≤ ‖selfDualForm (F.selfDualCurvature A) x‖ :=
      PiLp.norm_apply_le (selfDualForm (F.selfDualCurvature A) x) i.succ
    rw [eq_neg_of_add_eq_zero_left (congrFun hA0 x), norm_neg] at h2
    simpa [hg.2 x] using h2.trans (NNReal.coe_le_coe.2 (enorm_le_coe.1 (P.enorm_le x hAc)))

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
