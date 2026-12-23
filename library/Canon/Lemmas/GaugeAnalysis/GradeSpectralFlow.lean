/-
The grading of a non-degenerate flat connection against the spectral flow of signature operators.
-/
import Canon.Lemmas.GaugeAnalysis.BinaryIcosahedralQuotient
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GradeBridge
import Canon.Lemmas.Gauge.TwistedSignature.FlowTransfer
import Canon.Lemmas.Manifold.FrameMetric

/-!
# The grading and the spectral flow of the odd signature operators

In a frame of `o` the extended Hessians are minus the odd signature operators of the metric of
the frame and the orientation `-o`, so the grading of a non-degenerate irreducible flat connection
is minus its class `Gauge.IsSpectralFlow` for these.

## Main results

* `GaugeAnalysis.InstantonClosed.exists_isSpectralFlow_isGrade`: the comparison.
* `GaugeAnalysis.InstantonClosed.exists_binaryIcosahedral_grade`: the Poincaré sphere.
-/

open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator
open InstantonFloer.Closed FarTopology.InstantonClosed

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis.InstantonClosed

open Manifold3 (SphereQuotient)

attribute [local instance]
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [PreconnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The grading is minus the spectral flow**: a non-degenerate irreducible flat connection has
a class of spectral flow for the orientation opposite to the frame, and its negative is a
grading. -/
theorem exists_isSpectralFlow_isGrade (e : OrientedFrame o) (P : PerturbationFamily e)
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    (hg : ∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0)
    {A : Form M} (hA : IsConnection A) (hirr : IsIrreducible e A)
    (hnd : IsNondegenerate P P.zero A) :
    ∃ i, Gauge.IsSpectralFlow g (-o) (gaugeConnection e hA) i ∧ IsGrade P P.zero A (-i) := by
  obtain ⟨i, hi⟩ := Gauge.exists_isSpectralFlow_closed g (-o) (gaugeConnection e hA)
  exact ⟨i, hi, isGrade_neg_of_isSpectralFlow hg P hA hirr hnd hi⟩

/-- **The Poincaré sphere**: there are generators, and the degree of each is minus its class of
spectral flow for the metric of the frame and the orientation opposite to it. -/
theorem exists_binaryIcosahedral_grade
    [MeasurableSpace (SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ (e : OrientedFrame (SphereQuotient.orientation Quaternion.binaryIcosahedral))
      (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : SphereQuotient Quaternion.binaryIcosahedral => TangentSpace (𝓡 3) x)),
      (∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0) ∧
      Nonempty (IrreducibleCriticalClass (loopFreeFamily e) (loopFreeFamily e).zero) ∧
      ∀ B : IrreducibleCriticalPoint (loopFreeFamily e) (loopFreeFamily e).zero,
        ∃ (hB : IsConnection B.1) (i : ZMod 8),
          Gauge.IsSpectralFlow g (-SphereQuotient.orientation Quaternion.binaryIcosahedral)
            (gaugeConnection e hB) i ∧
          IsGrade (loopFreeFamily e) (loopFreeFamily e).zero B.1 (-i) := by
  obtain ⟨-, e, he⟩ := GaugeAnalysis.exists_binaryIcosahedral_example
  obtain ⟨g, hg⟩ := Manifold.exists_metric_orthonormal e.isFrame
  exact ⟨e, g, hg, (he _).2.2, fun B => ⟨B.2.1.1,
    exists_isSpectralFlow_isGrade e _ hg B.2.1.1 B.2.2 ((he _).2.1 _ B.2.1)⟩⟩

end GaugeAnalysis.InstantonClosed

end
