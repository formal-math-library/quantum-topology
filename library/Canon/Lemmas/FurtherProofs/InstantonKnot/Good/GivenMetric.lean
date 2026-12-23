/-
Data of instanton homology over a given metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Datum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CompositeIsometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrthonormalFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.SmallData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FrameMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Official

/-!
# Data over a given metric

A closed three-manifold with an oriented frame has a global orthonormal frame for each metric.  So
the data of its instanton homology can be chosen over a given metric, with a small perturbation.

## Main result

* `FurtherProofs.InstantonKnot.Marked.exists_slice`: the data.
-/

open scoped Manifold ContDiff
open Set Manifold InstantonWeb InstantonFloer.Admissible

namespace FurtherProofs.InstantonKnot

/-- **Data over a given metric**, with a small perturbation. -/
theorem Marked.exists_slice (A : Marked)
    (hA : Nonempty (InstantonFloer.Closed.OrientedFrame A.orientation))
    {T : MetricFrame (𝓡 3) A.Y 3} (hT : T.IsOriented A.orientation) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : FloerData A.orientation A.curve) (d : OrientationData a) (q : a.CriticalClass → ZMod 2)
      (hq : d.IsParity q) (c : MarkedConnection a.atlas univ A.curve),
      let N : FloerSlice := ⟨A, a, d, q, hq, c, hA⟩
      N.frame.IsIsometry T (.refl A.Y) ∧ N.datum.term.IsSmall ε := by
  have ⟨e⟩ := hA
  obtain ⟨f, hf, hfo, hTf⟩ := hT.exists_isIsometry_ofFrame e.isFrame
    ((MetricFrame.isOriented_ofFrame_iff _ finrank_euclideanSpace_fin).2 e.positive)
  obtain ⟨B, -, hB, ho⟩ := exists_geometry e
  have hB' i := (hB i).1
  let g := Official.frameMetric hf hB'
  obtain ⟨c⟩ := Official.nonempty_markedConnection (A := B) A.orientation A.isTransverseCurve hB'
  borelize A.Y
  obtain ⟨π, hπ, hπε⟩ := A.exists_isGoodUpTo_isSmall e g hB ho c hε
  let a := A.floerData hB ho g hπ
  obtain ⟨d⟩ := nonempty_orientationData e a
  obtain ⟨q, hq⟩ := d.exists_isParity A.isTransverseCurve
  refine ⟨a, d, q, hq, c, ?_, hπε _ (FloerSlice.exists_term ⟨A, a, d, q, hq, c, hA⟩).choose_spec.2⟩
  have h : (MetricFrame.ofFrame hf).IsIsometry (FloerSlice.mk A a d q hq c hA).frame
      (.refl A.Y) := by
    refine ⟨contMDiffOn_id, contMDiffOn_id, fun x _ => ?_⟩
    obtain ⟨R, hR, h⟩ := Official.exists_turn_frameMetric ⟨f, hf,
      (MetricFrame.isOriented_ofFrame_iff hf finrank_euclideanSpace_fin).1 hfo⟩ hB ho hB' x
    exact ⟨R, hR, fun i => (congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x =>
      L (f i x)) mfderiv_id).trans (h i)⟩
  simpa using (hTf.trans h).symm

end FurtherProofs.InstantonKnot
