/-
Auxiliary data of instanton homology exist for every admissible curve.
-/
import Canon.Lemmas.InstantonFloer.Admissible.AdmissibleCurve
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Data

/-!
# Instanton homology is defined for every admissible curve

Every admissible curve in a closed connected oriented three-manifold has auxiliary data: charts, a
metric, a good perturbation and orientations.

* `InstantonFloer.Admissible.exists_orientationData`: the data.
-/

open scoped Manifold ContDiff

namespace InstantonFloer.Admissible

/-- **Auxiliary data exist** for every admissible curve in a closed connected oriented
three-manifold. -/
theorem exists_orientationData {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) {w : Set M}
    (h : IsAdmissibleCurve o w) : ∃ a : FloerData o w, Nonempty (OrientationData a) := by
  obtain ⟨θ, h₁, h₂, h₃, h₄, h₅⟩ := isAdmissibleCurve_iff.1 h
  let A : FurtherProofs.InstantonKnot.Marked :=
    { Y := M, orientation := o, surface := θ, contMDiff_surface := h₁, norm_surface := h₂,
      regular_surface := h₃, grading := θ, contMDiff_grading := h₁, norm_grading := h₂, curve := w,
      isTransverseCurve := h₄, odd_ncard := h₅, genus := 0 }
  exact A.exists_orientationData (Closed.nonempty_orientedFrame_of_compactSpace o)

end InstantonFloer.Admissible
