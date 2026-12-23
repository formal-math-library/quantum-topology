/-
Positive frames of three-manifolds, by the determinant of coordinates.
-/
import Canon.Lemmas.Checks.Heegaard.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.SpinPairing.Proofs.PositiveFrame
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.SheetFrame

/-!
# Positive frames exist

A closed connected oriented three-manifold has a smooth frame for which the positive bases are those
whose coordinates have a positive determinant.

## Main result

* `FloerAnalysis.TriangleSpinClass.exists_isRightHanded`
-/

open scoped Manifold ContDiff
open Set Module FloerAnalysis.SpinClass

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

/-- **Positive frames exist.** -/
theorem exists_isRightHanded {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ), IsRightHanded o he := by
  obtain ⟨e, he, ho⟩ := SpinPairing.exists_positive_frame o
  refine ⟨e, he, fun q b => ?_⟩
  rw [← ho q, eq_comm]
  have hE : 3 = finrank ℝ (TangentSpace (𝓡 3) q) := finrank_euclideanSpace_fin.symm
  refine (Checks.Heegaard.orientation_reindex_eq_iff hE _ b).trans
    (Eq.to_iff (congrArg (0 < ·) ?_))
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, triple, frameMap_apply, frameCoord, IsLocalFrameOn.coeff]
  ring

end FloerAnalysis.TriangleSpinClass

end
