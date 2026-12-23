/-
Embedded balls exist.
-/
import Canon.Lemmas.Bordism.SphereProductSum
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Published3.Manifold.EmbeddedBall

/-!
# Embedded balls exist

An oriented manifold of positive dimension with an interior point has an embedded ball: a chart at
the point gives one, followed by a reflection if the chart reverses the orientation.

## Main result

* `Published3.exists_isEmbeddedBall`: an oriented manifold with an interior point has an embedded
  ball.
-/

open Function
open scoped Manifold ContDiff

namespace Published3

/-- An oriented manifold of positive dimension with an interior point has an embedded ball. -/
theorem exists_isEmbeddedBall {n : ℕ} (hn : 0 < n) {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] (o : Manifold.Orientation I X) {x : X}
    (hx : I.IsInteriorPoint x) : ∃ b : EuclideanSpace ℝ (Fin n) → X, IsEmbeddedBall o b := by
  obtain ⟨i, hi, hinj⟩ := Manifold.exists_interiorBallChart hx
  obtain ⟨w, hw⟩ := Manifold.Orientation.exists_ofModel_preserves (by simp) hi o
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hv : v ≠ 0 := by simp [v]
  let r := (Submodule.span ℝ {v})ᗮ.reflection
  have hr : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ r :=
    r.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  rcases _root_.Orientation.eq_or_eq_neg w (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation) (Fintype.card_fin _) with rfl | rfl
  · exact ⟨i, hinj, hi, hw⟩
  · refine ⟨i ∘ r, hinj.comp r.injective, fun u => IsLocalDiffeomorphAt.comp _ _ (hr u) (hi _),
      fun u => ?_⟩
    have h1 := hw (r u)
    rw [← Manifold.Orientation.neg_ofModel] at h1
    exact Manifold.Orientation.PreservesAt.comp h1
      (Manifold.Orientation.euclidean_reverses_reflection v hv u)
      ((hi _).contMDiffAt.mdifferentiableAt (by simp))
      ((hr u).contMDiffAt.mdifferentiableAt (by simp))

end Published3
