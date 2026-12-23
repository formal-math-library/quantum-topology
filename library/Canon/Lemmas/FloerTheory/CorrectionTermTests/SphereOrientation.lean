/-
Lemmas only: the orientations of the three-sphere.
-/
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.SphereNeg

/-!
# The orientations of the three-sphere

The three-sphere is carried to itself with either orientation.

## Main results

* `FloerTheory.CorrectionTermTests.exists_preserves_sphereOrientation`.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace FloerTheory.CorrectionTermTests

/-- Every orientation of the three-sphere is carried to the standard one. -/
theorem exists_preserves_sphereOrientation
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, o.Preserves (Manifold.sphereOrientation 3) Φ := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 1)
  rcases Manifold.Orientation.eq_or_eq_neg o (Manifold.sphereOrientation 3) with rfl | rfl
  · exact ⟨_, Manifold.Orientation.preserves_diffeomorph_refl _⟩
  · obtain ⟨R, hR⟩ := Manifold.Orientation.diffeomorphic_neg_sphere (n := 3) (by norm_num)
      (Manifold.sphereOrientation 3)
    exact ⟨R.symm, hR.diffeomorph_symm⟩

end FloerTheory.CorrectionTermTests
