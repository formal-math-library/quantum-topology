/-
Spherical space forms and metrics of constant positive curvature.
-/
import Canon.Lemmas.Riemannian.CompactComplete
import Canon.Lemmas.Riemannian.Elliptisation.Spherical.SpaceForm
import Canon.Lemmas.Riemannian.SphericalSpaceFormMetric

/-!
# Spherical space forms and constant positive curvature

`Riemannian.IsSphericalSpaceForm` describes a closed manifold as a quotient of the round sphere.
Other texts call a closed manifold spherical when it has a complete Riemannian metric of constant
positive curvature.  For connected manifolds of dimension at least two the two notions agree.

* `FurtherNotions.isSphericalSpaceForm_iff_exists_isComplete_hasConstantCurvature`: the agreement.
* `FurtherNotions.isSphericalSpaceForm_iff_exists_hasConstantCurvature_one`: the curvature may be
  asked to be one.
-/

open scoped Manifold ContDiff
open Bundle Riemannian

namespace FurtherNotions

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **Killing–Hopf.** A closed connected manifold of dimension at least two is a quotient of the
round sphere by a finite group of isometries acting freely exactly when it has a complete
Riemannian metric whose sectional curvature is a positive constant. -/
theorem isSphericalSpaceForm_iff_exists_isComplete_hasConstantCurvature (hn : 2 ≤ n) :
    IsSphericalSpaceForm n M ↔
      ∃ g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M => TangentSpace (𝓡 n) x),
        IsComplete g ∧ ∃ κ : ℝ, 0 < κ ∧ HasConstantCurvature g κ := by
  refine ⟨fun h => ?_, fun ⟨_, _, _, hκ, hg⟩ =>
    SphereGeometry.isSphericalSpaceForm_of_hasConstantCurvature hn hκ hg⟩
  obtain ⟨g, hg⟩ := h.exists_hasConstantCurvature_one
  exact ⟨g, .of_compactSpace g, 1, one_pos, hg⟩

/-- A closed connected manifold of dimension at least two is a spherical space form exactly when
it has a metric of constant curvature one. -/
theorem isSphericalSpaceForm_iff_exists_hasConstantCurvature_one (hn : 2 ≤ n) :
    IsSphericalSpaceForm n M ↔
      ∃ g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M => TangentSpace (𝓡 n) x), HasConstantCurvature g 1 :=
  ⟨fun h => h.exists_hasConstantCurvature_one, fun ⟨_, hg⟩ =>
    SphereGeometry.isSphericalSpaceForm_of_hasConstantCurvature hn one_pos hg⟩

end FurtherNotions
