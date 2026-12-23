/-
The reflection of the 3-sphere that defines the mirror image of a knot.
-/
import Canon.Knot.HomeomorphEquivalence
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.HomeomorphChart
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.Orientation.Sphere
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The reflection in the great 2-sphere `x₂ = 0`

## Main results

* `Knot.mirrorReflection_apply`: the coordinates of the reflected point.
* `Knot.homeomorphPreserves_neg_mirrorReflection`: the reflection reverses the orientation.
-/

namespace Knot

open Metric Manifold
open scoped Manifold ContDiff

/-- The reflection changes the sign of the coordinate of index two and keeps the other three. -/
theorem mirrorReflection_apply (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (i : Fin 4) :
    (mirrorReflection x : EuclideanSpace ℝ (Fin 4)) i =
      if i = 2 then -(x : EuclideanSpace ℝ (Fin 4)) i else (x : EuclideanSpace ℝ (Fin 4)) i := by
  show (Submodule.span ℝ {EuclideanSpace.single (2 : Fin 4) (1 : ℝ)})ᗮ.reflection
    (x : EuclideanSpace ℝ (Fin 4)) i = _
  rw [show (Submodule.span ℝ {EuclideanSpace.single (2 : Fin 4) (1 : ℝ)})ᗮ.reflection
      (x : EuclideanSpace ℝ (Fin 4)) =
      -((Submodule.span ℝ {EuclideanSpace.single (2 : Fin 4) (1 : ℝ)}).reflection x.1) from
    Submodule.reflection_orthogonal_apply _ _, Submodule.reflection_singleton_apply]
  fin_cases i <;> simp [EuclideanSpace.inner_single_left, two_mul]

/-- The reflection in a great 2-sphere reverses the orientation of the 3-sphere. -/
theorem homeomorphPreserves_neg_mirrorReflection :
    (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) mirrorReflection := by
  let e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 2 1
  have hv : e ≠ 0 := by simp [e]
  let A := (Submodule.span ℝ {e})ᗮ.reflection
  have hdet : LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0 := by
    have h1 := (Submodule.span ℝ {e})ᗮ.det_reflection
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
    exact h1.trans_lt (by norm_num)
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have hc : ∀ B : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      ContMDiff (𝓡 3) (𝓡 3) ∞ (sphereEquiv B) := fun B =>
    (contMDiff_sphereEquiv (n := 3) B).of_le le_top
  let f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨sphereEquiv A, hc _, hc (LinearIsometryEquiv.symm _)⟩
  have hf : (sphereOrientation 3).Preserves (-sphereOrientation 3) f :=
    (reverses_sphereEquiv_iff 3 _).2 hdet
  rw [show mirrorReflection = f.toHomeomorph from Homeomorph.ext fun x => Subtype.ext rfl]
  exact Orientation.homeomorphPreserves_of_forall_preservesAt
    (fun x _ => f.mdifferentiable (by simp) x) (fun x _ => hf x)

end Knot
