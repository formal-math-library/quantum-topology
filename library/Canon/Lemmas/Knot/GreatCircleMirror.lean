/-
A mirror of the 3-sphere that fixes the great circle.
-/
import Canon.Topology.Knot.Sphere.Equivalence
import Canon.Manifold.OrientedHomeomorphic
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.HomeomorphChart
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.Orientation.Sphere
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# A mirror that fixes the great circle

The reflection of the 3-sphere in the hyperplane `x₃ = 0` reverses the orientation of the sphere
and fixes every point of the great circle `x₂ = x₃ = 0`.

## Main results

* `Knot.exists_homeomorphPreserves_neg_reflection`: the reflection, by its coordinates.
* `Knot.exists_homeomorphPreserves_neg_fix_greatCircle`: it fixes the great circle.
-/

namespace Knot

open Metric Manifold
open scoped Manifold ContDiff

/-- The reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, x₂, -x₃)` of the 3-sphere in a great 2-sphere is a
homeomorphism that reverses the orientation of the sphere. -/
theorem exists_homeomorphPreserves_neg_reflection :
    ∃ ρ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) ρ ∧
        ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (i : Fin 4),
          (ρ x : EuclideanSpace ℝ (Fin 4)) i =
            if i = 3 then -(x : EuclideanSpace ℝ (Fin 4)) i else
              (x : EuclideanSpace ℝ (Fin 4)) i := by
  let e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1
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
  refine ⟨f.toHomeomorph, Orientation.homeomorphPreserves_of_forall_preservesAt
    (fun x _ => f.mdifferentiable (by simp) x) (fun x _ => hf x), fun x i => ?_⟩
  show A (x : EuclideanSpace ℝ (Fin 4)) i = _
  rw [show A (x : EuclideanSpace ℝ (Fin 4)) = -((Submodule.span ℝ {e}).reflection x.1) from
    Submodule.reflection_orthogonal_apply _ _, Submodule.reflection_singleton_apply]
  fin_cases i <;> simp [e, EuclideanSpace.inner_single_left, two_mul]

/-- Some orientation-reversing homeomorphism of the 3-sphere fixes the great circle pointwise. -/
theorem exists_homeomorphPreserves_neg_fix_greatCircle :
    ∃ ρ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) ρ ∧
        ∀ z, ρ (SphereKnot.greatCircle z) = SphereKnot.greatCircle z := by
  obtain ⟨ρ, hρ, hcoord⟩ := exists_homeomorphPreserves_neg_reflection
  refine ⟨ρ, hρ, fun z => Subtype.ext (PiLp.ext fun i => ?_)⟩
  rw [hcoord]
  fin_cases i <;> simp [SphereKnot.greatCircle]

end Knot
