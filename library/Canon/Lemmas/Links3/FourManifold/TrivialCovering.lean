/-
Trivial coverings and crossing planes.
-/
import Canon.Lemmas.Manifold.Intersection
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Trivial coverings

The trivial covering of `N` with group `G` consists of one copy of `N` for every element of `G`,
which the group permutes by left multiplication.

## Main definitions and results

* `Published3.FourManifold.TrivialCovering G N`: the covering space.
* `Published3.FourManifold.intersectionNumber_planes`: the coordinate planes of `ℂ × ℂ` have
  intersection number one.
-/

open Manifold
open scoped Manifold

noncomputable section

namespace Published3.FourManifold

/-- The trivial covering of `N` with group `G`. -/
structure TrivialCovering (G N : Type*) where
  /-- The sheet. -/
  sheet : G
  /-- The point below. -/
  base : N

instance {G N : Type*} [Mul G] : SMul G (TrivialCovering G N) := ⟨fun x y => ⟨x * y.sheet, y.base⟩⟩

/-- A translate of a point lies over the same point, on the translated sheet. -/
theorem smul_mk_trivialCovering {G N : Type*} [Mul G] (x u : G) (n : N) :
    x • (⟨u, n⟩ : TrivialCovering G N) = ⟨x * u, n⟩ :=
  rfl

/-- An orientation of the plane. -/
def planeOrientation : _root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ)) :=
  (Module.finBasis ℝ ℂ).orientation

/-- The coordinate planes of `ℂ × ℂ` have intersection number one. -/
theorem intersectionNumber_planes :
    intersectionNumber (Orientation.ofModel 𝓘(ℝ, ℂ) planeOrientation)
      (Orientation.ofModel 𝓘(ℝ, ℂ) planeOrientation)
      (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) (_root_.Orientation.prod planeOrientation planeOrientation))
      (fun a : ℂ => ((a, 0) : ℂ × ℂ)) (fun b : ℂ => ((0, b) : ℂ × ℂ)) = 1 := by
  refine (intersectionNumber_linear_prod planeOrientation planeOrientation
    (ContinuousLinearMap.inl ℝ ℂ ℂ) (ContinuousLinearMap.inr ℝ ℂ ℂ)).trans ?_
  rw [show LinearMap.coprod (ContinuousLinearMap.inl ℝ ℂ ℂ : ℂ →ₗ[ℝ] ℂ × ℂ)
    (ContinuousLinearMap.inr ℝ ℂ ℂ : ℂ →ₗ[ℝ] ℂ × ℂ) = LinearMap.id from
      LinearMap.ext fun v => by simp]
  simp

end Published3.FourManifold
