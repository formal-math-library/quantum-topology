import Canon.Lemmas.Bordism.GluckCriterion.TwoTubes
import Canon.Published3.Manifold.TwistedDouble

/-!
# 4-manifolds covered by two tubes of two-spheres

The proofs glue two tubes `S² × ℝ²` by `(s, t θ) ↦ (G (s, θ), t⁻¹ θ⁻¹)`.  This is the official
twisted double of `S² × D²` for the map `(s, θ) ↦ (G (s, θ), θ)` of `S² × S¹`, which preserves the
circle.

## Main results

* `Published3.Links.TwoTubeModel.isTwistedDouble_iff`
-/

open Metric Set
open scoped Manifold ContDiff

namespace Published3.Links.TwoTubeModel

/-- The official plane vectors, in polar coordinates, are those of the proofs. -/
theorem planeVector_eq (t : ℝ) (θ : Circle) :
    planeVector (t * θ) = t • Manifold.CircleSurgery.circleVector θ := by
  rw [Manifold.CircleSurgery.circleVector, ← map_smul]
  ext i
  fin_cases i <;> simp [planeVector, Complex.orthonormalBasisOneI_repr_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X]

/-- An oriented 4-manifold is the double of `S² × D²` twisted by `(s, θ) ↦ (G (s, θ), θ)` exactly
when the proofs glue it from two tubes by `G`. -/
theorem isTwistedDouble_iff (G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle →
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (o : Manifold.Orientation I X) :
    IsTwistedDouble (fun p => (G p, p.2)) o ↔ ∃ α β, Manifold.IsTwoTubeModel G o α β := by
  have key (s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (θ : Circle) (t : ℝ)
      (α β : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → X) :
      α (s, planeVector (t * θ)) = β (G (s, θ), planeVector (t * θ)⁻¹) ↔
        β (G (s, θ), t⁻¹ • Manifold.CircleSurgery.circleVector θ⁻¹) =
          α (s, t • Manifold.CircleSurgery.circleVector θ) := by
    rw [mul_inv, ← Complex.ofReal_inv, ← Circle.coe_inv, planeVector_eq, planeVector_eq, eq_comm]
  constructor
  · rintro ⟨α, β, hα, hβ, hαc, hβc, h⟩
    exact ⟨α, β, hα.1, hβ.1, hα.2.1, hβ.2.1, hα.2.2, hβ.2.2, hαc, hβc,
      fun s θ t ht => (key s θ t α β).1 (h s θ t ht)⟩
  · rintro ⟨α, β, h⟩
    exact ⟨α, β, ⟨h.smooth₁, h.injective₁, h.preserves₁⟩, ⟨h.smooth₂, h.injective₂, h.preserves₂⟩,
      h.compl₁, h.compl₂, fun s θ t ht => (key s θ t α β).2 (h.glue s θ t ht)⟩

end Published3.Links.TwoTubeModel
