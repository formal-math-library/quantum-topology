import Canon.Lemmas.Links3.Manifold.AngularVelocity
import Canon.Lemmas.Manifold3.KKT.Anomaly.RotationForm

/-!
# The axial vector of a moving frame is its angular velocity

For a moving orthonormal frame of three-space, the vector of the inner products of the frame vectors
with the velocities of the others is the angular velocity of the frame.
-/

open scoped Manifold ContDiff RealInnerProductSpace

namespace Published3.Links.AngularVelocity

open Manifold3.KKT (R3)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {g : M → (R3 →L[ℝ] R3)ˣ} {x : M}

/-- The axial vector of the vectors of a moving orthonormal frame and of their derivatives along a
tangent vector `v` is the angular velocity of the frame along `v`. -/
theorem frameAxis_eq_angularVelocity (hg : MDifferentiableAt J 𝓘(ℝ, R3 →L[ℝ] R3) g x)
    (ho : ∀ y w w', ⟪(g y : R3 →L[ℝ] R3) w, (g y : R3 →L[ℝ] R3) w'⟫ = ⟪w, w'⟫)
    (v : TangentSpace J x) :
    Manifold3.KKT.frameAxis (fun i => (g x : R3 →L[ℝ] R3) (EuclideanSpace.single i 1))
        (fun i => mvfderiv J (fun y => (g y : R3 →L[ℝ] R3) (EuclideanSpace.single i 1)) x v) =
      angularVelocity J g x v := by
  rw [angularVelocity_eq_inner hg ho]
  ext i
  fin_cases i <;> simp [Manifold3.KKT.frameAxis_coord, real_inner_comm]

end Published3.Links.AngularVelocity
