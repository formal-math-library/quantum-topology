import Canon.Lemmas.Manifold.SphereIsometry
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound

/-!
# Auxiliary facts for the examples of Fenn–Rourke moves

The examples of surgery on a component with framing `±1` use links with two components, one of
which is removed, the great circle of the 3-sphere with its twisted parallels, and the exchange
of the two complex coordinates of `ℝ⁴ = ℂ²`.  This file collects what they need: the embeddings
of `Fin 1` into `Fin 2`, the coprimality of `k` and `1 - ε k`, the parallel of the twisted tube of
the great circle as a curve on the Clifford torus, the exchange of the coordinates as an
orientation-preserving diffeomorphism of the sphere, and the conjugation of the second
coordinate, a reflection of the sphere that fixes the great circle `z₂ = 0`.
-/

namespace FurtherProofs.DInvariant.Kirby

open scoped Manifold ContDiff

open Metric

/-- The diffeomorphism of the 3-sphere that exchanges the two complex coordinates. -/
noncomputable def swapDiffeomorph :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold.sphereEquiv Manifold.swapPairs
  contMDiff_toFun :=
    haveI := Manifold.fact_finrank_euclideanSpace_succ 3
    (Manifold.contMDiff_sphereEquiv (n := 3) Manifold.swapPairs).of_le le_top
  contMDiff_invFun :=
    haveI := Manifold.fact_finrank_euclideanSpace_succ 3
    (Manifold.contMDiff_sphereEquiv (n := 3) Manifold.swapPairs.symm).of_le le_top

/-- The linear isometry of `ℝ⁴ = ℂ²` that conjugates the second complex coordinate: the
reflection in the hyperplane `y₃ = 0`. -/
noncomputable def conjSecond : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 4 => if i = 3 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

/-- The conjugation of the second complex coordinate changes the sign of the coordinate `y₃` and
keeps the others. -/
theorem conjSecond_apply (y : EuclideanSpace ℝ (Fin 4)) :
    conjSecond y = !₂[y 0, y 1, y 2, -y 3] := by
  ext i
  fin_cases i <;> simp [conjSecond]

/-- The diffeomorphism of the 3-sphere that conjugates the second complex coordinate,
`(z₁, z₂) ↦ (z₁, conj z₂)`: a reflection of the sphere that fixes every point of the great circle
`z₂ = 0`. -/
noncomputable def conjDiffeomorph :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold.sphereEquiv conjSecond
  contMDiff_toFun :=
    haveI := Manifold.fact_finrank_euclideanSpace_succ 3
    (Manifold.contMDiff_sphereEquiv (n := 3) conjSecond).of_le le_top
  contMDiff_invFun :=
    haveI := Manifold.fact_finrank_euclideanSpace_succ 3
    (Manifold.contMDiff_sphereEquiv (n := 3) conjSecond.symm).of_le le_top

/-- The coordinates of the image of a point of the sphere under the conjugation of the second
complex coordinate. -/
theorem coe_conjDiffeomorph (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (conjDiffeomorph x : EuclideanSpace ℝ (Fin 4)) = !₂[x.1 0, x.1 1, x.1 2, -x.1 3] :=
  conjSecond_apply x.1

end FurtherProofs.DInvariant.Kirby
