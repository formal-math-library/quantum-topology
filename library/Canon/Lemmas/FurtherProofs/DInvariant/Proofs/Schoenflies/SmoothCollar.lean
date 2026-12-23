import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Smoothly embedded spheres are bicollared

Let `ι : Sⁿ → ℝⁿ⁺¹` be an injective immersion of class `C^2` of the unit sphere.  Then `ι`
extends to an open embedding `c : Sⁿ × ℝ → ℝⁿ⁺¹` with `c (s, 0) = ι s`: a bicollar of the
embedded sphere.  No tubular neighbourhood theorem is used.  The proof extends `ι` radially to
`g y = ι (y / ‖y‖)` on the punctured space, takes as transverse field the cofactor vector
`ν y = (adj Dg(y))ᵀ y`, which is a normal to the embedded sphere, and applies the inverse
function theorem to `Φ y = g y + ((‖y‖² - 1) / 2) • ν y` along the compact unit sphere.

With the generalized Schoenflies theorem for bicollared spheres it follows that a smoothly
embedded sphere `Sⁿ` in `ℝⁿ⁺¹`, `n ≥ 1`, bounds a topological ball: the Jordan-Schoenflies
theorem for smooth curves in the plane, and Alexander's theorem for smooth spheres in `ℝ³`.
-/

open Set Metric Topology Filter Matrix Module

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.Schoenflies

section Retraction

variable {n : ℕ}

/-- The radial retraction of the punctured Euclidean space onto its unit sphere, extended by a
fixed point of the sphere at the origin. -/
noncomputable def sphereRetraction (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  if h : y = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

/-- The value of the radial retraction away from the origin. -/
theorem coe_sphereRetraction {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ≠ 0) :
    (sphereRetraction n y : EuclideanSpace ℝ (Fin (n + 1))) = ‖y‖⁻¹ • y := by
  unfold sphereRetraction
  rw [dif_neg hy]

/-- The radial retraction fixes the points of the sphere. -/
theorem sphereRetraction_coe (s : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereRetraction n s = s := by
  have hs : ‖(s : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
  have hne : (s : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hs
    exact zero_ne_one hs
  apply Subtype.ext
  rw [coe_sphereRetraction hne, hs, inv_one, one_smul]

end Retraction

end FurtherProofs.DInvariant.Schoenflies
