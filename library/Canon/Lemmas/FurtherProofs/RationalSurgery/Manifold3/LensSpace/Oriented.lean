/-
Orientations of lens spaces.
-/
import Canon.Lemmas.Manifold3.ComplexSphere
import Canon.Manifold3.LensSpaceProjection
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Orientations of lens spaces

The coordinates `(Re z, Im z, Re w, Im w)` identify the sphere of `ℂ²` with that of `ℝ⁴`, and in
them every rotation `(z, w) ↦ (a z, b w)` is the square of one, so it preserves the orientation of
the sphere.  So every projection onto a lens space carries this orientation to an orientation of
the lens space.

## Main results

* `Manifold3.coordSphere`: the coordinates, as a diffeomorphism of the two spheres.
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold3

open _root_.Manifold3

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- `ℝ⁴` has dimension `3 + 1`. -/
private theorem fact_finrank_four : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_four

/-- The real coordinates of `ℂ²`, as a linear map. -/
def coordLinear : EuclideanSpace ℂ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := !₂[(x 0).re, (x 0).im, (x 1).re, (x 1).im]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- The complex coordinates of `ℝ⁴`, as a linear map. -/
def coordLinearInv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun y := !₂[⟨y 0, y 1⟩, ⟨y 2, y 3⟩]
  map_add' x y := by ext i; fin_cases i <;> apply Complex.ext <;> simp
  map_smul' c x := by ext i; fin_cases i <;> apply Complex.ext <;> simp

/-- The real coordinates of `ℂ²`, as a linear isometry onto `ℝ⁴`. -/
def coordIsometry : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  { coordLinear with
    invFun := coordLinearInv
    left_inv := fun x => by
      ext i
      fin_cases i <;> simp [coordLinear, coordLinearInv]
    right_inv := fun y => by
      ext i
      fin_cases i <;> simp [coordLinear, coordLinearInv]
    norm_map' := fun x => by
      change ‖coordLinear x‖ = ‖x‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [coordLinear, sq, add_assoc] }

/-- The real coordinates, as a diffeomorphism of the two spheres. -/
def coordSphere : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun x := ⟨coordIsometry x, by simp⟩
  invFun y := ⟨coordIsometry.symm y, by simp⟩
  left_inv x := Subtype.ext (coordIsometry.symm_apply_apply x)
  right_inv y := Subtype.ext (coordIsometry.apply_symm_apply y)
  contMDiff_toFun := by
    have h : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
          coordIsometry (x : EuclideanSpace ℂ (Fin 2))) :=
      coordIsometry.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp
        contMDiff_coe_sphere
    exact h.codRestrict_sphere fun x => by simp
  contMDiff_invFun := by
    have h : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          coordIsometry.symm (y : EuclideanSpace ℝ (Fin 4))) :=
      coordIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp
        contMDiff_coe_sphere
    exact h.codRestrict_sphere fun y => by simp

/-- The rotation `(z, w) ↦ (a z, b w)`, read in real coordinates. -/
def realRot (a b : Circle) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  coordIsometry.symm.trans ((ComplexSphere.rotLinear a b).trans coordIsometry)

end FurtherProofs.RationalSurgery.Manifold3
