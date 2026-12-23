/-
The value on two vectors of a representative of an orientation of the plane.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Orientations of the plane

An alternating form of degree two on the plane is a multiple of the determinant, and any
representative of the standard orientation is a positive one.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Goldman.Torus

/-- A pair of vectors of the plane, indexed by the dimension. -/
abbrev pair (v w : EuclideanSpace ℝ (Fin 2)) :
    Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2) :=
  fun i => ![v, w] (Fin.cast finrank_euclideanSpace_fin i)

/-- An alternating form on the plane is its value on the standard basis times the determinant. -/
theorem alternatingMap_pair
    (f : EuclideanSpace ℝ (Fin 2) [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))]→ₗ[ℝ] ℝ)
    (v w : EuclideanSpace ℝ (Fin 2)) :
    f (pair v w) = (v 0 * w 1 - v 1 * w 0) *
      f (pair (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) := by
  set b := ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm) with hb
  have hbe : (⇑b : _ → EuclideanSpace ℝ (Fin 2)) =
      pair (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
    funext i
    rw [hb, Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    simp only [finCongr_symm, finCongr_apply, pair]
    generalize Fin.cast finrank_euclideanSpace_fin i = j
    fin_cases j <;> rfl
  have hdet : b.det (pair v w) = v 0 * w 1 - v 1 * w 0 := by
    rw [hb, Basis.det_reindex, Basis.det_apply, Matrix.det_fin_two]
    simp only [Basis.toMatrix_apply, Function.comp_apply, finCongr_apply, pair,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, Fin.cast_cast,
      Fin.cast_eq_self, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hf := DFunLike.congr_fun (f.eq_smul_basis_det b) (pair v w)
  rw [AlternatingMap.smul_apply, smul_eq_mul, hdet, hbe] at hf
  rw [hf]
  ring

/-- A representative of the standard orientation of the torus is positive on the standard
basis. -/
theorem orientation_pos (q : Manifold.FlatTorus 2) :
    0 < Module.Ray.someVector ((Manifold.FlatTorus.orientation 2).toFun q)
      (pair (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) := by
  set b := ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) with hb
  set x := (Manifold.FlatTorus.orientation 2).toFun q with hx
  set B := b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm) with hB
  have hxB : x = B.orientation := by
    rw [hx, hB, Basis.orientation_reindex]
    rfl
  have hray : rayOfNeZero ℝ _ x.someVector_ne_zero = rayOfNeZero ℝ B.det B.det_ne_zero :=
    (Module.Ray.someVector_ray x).trans hxB
  obtain ⟨r, hr, hreq⟩ := ((ray_eq_iff _ _).1 hray).symm.exists_pos_left B.det_ne_zero
    x.someVector_ne_zero
  rw [← hreq]
  have hbe : (⇑B : _ → EuclideanSpace ℝ (Fin 2)) =
      pair (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
    funext i
    rw [hB, hb, Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    simp only [finCongr_symm, finCongr_apply, pair]
    generalize Fin.cast finrank_euclideanSpace_fin i = j
    fin_cases j <;> rfl
  rw [← hbe]
  show 0 < r * B.det ⇑B
  rw [B.det_self, mul_one]
  exact hr

end Goldman.Torus

end
