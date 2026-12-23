/-
Composites and inverses of X-homeomorphisms of X-cobordisms.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.HQFT.StateSum.Homeomorphs
import Canon.Lemmas.Manifold.TorusMatrixCohomology
import Canon.Lemmas.Manifold.FlatTorusDiffeo

/-!
# X-homeomorphisms of X-cobordisms

X-homeomorphisms of X-cobordisms have composites and inverses, as those of X-manifolds have, and
the integer matrices of determinant one act on the torus with a constant map.

## Main definitions

* `FurtherTheory.xCobordismTrans`, `FurtherTheory.xCobordismSymm`: composites and inverses.
* `FurtherTheory.matrixX`: the map of the torus with an integer matrix of determinant one.
-/

open scoped Manifold ContDiff
open Set HQFT AlgebraicTopology Manifold.FlatTorus DefectTQFT.SurfaceModel

universe u v

noncomputable section

namespace FurtherTheory

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- The composite of two X-homeomorphisms of X-cobordisms. -/
def xCobordismTrans {W W' W'' : XCobordism.{u} X x n} (F : W.XHomeomorph W')
    (F' : W'.XHomeomorph W'') : W.XHomeomorph W'' where
  toDiffeomorph := F.toDiffeomorph.trans F'.toDiffeomorph
  isPreserving := F'.isPreserving.comp F.isPreserving
    (F'.toDiffeomorph.mdifferentiable (by simp)) (F.toDiffeomorph.mdifferentiable (by simp))
  base₀ := F.base₀.trans F'.base₀
  base₁ := F.base₁.trans F'.base₁
  incl₀_comp m := (congrArg F'.toDiffeomorph (F.incl₀_comp m)).trans (F'.incl₀_comp _)
  incl₁_comp m := (congrArg F'.toDiffeomorph (F.incl₁_comp m)).trans (F'.incl₁_comp _)
  charMap_comp w := (F'.charMap_comp _).trans (F.charMap_comp w)

/-- The inverse of an X-homeomorphism of X-cobordisms. -/
def xCobordismSymm {W W' : XCobordism.{u} X x n} (F : W.XHomeomorph W') : W'.XHomeomorph W where
  toDiffeomorph := F.toDiffeomorph.symm
  isPreserving := F.isPreserving.symm (by simp) F.toDiffeomorph
  base₀ := F.base₀.symm
  base₁ := F.base₁.symm
  incl₀_comp m := F.toDiffeomorph.injective ((F.toDiffeomorph.apply_symm_apply _).trans
    ((congrArg W'.incl₀ (F.base₀.toDiffeomorph.apply_symm_apply m)).symm.trans
      (F.incl₀_comp _).symm))
  incl₁_comp m := F.toDiffeomorph.injective ((F.toDiffeomorph.apply_symm_apply _).trans
    ((congrArg W'.incl₁ (F.base₁.toDiffeomorph.apply_symm_apply m)).symm.trans
      (F.incl₁_comp _).symm))
  charMap_comp w := by
    have h := F.charMap_comp (F.toDiffeomorph.symm w)
    rw [F.toDiffeomorph.apply_symm_apply] at h
    exact h.symm

variable (x) in
/-- The map of the torus with an integer matrix of determinant one, over a constant map. -/
def matrixX (S : Matrix.SpecialLinearGroup (Fin 2) ℤ) : (torusX x).XHomeomorph (torusX x) where
  toDiffeomorph := matrixDiffeo S
  isPreserving q := by
    have h : LinearMap.det (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 2) (𝓡 2) (matrixDiffeo S) q).toLinearMap = 1 := by
      rw [mfderiv_matrixDiffeo S q]
      exact (det_latticeMap S.1).trans (by rw [S.2, Int.cast_one])
    exact lt_of_lt_of_eq one_pos ((congrArg (fun r : ℝ => (((1 * 1 : ℤˣ) : ℤ) : ℝ) * r) h).trans
      (by simp)).symm
  image_basepoints := by
    show matrixDiffeo S '' {(0 : Manifold.FlatTorus 2)} = {0}
    rw [image_singleton]
    congr 1
    refine (congrArg (matrixDiffeo S) proj_zero.symm).trans ((matrixDiffeo_proj S 0).trans ?_)
    rw [map_zero, proj_zero]
  charMap_comp _ := rfl

end FurtherTheory

end
