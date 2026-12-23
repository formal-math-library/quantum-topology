/-
The projective plane and its tangent bundle in the space of matrices.
-/
import Canon.Lemmas.Links2.Proofs.Manifold.TangentProjector
import Canon.Lemmas.Manifold.Pontryagin.PlaneEmbedding
import Canon.Published2.ProjectiveSpace.Projector
import Canon.Published2.ProjectiveSpace.TangentHom
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The projective plane in the space of matrices

The proofs embed the complex projective plane in the space of `3 × 3` matrices, by the orthogonal
projection on the line of a point, and its tangent bundle in the trivial bundle of matrices. In the
affine chart at a point these are the official embedding of the plane and the official linear maps
of tangent vectors, and the left inverse used for the tangent bundle is given by the official
projector.

## Main results

* `Published2.Links.ProjectivePlane.of_embedding`: the embedding of the plane.
* `Published2.Links.ProjectivePlane.toEuclideanCLM_tangentData_incl`: tangent vectors.
* `Published2.Links.ProjectivePlane.tangentData_projector_of_symm`: the projector.
-/

open Kirby Matrix
open _root_.Manifold.PlaneProjection
open scoped Manifold

noncomputable section

namespace Published2.Links.ProjectivePlane

/-- **The projective plane in the matrices.** The matrix that the proofs assign to a point is the
official one. -/
theorem of_embedding (x : Kirby.ProjectivePlane) :
    of (embedding x) = ProjectiveSpace.projector (show Projectivization ℂ (Fin 3 → ℂ) from x) := by
  obtain ⟨v, rfl⟩ := Kirby.ProjectivePlane.surjective_mk x
  refine Matrix.ext fun a b => ?_
  refine (div_eq_inv_mul _ _).trans ?_
  rw [Finset.sum_congr rfl fun l _ => mul_comm _ _]
  rfl

/-- **Tangent vectors of the projective plane as linear maps.** The proofs assign to a tangent
vector `u` at the point `x` the official linear map, for the affine vector of `x` in the chart at
`x` and its velocity when the affine coordinates of `x` move with the velocity `u`. -/
theorem toEuclideanCLM_tangentData_incl (x : Kirby.ProjectivePlane) (u : EuclideanSpace ℝ (Fin 4)) :
    toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (of (tangentData.incl x u)) =
      ProjectiveSpace.tangentHom (𝕜 := ℂ)
        (WithLp.toLp 2 (Kirby.ProjectivePlane.vec (Kirby.ProjectivePlane.index x)
          (toR4.symm (Kirby.ProjectivePlane.chartFun (Kirby.ProjectivePlane.index x) x))))
        (WithLp.toLp 2 (vecDeriv (Kirby.ProjectivePlane.index x) u)) := by
  set i := Kirby.ProjectivePlane.index x
  set z := Kirby.ProjectivePlane.chartFun i x
  set v := Kirby.ProjectivePlane.vec i (toR4.symm z) with hv
  set ξ := vecDeriv i u
  have hc (w : Fin 3 → ℂ) : inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 w) =
      ∑ l, star (v l) * w l := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hn : ((‖WithLp.toLp 2 v‖ : ℝ) : ℂ) ^ 2 = ∑ l, v l * star (v l) := by
    rw [Finset.sum_congr rfl fun l _ => mul_comm (v l) _, ← hc]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 v)).symm
  have h : ∀ w, of (tangentData.incl x u) *ᵥ w = ((∑ l, star (v l) * w l) /
      ∑ l, v l * star (v l)) • (ξ - ((∑ l, star (v l) * ξ l) / ∑ l, v l * star (v l)) • v) := by
    intro w
    show of (inclAt i z u) *ᵥ w = _
    rw [inclAt, ContinuousLinearMap.comp_apply, sandwich_apply, one_mul, Equiv.apply_symm_apply,
      ← mulVec_mulVec, embedding_mulVec, mulVec_smul, chartDeriv_mulVec, embedding_mulVec]
    rfl
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ProjectiveSpace.tangentHom, _root_.smul_apply, InnerProductSpace.rankOne_apply,
    Submodule.starProjection_orthogonal, _root_.sub_apply, Submodule.starProjection_singleton,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow, hn]
  refine (congrArg (WithLp.toLp 2) (h w.ofLp)).trans ?_
  rw [show w = WithLp.toLp 2 w.ofLp from rfl, hc, hc, smul_smul, div_eq_inv_mul]
  rfl

/-- **The projector on the tangent space.** The inclusion of the tangent space at `x` in the
matrices, composed with the left inverse that the proofs use, is the official projector. -/
theorem tangentData_projector_of_symm (x : Kirby.ProjectivePlane) (X : Matrix (Fin 3) (Fin 3) ℂ) :
    tangentData.projector x (of.symm X) = of.symm (Grassmannian.tangentProjector ℝ
      (ProjectiveSpace.projector (show Projectivization ℂ (Fin 3 → ℂ) from x)) X) := by
  rw [tangentData_projector, ← of_embedding]
  exact Manifold.tangentProjector_of_symm _ _

end Published2.Links.ProjectivePlane
