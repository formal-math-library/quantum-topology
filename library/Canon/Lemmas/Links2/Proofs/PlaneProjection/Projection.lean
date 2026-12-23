import Canon.Lemmas.Manifold.Pontryagin.PlaneProjection
import Canon.Published2.ChernCharacter.IdempotentForm
import Canon.Published2.ProjectiveSpace.FubiniStudy
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The projection on a line of complex three-space

At a point of four-space, read as a pair of complex numbers, the proofs take the line of the affine
vector, which has the pair and `1` as its entries.

## Main results

* `Published2.Links.PlaneProjection.toEuclideanCLM_projection`
* `Published2.Links.PlaneProjection.fubiniStudy_eq_fubiniStudy`
* `Published2.Links.PlaneProjection.chernDensity_eq_familyForm`
-/

open Matrix Manifold.PlaneProjection
open scoped Matrix.Norms.L2Operator

namespace Published2.Links.PlaneProjection

/-- **The matrix of the proofs is that of the orthogonal projection** on the line of the affine
vector. -/
theorem toEuclideanCLM_projection (x : EuclideanSpace ℝ (Fin 4)) :
    toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (projection x) =
      (ℂ ∙ !₂[(⟨x 0, x 1⟩ : ℂ), ⟨x 2, x 3⟩, 1]).starProjection := by
  rw [← affineVec_eq]
  ext w i
  have hn : ‖WithLp.toLp 2 (affineVec x)‖ ^ 2 = ∑ i, ‖affineVec x i‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  rw [Submodule.starProjection_singleton, ofLp_toEuclideanCLM, projection, smul_mulVec,
    vecMulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct, RCLike.ofReal_eq_complex_ofReal, hn,
    dotProduct_comm w.ofLp]
  simp only [Pi.smul_apply, op_smul_eq_smul, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **The hermitian form of the proofs is the Fubini–Study form** in the affine chart, for all
points and tangent vectors. -/
theorem fubiniStudy_eq_fubiniStudy (x a b : EuclideanSpace ℝ (Fin 4)) :
    Manifold.PlaneProjection.fubiniStudy x a b =
      Published2.fubiniStudy !₂[(⟨x 0, x 1⟩ : ℂ), ⟨x 2, x 3⟩, 1] !₂[⟨a 0, a 1⟩, ⟨a 2, a 3⟩, 0]
        !₂[⟨b 0, b 1⟩, ⟨b 2, b 3⟩, 0] := by
  have hn : ‖WithLp.toLp 2 (affineVec x)‖ ^ 2 = ∑ i, ‖affineVec x i‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  have h : ∀ u, (ℂ ∙ WithLp.toLp 2 (affineVec x))ᗮ.starProjection
      (WithLp.toLp 2 (affineLinear u)) = WithLp.toLp 2 (normalVec x u) := fun u => by
    rw [Submodule.starProjection_orthogonal, _root_.sub_apply, Submodule.starProjection_singleton,
      EuclideanSpace.inner_eq_star_dotProduct, RCLike.ofReal_eq_complex_ofReal, hn, normalVec,
      div_eq_inv_mul, dotProduct_comm]
    rfl
  rw [← affineVec_eq, ← affineLinear, ← affineLinear, Published2.fubiniStudy, h, h,
    EuclideanSpace.inner_eq_star_dotProduct, ← Complex.ofReal_pow, hn, div_eq_inv_mul,
    dotProduct_comm]
  rfl

/-- **The density of the proofs is that of the Chern character form** of degree four of the family
of projections, for the trace. -/
theorem chernDensity_eq_familyForm (x : EuclideanSpace ℝ (Fin 4)) :
    chernDensity x = ChernCharacter.familyForm
      (traceLinearMap (Fin 3) ℝ ℂ).toContinuousLinearMap 2 projection x
        fun i => EuclideanSpace.single i 1 := by
  have hd : DifferentiableAt ℝ projection x := by
    have e : projection = fun y => ∑ i, ∑ j, projection y i j • single i j (1 : ℂ) := by
      funext y
      conv_lhs => rw [matrix_eq_sum_single (projection y)]
      simp [smul_single]
    rw [e]
    exact .fun_sum fun i _ => .fun_sum fun j _ =>
      (differentiableAt_projection x i j).smul_const _
  have h : ∀ u, fderiv ℝ projection x u = projectionDeriv x u := fun u => by
    ext i j
    have he := (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp x hd.hasFDerivAt
    exact (DFunLike.congr_fun he.fderiv u).symm
  refine (Finset.sum_congr rfl fun σ _ => ?_ : _ = ∑ σ : Equiv.Perm (Fin (2 * 2)), _).trans
    (ContinuousMultilinearMap.alternatization_apply_apply _
      (fderiv ℝ projection x ∘ fun i => EuclideanSpace.single i 1)).symm
  simp [List.ofFn_succ, h, mul_assoc, Units.smul_def]

end Published2.Links.PlaneProjection
