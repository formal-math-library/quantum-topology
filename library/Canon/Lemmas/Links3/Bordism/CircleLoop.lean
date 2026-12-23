/-
The loop once around the unit circle as a fundamental cycle.
-/
import Canon.FiniteGauge.IntegrationLine
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.FiniteGauge.CircleLoop
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.OrientationAtlas
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.CirclePoint
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The loop once around the unit circle

## Main results

* `isFundamentalCycle_circleLoop`: the loop once around the unit circle represents the fundamental
  class of its counterclockwise orientation.
-/

open AlgebraicTopology Function Manifold Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.CircleFamily

/-- The circle `ℝ / ℤ` as the unit circle of the complex plane. -/
def toCircle : UnitAddCircle ≃ₜ Circle :=
  AddCircle.homeomorphCircle one_ne_zero

/-- The identification of the torus of dimension one with the unit circle preserves
orientation. -/
theorem preserves_flatTorus (κ : FlatTorus 1 ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle)
    (hκ : ∀ q, κ q = AddCircle.toCircle (q 0)) :
    (FlatTorus.orientation 1).Preserves Surface.circleOrientation κ := by
  intro q
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective q
  have hp := FlatTorus.preserves_proj 1 x
  refine Orientation.PreservesAt.of_comp_right hp ?_ ((κ.mdifferentiable (by simp)) _)
    ((FlatTorus.contMDiff_proj 1 x).mdifferentiableAt one_ne_zero)
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := (2 * Real.pi) • EuclideanSpace.proj 0
  have h : (κ ∘ FlatTorus.proj : EuclideanSpace ℝ (Fin 1) → Circle) = Circle.exp ∘ L := by
    funext y
    rw [comp_apply, hκ]
    change AddCircle.toCircle ((y 0 : ℝ) : AddCircle (1 : ℝ)) = Circle.exp (2 * Real.pi * y 0)
    rw [AddCircle.toCircle_apply_mk, div_one]
  rw [h]
  refine Orientation.PreservesAt.comp (Surface.preserves_circleExp (L x)) ?_
    (mdifferentiableAt_circleExp (L x)) L.differentiableAt.mdifferentiableAt
  refine Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
    (Module.finrank_self ℝ) (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    (Module.Basis.singleton (Fin 1) ℝ) (Module.Basis.orientation_reindex _ _).symm rfl ?_
  rw [mfderiv_eq_fderiv, L.fderiv]
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdet : ((Module.Basis.singleton (Fin 1) ℝ).det fun i =>
      L ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = 2 * Real.pi := by
    rw [Module.Basis.det_apply, Matrix.det_unique]
    simp [Module.Basis.toMatrix_apply, L]
  exact h2π.trans_eq hdet.symm

/-- The loop once around the unit circle, from `1` to `1`, as a singular simplex. -/
def circleLoop : C(stdSimplex ℝ (Fin 2), Circle) :=
  (⟨toCircle, toCircle.continuous⟩ : C(UnitAddCircle, Circle)).comp FiniteGauge.circleLoopSimplex

/-- The loop once around the unit circle represents the fundamental class of the circle with its
counterclockwise orientation. -/
theorem isFundamentalCycle_circleLoop :
    IsFundamentalCycle Surface.circleOrientation
      (Finsupp.single (SingularSimplex.ofMap circleLoop) 1) := by
  obtain ⟨κ, hκ⟩ := FurtherProofs.InstantonKnot.exists_diffeomorph_circle
  have h0 : IsFundamentalCycle (FlatTorus.orientation 1) (FlatTorus.cubeCycle 1) :=
    FlatTorus.isFundamentalCycle_cubeCycle 0
  have h := h0.push_diffeomorph κ (preserves_flatTorus κ hκ)
  rw [FlatTorus.cubeCycle_one_eq_single, singularChainPush_single_ofMap] at h
  convert h using 3
  refine ContinuousMap.ext fun t => ?_
  refine Eq.trans ?_ (hκ (FlatTorus.ofCircle (FiniteGauge.circleLoopSimplex t))).symm
  exact AddCircle.homeomorphCircle_apply one_ne_zero _

end Published3.Links.CircleFamily
