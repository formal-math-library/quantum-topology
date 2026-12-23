/-
Linear maps of the torus in the theory of flat connections.
-/
import Canon.Lemmas.Bordism.PushLagrangian
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.Manifold.TorusMatrixCohomology
import Canon.Lemmas.FurtherNotions.MappingCylinder.FlatTheory
import Canon.Lemmas.Surface.FlatTorusClass

/-!
# The torus in the theory of flat connections

The connections of a torus which extend over a 3-manifold with this boundary form a line in the
plane of all connections.  A linear map of the torus which keeps the vector of the 3-manifold up to
a factor keeps this line.

## Main results

All names lie in `FurtherNotions.IsBHMVRepresentation.FlatTheory`.

* `exists_forall_quadratic_eq_zero`: an equation for the line.
* `transport_ne_smul`: a map with complex eigenvalues keeps no line.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Manifold.FlatTorus Set

noncomputable section

namespace FurtherNotions.IsBHMVRepresentation.FlatTheory

/-- **Linear maps of the torus and a 3-manifold with this boundary.**  The periods `x` and `y` of a
connection which extends over the 3-manifold satisfy a quadratic equation for every linear map that
keeps the vector of the 3-manifold up to a factor. -/
theorem exists_forall_quadratic_eq_zero (H : BordismB (ClosedOrientedManifold.empty 2) flatTorus) :
    ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ ∀ (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (c : ℂ),
      transport (matrixDiffeo M).toHomeomorph (vector H.outEnd (∅ : Set H.carrier)) =
          c • vector H.outEnd (∅ : Set H.carrier) →
        M.1 0 1 * x ^ 2 + (M.1 1 1 - M.1 0 0) * x * y - M.1 1 0 * y ^ 2 = 0 := by
  have hβ := isIntersectionForm_flatTorus_periodForm ℝ
  obtain ⟨β₀, hβ₀, hL₀⟩ := ExtendedSurface.empty.isLagrangian
  have hL := H.isLagrangianB_pushLagrangian hβ₀ hβ hL₀
  have hr : H.pushLagrangian _ = _ := pushLagrangian_of_isEmpty H ExtendedSurface.empty.lagrangian
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun h =>
    not_isLagrangian_periodForm_bot ℝ (h ▸ hL)
  refine ⟨periodOne ℝ v, periodTwo ℝ v, ?_, fun M c h => ?_⟩
  · by_contra! h0
    exact hv0 (eq_of_periodOne_eq_of_periodTwo_eq ℝ (by rw [h0.1, map_zero])
      (by rw [h0.2, map_zero]))
  have hw : pullback (matrixDiffeo M).toHomeomorph v ∈
      H.pushLagrangian ExtendedSurface.empty.lagrangian := hr ▸ pullback_mem_range h (hr ▸ hv)
  have h2 : periodOne ℝ v * periodTwo ℝ (pullback (matrixDiffeo M).toHomeomorph v) -
      periodTwo ℝ v * periodOne ℝ (pullback (matrixDiffeo M).toHomeomorph v) = 0 := hL.1 v hv _ hw
  have e1 : periodOne ℝ (pullback (matrixDiffeo M).toHomeomorph v) = _ :=
    periodOne_map_matrixContinuousMap ℝ M.1 v
  have e2 : periodTwo ℝ (pullback (matrixDiffeo M).toHomeomorph v) = _ :=
    periodTwo_map_matrixContinuousMap ℝ M.1 v
  rw [e1, e2, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul] at h2
  linear_combination h2

/-- A linear map of the torus whose matrix has complex eigenvalues keeps the vector of no 3-manifold
with this boundary. -/
theorem transport_ne_smul {M : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hM : M.1.trace ^ 2 < 4)
    (H : BordismB (ClosedOrientedManifold.empty 2) flatTorus) (c : ℂ) :
    transport (matrixDiffeo M).toHomeomorph (vector H.outEnd (∅ : Set H.carrier)) ≠
      c • vector H.outEnd (∅ : Set H.carrier) := by
  intro h
  obtain ⟨x, y, hxy, hq⟩ := exists_forall_quadratic_eq_zero H
  have hq := hq M c h
  have hd : (M.1 0 0 : ℝ) * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    exact_mod_cast (Matrix.det_fin_two M.1).symm.trans M.2
  have ht : ((M.1 0 0 : ℝ) + M.1 1 1) ^ 2 < 4 := by
    exact_mod_cast Matrix.trace_fin_two M.1 ▸ hM
  rcases hxy with h | h
  · have h1 := mul_pos (sub_pos.2 ht) (sq_pos_of_ne_zero h)
    have h2 := sq_nonneg (2 * M.1 1 0 * y - (M.1 1 1 - M.1 0 0) * x)
    refine lt_irrefl (0 : ℝ) ?_
    linear_combination h1 + h2 - 4 * M.1 1 0 * hq - 4 * x ^ 2 * hd
  · have h1 := mul_pos (sub_pos.2 ht) (sq_pos_of_ne_zero h)
    have h2 := sq_nonneg (2 * M.1 0 1 * x + (M.1 1 1 - M.1 0 0) * y)
    refine lt_irrefl (0 : ℝ) ?_
    linear_combination h1 + h2 + 4 * M.1 0 1 * hq - 4 * y ^ 2 * hd

/-- The linear map of a product of matrices acts by the product of the actions. -/
theorem transport_matrixDiffeo_mul (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (φ : Space (Manifold.FlatTorus 2)) :
    transport (matrixDiffeo (M * N)).toHomeomorph φ =
      transport (matrixDiffeo M).toHomeomorph (transport (matrixDiffeo N).toHomeomorph φ) := by
  rw [← transport_trans]
  exact congrArg (transport · φ) (Homeomorph.ext fun q => matrixMap_mul M.1 N.1 q)

/-- The two forms of the linear map of the torus with an integer matrix agree. -/
theorem matrixDiffeo_eq_flatSL (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (x : Manifold.FlatTorus 2) :
    matrixDiffeo M x = (Surface.flatSL M : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2) x := by
  obtain ⟨x, rfl⟩ := proj_surjective x
  rw [Surface.flatSL_proj, matrixDiffeo_proj]
  congr 1
  ext i
  fin_cases i <;> simp [latticeMap_apply, Fin.sum_univ_two]

end FurtherNotions.IsBHMVRepresentation.FlatTheory
