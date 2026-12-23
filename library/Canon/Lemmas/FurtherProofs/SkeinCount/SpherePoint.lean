/-
Three-space in the three-sphere by the stereographic projection.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.KnotLagrangian
import Canon.Lemmas.Knot.Stereographic

/-!
# Three-space in the three-sphere

The map `SkeinCount.spherePoint` is the inverse of the stereographic projection of the three-sphere
from `(1, 0, 0, 0)`.  It is conformal and reverses the orientation.

## Main results

* `SkeinCount.eq_spherePoint_iff`: it is the inverse of the projection.
* `SkeinCount.inner_fderiv_spherePoint`: it is conformal.
* `SkeinCount.det_fderiv_spherePoint`: it reverses the orientation.
-/

open Metric Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SkeinCount

/-- The inverse of the stereographic projection, in coordinates. -/
theorem spherePoint_apply (x : EuclideanSpace ℝ (Fin 3)) : spherePoint x =
    !₂[(‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2), 2 * x 0 / (1 + ‖x‖ ^ 2), 2 * x 1 / (1 + ‖x‖ ^ 2),
      2 * x 2 / (1 + ‖x‖ ^ 2)] := by
  rw [add_comm 1 (‖x‖ ^ 2)]
  simp [spherePoint, Knot.stereoInv_apply]

/-- Its values lie in the unit sphere. -/
theorem norm_spherePoint (x : EuclideanSpace ℝ (Fin 3)) : ‖spherePoint x‖ = 1 := by
  have h := congrArg (· ^ 2) (norm_eq_of_mem_sphere (Knot.stereoInv x))
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← h]
  simp only [Knot.norm_sq_eq_sum_four, spherePoint, Matrix.cons_val]
  ring

/-- It is smooth. -/
theorem contDiff_spherePoint : ContDiff ℝ ∞ spherePoint := by
  have h := contDiff_euclidean.1 Knot.contDiff_coe_stereoInv
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> exact h _

/-- Its derivative. -/
theorem hasFDerivAt_spherePoint (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4), HasFDerivAt spherePoint D x ∧
      ∀ u, D u = (2 / (1 + ‖x‖ ^ 2)) • !₂[0, u 0, u 1, u 2] -
        ((2 / (1 + ‖x‖ ^ 2)) ^ 2 * ⟪x, u⟫) • !₂[-1, x 0, x 1, x 2] := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearMap.toContinuousLinearMap {
      toFun := fun x => !₂[0, x 0, x 1, x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun a x => by ext i; fin_cases i <;> simp }
  have hp : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => 2 * (1 + ‖x‖ ^ 2)⁻¹)
      ((2 : ℝ) • (-((1 + ‖x‖ ^ 2) ^ 2)⁻¹) • (2 : ℕ) • innerSL ℝ x) x :=
    (((hasDerivAt_inv hp).comp_hasFDerivAt x
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1)).const_mul 2)
  have h2 := (h1.smul (L.hasFDerivAt.sub_const (EuclideanSpace.single 0 1))).add_const
    (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
  refine ⟨_, h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_), fun u => ?_⟩
  · have hp : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
    show spherePoint y = (2 * (1 + ‖y‖ ^ 2)⁻¹) •
      (!₂[0, y 0, y 1, y 2] - EuclideanSpace.single 0 1) + EuclideanSpace.single 0 1
    rw [spherePoint_apply]
    ext i
    fin_cases i <;> simp <;> field_simp
    ring
  · ext i
    fin_cases i <;> simp [L] <;> field_simp <;> ring

/-- **It is conformal**: its derivative multiplies inner products by `4 / (1 + |x|²)²`. -/
theorem inner_fderiv_spherePoint (x u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪fderiv ℝ spherePoint x u, fderiv ℝ spherePoint x v⟫ = (2 / (1 + ‖x‖ ^ 2)) ^ 2 * ⟪u, v⟫ := by
  obtain ⟨D, hD, hDu⟩ := hasFDerivAt_spherePoint x
  have hp : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h : 2 / (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) = 2 := div_mul_cancel₀ 2 hp
  rw [hD.fderiv, hDu, hDu]
  generalize 2 / (1 + ‖x‖ ^ 2) = c at h
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_four, PiLp.sub_apply,
    PiLp.smul_apply, Matrix.cons_val, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  linear_combination (c ^ 3 * (u 0 * x 0 + u 1 * x 1 + u 2 * x 2) *
    (v 0 * x 0 + v 1 * x 1 + v 2 * x 2)) * h

/-- **It reverses the orientation**, if the sphere is oriented by its outward normal. -/
theorem det_fderiv_spherePoint (x u v w : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      ![spherePoint x, fderiv ℝ spherePoint x u, fderiv ℝ spherePoint x v,
        fderiv ℝ spherePoint x w] =
      -(2 / (1 + ‖x‖ ^ 2)) ^ 3 * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![u, v, w] := by
  obtain ⟨D, hD, hDu⟩ := hasFDerivAt_spherePoint x
  have hp : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h : 2 / (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) = 2 := div_mul_cancel₀ 2 hp
  have h1 : spherePoint x =
      (2 / (1 + ‖x‖ ^ 2)) • !₂[-1, x 0, x 1, x 2] + !₂[1, 0, 0, 0] := by
    rw [spherePoint_apply]
    ext i
    fin_cases i <;> simp <;> field_simp
    ring
  rw [hD.fderiv, hDu, hDu, hDu, h1]
  generalize 2 / (1 + ‖x‖ ^ 2) = c at h
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h
  rw [Module.Basis.det_apply, Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [Module.Basis.toMatrix_apply, Fin.succAbove, PiLp.inner_apply, Fin.sum_univ_three]
  linear_combination (-c ^ 3 * (u 0 * v 1 * w 2 - u 0 * w 1 * v 2 - v 0 * u 1 * w 2 +
    v 0 * w 1 * u 2 + w 0 * u 1 * v 2 - w 0 * v 1 * u 2)) * h

/-- **The projection.**  The value is the second point of the sphere on the line from the pole
`(1, 0, 0, 0)` through `(0, x)`. -/
theorem eq_spherePoint_iff {x : EuclideanSpace ℝ (Fin 3)} {y : EuclideanSpace ℝ (Fin 4)} :
    y = spherePoint x ↔ ‖y‖ = 1 ∧ y ≠ !₂[1, 0, 0, 0] ∧
      ∃ t : ℝ, y = (1 - t) • !₂[1, 0, 0, 0] + t • !₂[0, x 0, x 1, x 2] := by
  have hp : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h0 : ∀ t : ℝ, (1 - t) • !₂[1, 0, 0, 0] + t • !₂[0, x 0, x 1, x 2] =
      (!₂[1 - t, t * x 0, t * x 1, t * x 2] : EuclideanSpace ℝ (Fin 4)) := fun t => by
    ext i
    fin_cases i <;> simp
  have h1 : spherePoint x = !₂[1 - 2 / (1 + ‖x‖ ^ 2), 2 / (1 + ‖x‖ ^ 2) * x 0,
      2 / (1 + ‖x‖ ^ 2) * x 1, 2 / (1 + ‖x‖ ^ 2) * x 2] := by
    rw [spherePoint_apply]
    ext i
    fin_cases i <;> simp <;> field_simp
    ring
  simp only [h0]
  constructor
  · rintro rfl
    refine ⟨norm_spherePoint x, fun h => ?_, _, h1⟩
    have := congrArg (fun y => y 0) (h1.symm.trans h)
    simp [hp] at this
  · rintro ⟨hy, hne, t, rfl⟩
    have ht : t ≠ 0 := fun h => hne (by subst h; ext i; fin_cases i <;> simp)
    have h2 : t * (1 + ‖x‖ ^ 2) = 2 := by
      have := congrArg (· ^ 2) hy
      rw [Knot.norm_sq_eq_sum_three]
      simp only [Knot.norm_sq_eq_sum_four, Matrix.cons_val, one_pow] at this
      refine mul_left_cancel₀ ht ?_
      linear_combination this
    rw [h1, eq_div_of_mul_eq hp h2]

/-- It is injective. -/
theorem injective_spherePoint : Function.Injective spherePoint := fun x y h =>
  Knot.stereoInv_injective (Subtype.ext (PiLp.ext fun i => by
    have h1 (j) := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y j) h
    fin_cases i
    exacts [h1 1, h1 2, h1 3, h1 0]))

/-- It misses the pole alone. -/
theorem range_spherePoint : range spherePoint = sphere 0 1 \ {!₂[1, 0, 0, 0]} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨mem_sphere_zero_iff_norm.2 (norm_spherePoint x), (eq_spherePoint_iff.1 rfl).2.1⟩
  · rintro ⟨hy, hne⟩
    have hy' := mem_sphere_zero_iff_norm.1 hy
    have h3 : 1 - y 0 ≠ 0 := fun h => hne <| by
      have := congrArg (· ^ 2) hy'
      simp only [Knot.norm_sq_eq_sum_four, one_pow] at this
      have h0 : y 0 = 1 := by linarith
      rw [h0] at this
      have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
      have h2 : y 2 = 0 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
      have h3 : y 3 = 0 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
      ext i
      fin_cases i <;> simp [h0, h1, h2, h3]
    refine ⟨!₂[y 1 / (1 - y 0), y 2 / (1 - y 0), y 3 / (1 - y 0)], (eq_spherePoint_iff.2
      ⟨hy', hne, 1 - y 0, ?_⟩).symm⟩
    ext i
    fin_cases i <;> simp <;> field_simp

end SkeinCount
