/-
The curvature of the reducible connection over the product with a smaller torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SmallTorus

/-!
# The curvature of the reducible connection

The connection of the line bundle over the product of the round sphere and a smaller flat torus is
not anti-self-dual.

## Main result

* `FurtherProofs.InstantonKnot.selfDualCurvature_wallLine`: the self-dual part of its curvature.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Metric Real

noncomputable section

namespace FurtherProofs.InstantonKnot

variable (r : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2)

/-- The curvature of the reducible connection. -/
theorem curvature_wallLine (i j : Fin 4) : (wallLine r).toQuaternionBundle.curvature 0 i j x =
    (planeForm 0 1 i j - exp r ^ 2 * planeForm 2 3 i j) • ((Complex.I : ℂ) : ℍ[ℝ]) := by
  have hk := (wallMetric r).mem_source_index x
  obtain ⟨a, b, hab, ht⟩ := (isSurfaceTimesPlane_wallMetric r).exists_turn_eq hk
  have h1 (i j : Fin 4) : (wallLine r).gaugeCurvature ((wallMetric r).index x) i j x / 2 =
      planeForm 0 1 i j - exp r ^ 2 * planeForm 2 3 i j := by
    have h := smul_left_injective ℝ (mul_ne_zero Complex.I_ne_zero one_ne_zero)
      (((wallLine r).gaugeCurvature_toMetricBundle hk i j 1).symm.trans
        ((hasConstantCurvature_wallLine r).gaugeCurvature hk i j 1))
    linear_combination h / 2
  have h2 : lineTurn ((wallLine r).phase ((wallMetric r).index x) x) ((Complex.I : ℂ) : ℍ[ℝ]) =
      ((Complex.I : ℂ) : ℍ[ℝ]) := by
    ext <;> simp [lineTurn_apply]
  rw [QuaternionBundle.curvature, LinearIsometryEquiv.symm_apply_eq, map_smul]
  refine Eq.trans ?_ (congrArg _ h2.symm)
  simp only [LineBundle.curvature_localForm_zero, h1, smul_smul, ← Finset.sum_smul]
  refine congrArg (· • _) ?_
  simp only [ht, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [planeForm] <;> grind

/-- **The self-dual part of the curvature** of the reducible connection. -/
theorem selfDualCurvature_wallLine (i : Fin 3) :
    (wallLine r).toQuaternionBundle.selfDualCurvature 0 i x =
      (if i = 0 then 1 - exp r ^ 2 else 0) • ((Complex.I : ℂ) : ℍ[ℝ]) := by
  rw [QuaternionBundle.selfDualCurvature, PropertyP.selfDual]
  simp only [curvature_wallLine, ← add_smul]
  refine congrArg (· • _) ?_
  fin_cases i <;> simp [planeForm, sub_eq_add_neg]

end FurtherProofs.InstantonKnot
