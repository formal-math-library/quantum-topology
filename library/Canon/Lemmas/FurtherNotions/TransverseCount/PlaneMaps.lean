/-
The affine maps of the two factors of the box preserve orientation.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.BoxMap
import Canon.Lemmas.Manifold.Orientation.LocalSign

/-!
# The two factors of the box

The affine maps `frontTriangle` and `backSquare` of the plane have positive determinants, so a map
read through them keeps its local sign.

## Main results

* `Manifold.Orientation.HasLocalSign.comp_frontTriangle`
* `Manifold.Orientation.HasLocalSign.comp_backSquare`
-/

open FloerTheory.NegativeDefinite.TraceSquare Module

noncomputable section

namespace TransverseCount

/-- The linear part of `frontTriangle`. -/
def frontLinear : Plane ≃ₗ[ℝ] Plane where
  toFun w := !₂[-(3 / 8) * w 0, Real.sqrt 3 / 8 * w 0 - Real.sqrt 3 / 4 * w 1]
  invFun u := !₂[-(8 / 3) * u 0, -(4 / 3) * u 0 - 4 / Real.sqrt 3 * u 1]
  map_add' a b := by ext k; fin_cases k <;> simp <;> ring
  map_smul' t a := by ext k; fin_cases k <;> simp <;> ring
  left_inv w := by
    have : Real.sqrt 3 ≠ 0 := by positivity
    ext k; fin_cases k <;> simp <;> field_simp; ring
  right_inv u := by
    have : Real.sqrt 3 ≠ 0 := by positivity
    ext k; fin_cases k <;> simp <;> field_simp; ring

/-- The linear part of `backSquare`. -/
def backLinear : Plane ≃ₗ[ℝ] Plane := LinearEquiv.smulOfNeZero ℝ Plane (2 : ℝ) two_ne_zero

theorem det_frontLinear_pos : 0 < LinearMap.det frontLinear.toLinearMap := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, frontLinear]

theorem det_backLinear_pos : 0 < LinearMap.det backLinear.toLinearMap := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, backLinear]

theorem frontTriangle_eq (w : Plane) : frontTriangle w = frontLinear w + !₂[1 / 4, 0] := by
  ext k; fin_cases k <;> simp [frontTriangle, frontLinear] <;> ring

theorem backSquare_eq (w : Plane) : backSquare w = backLinear w + !₂[-1, -1] := by
  ext k; fin_cases k <;> simp [backSquare, backLinear] <;> ring

end TransverseCount

namespace Manifold.Orientation.HasLocalSign

open TransverseCount

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Orientation I M}
  {f : Plane → M} {w : Plane} {s : ℤ}

theorem comp_frontTriangle (h : o.HasLocalSign f (frontTriangle w) s) :
    o.HasLocalSign (fun w => f (frontTriangle w)) w s := by
  rw [frontTriangle_eq] at h
  have := h.comp_linear_add frontLinear.toContinuousLinearEquiv _
    (Or.inl ⟨rfl, det_frontLinear_pos⟩)
  rw [one_mul] at this
  exact this.congr (Filter.Eventually.of_forall fun w => congrArg f (frontTriangle_eq w).symm)

theorem comp_backSquare (h : o.HasLocalSign f (backSquare w) s) :
    o.HasLocalSign (fun w => f (backSquare w)) w s := by
  rw [backSquare_eq] at h
  have := h.comp_linear_add backLinear.toContinuousLinearEquiv _
    (Or.inl ⟨rfl, det_backLinear_pos⟩)
  rw [one_mul] at this
  exact this.congr (Filter.Eventually.of_forall fun w => congrArg f (backSquare_eq w).symm)

end Manifold.Orientation.HasLocalSign
