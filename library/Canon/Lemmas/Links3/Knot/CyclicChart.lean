/-
A chart of `ℝ³` that permutes the coordinates.
-/
import Canon.Lemmas.Knot.SeifertMatrixTransport

/-!
# The chart `(x, y, z) ↦ (z, x + 1, y)`

The map `(x, y, z) ↦ (z, x + 1, y)` carries the horizontal plane to the plane where the first
coordinate is zero.  On the box of the points with `|x| < 1/2` and `|y| < 1/2` it is a chart of `ℝ³`
(`Published3.CyclicChart.chart`), and its derivative has the determinant `1`
(`Published3.CyclicChart.det_fderiv_homeo`).
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

-- `ℝ³` is a manifold over itself in this way, not by way of the category of spaces.
attribute [local instance 2000] chartedSpaceSelf

namespace Published3.CyclicChart

/-- The map `(x, y, z) ↦ (z, x + 1, y)`. -/
def homeo : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p 2, p 0 + 1, p 1]
  invFun q := !₂[q 1 - 1, q 2, q 0]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv q := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The map `(x, y, z) ↦ (z, x + 1, y)` is smooth. -/
theorem contDiff_homeo : ContDiff ℝ ∞ homeo := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.add contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff

/-- The inverse of `(x, y, z) ↦ (z, x + 1, y)` is smooth. -/
theorem contDiff_homeo_symm : ContDiff ℝ ∞ homeo.symm := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.sub contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff

/-- The derivative of `(x, y, z) ↦ (z, x + 1, y)` is the cyclic permutation of the coordinates. -/
theorem fderiv_homeo (q w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ homeo q w = !₂[w 2, w 0, w 1] := by
  have key : ∀ (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (c : ℝ),
      (∀ p, homeo p i = f p + c) → fderiv ℝ homeo q w i = f w := fun i f c hf => by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q
      (contDiff_homeo.differentiable (by simp) q).hasFDerivAt
    have h' : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) i ∘ homeo) f q := by
      rw [show EuclideanSpace.proj (𝕜 := ℝ) i ∘ homeo = fun p => f p + c from funext hf]
      exact f.hasFDerivAt.add_const c
    exact congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => T w) (h.unique h')
  ext i
  fin_cases i
  · exact key 0 (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) 0 fun p => (add_zero _).symm
  · exact key 1 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) 1 fun p => rfl
  · exact key 2 (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) 0 fun p => (add_zero _).symm

/-- The derivative of `(x, y, z) ↦ (z, x + 1, y)` has the determinant `1`. -/
theorem det_fderiv_homeo (q : EuclideanSpace ℝ (Fin 3)) : (fderiv ℝ homeo q).det = 1 := by
  have h := Knot.det_rows_map (fderiv ℝ homeo q) !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1]
  simpa [fderiv_homeo, Matrix.det_fin_three] using h.symm

/-- The map `(x, y, z) ↦ (z, x + 1, y)` on the box of points with `|x| < 1/2` and `|y| < 1/2`. -/
def chart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  homeo.toOpenPartialHomeomorph.restrOpen {p | |p 0| < 1 / 2 ∧ |p 1| < 1 / 2}
    (by
      have h (i : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p i| := by fun_prop
      exact (isOpen_lt (h 0) continuous_const).inter (isOpen_lt (h 1) continuous_const))

/-- The domain of the chart is the box. -/
theorem mem_source {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ chart.source ↔ |p 0| < 1 / 2 ∧ |p 1| < 1 / 2 := by
  simp [chart]

/-- The map on the box is a chart of `ℝ³`. -/
theorem chart_mem_maximalAtlas :
    chart ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) := by
  refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ ?_
  have h1 : ContDiffOn ℝ ∞ chart chart.source := contDiff_homeo.contDiffOn
  have h2 : ContDiffOn ℝ ∞ chart.symm chart.target := contDiff_homeo_symm.contDiffOn
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  exact ⟨by simpa [contDiffPregroupoid] using h1, by simpa [contDiffPregroupoid] using h2⟩

end Published3.CyclicChart
