/-
Two constructions of the charts of a surface in space.
-/
import Canon.Lemmas.Knot.SurfaceAtlas
import Canon.Published3.Manifold.InducedSliceChart

/-!
# Two constructions of the charts of a surface in space

`Knot.HalfPlaneChart F p` is a chart of space that flattens the surface `F` onto a half-plane.  The
proofs make a chart of `F` from its last two coordinates.

## Main results

* `Published3.Links.SurfaceChart.halfPlaneChartEquiv`: the charts of space are the official boundary
  slice charts of the surface.
* `Published3.Links.SurfaceChart.chart_eq`: the two charts of the surface are equal.
-/

open Published2.Submanifold
open scoped Manifold ContDiff

namespace Published3.Links.SurfaceChart

variable {F : Set (EuclideanSpace ℝ (Fin 3))} {p : F}

/-- A chart of space that flattens a surface onto a half-plane is a boundary slice chart. -/
theorem isBoundarySliceChart (d : Knot.HalfPlaneChart F p) :
    IsBoundarySliceChart d.toFlat F 1 (Set.Iio 1) := by
  refine ⟨?_, by simp, fun y hy => ?_⟩
  · refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ ?_
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simpa [contDiffPregroupoid] using ⟨d.contDiffOn, d.contDiffOn_symm⟩
  · refine (OpenPartialHomeomorph.IsImage.of_image_eq d.image_eq hy).symm.trans ?_
    simp [and_comm]

/-- **Charts of space.**  The charts that flatten a surface onto a half-plane near a point are the
official boundary slice charts of the surface that are defined there. -/
def halfPlaneChartEquiv : Knot.HalfPlaneChart F p ≃
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) //
      (p : EuclideanSpace ℝ (Fin 3)) ∈ φ.source ∧ IsBoundarySliceChart φ F 1 (Set.Iio 1)} where
  toFun d := ⟨d.toFlat, d.mem_source, isBoundarySliceChart d⟩
  invFun φ :=
    { toFlat := φ
      mem_source := φ.2.1
      contDiffOn := (contMDiffOn_of_mem_maximalAtlas φ.2.2.mem_maximalAtlas).contDiffOn
      contDiffOn_symm := (contMDiffOn_symm_of_mem_maximalAtlas φ.2.2.mem_maximalAtlas).contDiffOn
      image_eq := OpenPartialHomeomorph.IsImage.image_eq fun x hx => by
        rw [φ.2.2.mem_iff x hx]
        simp [and_comm] }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Agreement.**  The chart of a surface that the proofs make from a flattening chart of space is
the official induced chart. -/
theorem chart_eq (d : Knot.HalfPlaneChart F p) :
    d.chart = inducedChart (k := 2) (isBoundarySliceChart d) rfl p := by
  have e (u : EuclideanSpace ℝ (Fin 2)) :
      ofLastCoordinates (n := 3) (c := 1) rfl u = Knot.planeIncl u := by
    ext i
    fin_cases i <;> simp [ofLastCoordinates, Knot.planeIncl]
  refine OpenPartialHomeomorph.ext _ _ (fun x => Subtype.ext ?_) (fun y => ?_) rfl
  · show !₂[max (d.toFlat x 1) 0, d.toFlat x 2] = WithLp.toLp 2 (Function.update
      (lastCoordinates (n := 3) (c := 1) rfl (d.toFlat x)) 0
        (max (lastCoordinates (n := 3) (c := 1) rfl (d.toFlat x) 0) 0))
    ext i
    fin_cases i <;> simp [lastCoordinates]
  · have hy : ofLastCoordinates (n := 3) (c := 1) rfl y.1 ∈ d.toFlat.target ↔
        Knot.planeIncl y.1 ∈ d.toFlat.target := by rw [e]
    by_cases h : Knot.planeIncl y.1 ∈ d.toFlat.target
    · exact Subtype.ext ((d.chartInv_val h).trans (congrArg d.toFlat.symm (e _).symm)) |>.trans
        (dif_pos (hy.2 h)).symm
    · exact (dif_neg h).trans (dif_neg (e := fun _ => p) fun h' => h (hy.1 h')).symm

end Published3.Links.SurfaceChart
