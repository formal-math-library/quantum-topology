/-
The degeneration of the charts of a bifold of the three-sphere along the singular set.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.InstantonFloer.Webs.Bifold
import Canon.Lemmas.GaugeAnalysis.WebAtlas.Signs

/-!
# Orientations see only the free points

A chart of a bifold of the three-sphere is constant on the orbits of its local group.  At a point
fixed by a non-trivial sign change its derivative therefore vanishes on the reversed axes, so the
determinant by which the orientation of charts is read is zero there.  A condition asking this
determinant to be positive at every point would exclude every atlas with a singular point; this is
why it is asked at free points alone.

## Main results

* `GaugeAnalysis.WebAtlas.det_frame_eq_zero`: the determinant at a point which is not free.
* `GaugeAnalysis.WebAtlas.exists_det_frame_eq_zero`: such a point, if the singular set is not empty.
-/

open scoped Manifold ContDiff
open Set Filter Metric InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace GaugeAnalysis.WebAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- In coordinates `c` of the bifold, the derivative of a chart at a point fixed by a sign change
kills the reversed axes. -/
theorem fderiv_chart_single_eq_zero (A : BifoldAtlas 3 I M S) (c : M → V) {i : A.Index} {x : E3}
    (hx : x ∈ A.domain i) {s : Fin 3 → ℤˣ} (hs : s ∈ signGroup (A.axes i))
    (hfix : signAct s x = x) {k : Fin 3} (hk : s k = -1) :
    fderiv ℝ (fun y => c (A.chart i y)) x (EuclideanSpace.single k 1) = 0 := by
  set f : E3 → V := fun y => c (A.chart i y) with hf
  have he : f ∘ signEquiv s =ᶠ[nhds x] f := by
    filter_upwards [(A.isOpen_domain i).mem_nhds hx] with y hy
    exact congrArg c
      ((A.chart_eq_iff i y hy _ (A.stable_domain i s hs hy)).2 ⟨s, hs, rfl⟩).symm
  have hc := (signEquiv s).comp_right_fderiv (f := f) (x := x)
  rw [he.fderiv_eq, signEquiv_apply, hfix] at hc
  have hneg : signEquiv s (EuclideanSpace.single k 1) = -EuclideanSpace.single k (1 : ℝ) := by
    refine coord_ext fun m => ?_
    by_cases hm : m = k
    · subst hm; simp [hk]
    · simp [hm]
  have hv := DFunLike.congr_fun hc (EuclideanSpace.single k 1)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hv
  rw [hneg, map_neg] at hv
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at hv
  exact (smul_eq_zero.1 hv).resolve_left two_ne_zero

/-- At a point which is not free the point and the images of the coordinate vectors span no
positive basis: the determinant is zero. -/
theorem det_frame_eq_zero {T : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (A : BifoldAtlas 3 (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) T) {i : A.Index} {x : E3}
    (hx : x ∈ A.domain i) (hfree : ¬ IsFree (A.axes i) x) :
    (Matrix.of fun (r c : Fin 4) =>
      (Fin.cons ((A.chart i x : EuclideanSpace ℝ (Fin 4)))
        (fun μ => fderiv ℝ (fun y => (A.chart i y : EuclideanSpace ℝ (Fin 4))) x
          (EuclideanSpace.single μ 1)) : Fin 4 → EuclideanSpace ℝ (Fin 4)) r c).det = 0 := by
  simp only [IsFree, not_forall] at hfree
  obtain ⟨s, hs, hfix, hne⟩ := hfree
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  have hk' : s k = -1 := (Int.units_eq_one_or _).resolve_left hk
  refine Matrix.det_eq_zero_of_row_eq_zero k.succ fun c => ?_
  simp [fderiv_chart_single_eq_zero A Subtype.val hx hs hfix hk']

/-- Over a singular point the determinant vanishes in some chart, so it is not positive at every
point of an atlas whose singular set is not empty. -/
theorem exists_det_frame_eq_zero {T : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (A : BifoldAtlas 3 (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) T) (hS : T.Nonempty) :
    ∃ i, ∃ x ∈ A.domain i, ¬ IsFree (A.axes i) x ∧
      (Matrix.of fun (r c : Fin 4) =>
        (Fin.cons ((A.chart i x : EuclideanSpace ℝ (Fin 4)))
          (fun μ => fderiv ℝ (fun y => (A.chart i y : EuclideanSpace ℝ (Fin 4))) x
            (EuclideanSpace.single μ 1)) : Fin 4 → EuclideanSpace ℝ (Fin 4)) r c).det = 0 := by
  obtain ⟨p, hp⟩ := hS
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  have hnf := (A.chart_mem_iff i x hx).1 hp
  exact ⟨i, x, hx, hnf, det_frame_eq_zero A hx hnf⟩

end GaugeAnalysis.WebAtlas

end
