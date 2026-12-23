/-
The frames of positive bifold atlases are positive.
-/
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Oriented
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Families
import Canon.Lemmas.FurtherProofs.WebHomology.OfficialBifold

/-!
# The frames of positive atlases

If the charts of a bifold atlas preserve orientations at the free points, then the frames of the
orbifold of the atlas are positive.

## Main results

* `FurtherProofs.WebHomology.isOver_metricFrame`
* `FurtherProofs.WebHomology.isOver_metricFrame_sphere`: positive atlases of the 3-sphere.
-/

open scoped Manifold ContDiff Topology
open Set Module Manifold
open InstantonWeb (BifoldAtlas BifoldMetric Coord IsFree IsPositiveAtlas ThreeSphere)
open FurtherProofs.InstantonKnot (frameSign_sum_smul sum_mul_smul)
open FurtherProofs.InstantonKnot.Official (column exists_frame_eq_sum exists_root root)

noncomputable section

namespace FurtherProofs.WebHomology

open TightWeb Orbifold Orbifold.Official Orbifold.OrbifoldSpace

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space M] {K : Set M}

instance [IsManifold (𝓡 3) ∞ M] (A : BifoldAtlas 3 (𝓡 3) M K) : IsManifold (𝓡 3) ∞ (Bifold A) :=
  inferInstanceAs (IsManifold (𝓡 3) ∞ M)

/-- **The frames of a bifold** are positive if the charts preserve orientations.  The manifold may
have other charts than those of the bifold atlas. -/
theorem isOver_metricFrame [LindelofSpace M] [T2Space M] {A : BifoldAtlas 3 (𝓡 3) M K}
    [ChartedSpace Space (Bifold A)] [IsManifold (𝓡 3) ∞ (Bifold A)] (g : BifoldMetric A)
    (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
    {o : Manifold.Orientation (𝓡 3) (Bifold A)} (h : ∀ i, ∀ x ∈ A.domain i, IsFree (A.axes i) x →
      MDifferentiableAt (M' := Bifold A) (𝓡 3) (𝓡 3) (A.chart i) x ∧
        (Orientation.euclidean 3).PreservesAt o (A.chart i) x) :
    (metricFrame g ho hA).IsOver o := by
  refine ⟨finrank_euclideanSpace_fin, fun (y : Over A) hy => ?_⟩
  have hx := y.coord_mem
  have hf := mem_regular_iff.1 hy
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  let L : Coord 3 →L[ℝ] Coord 3 := mfderiv (M' := Bifold A) (𝓡 3) (𝓡 3) (A.chart y.index) y.coord
  have h1 : frameSign (V := Coord 3) (o.toFun (proj y))
      (fun k => L (EuclideanSpace.single (e k) 1)) = 1 := by
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex e.symm
    have h0 : b.orientation = (Orientation.euclidean 3).toFun y.coord :=
      Basis.orientation_reindex _ _
    refine Eq.trans (congrArg _ (funext fun k => congrArg L ?_))
      ((frameSign_mfderiv_of_preservesAt (h y.index _ hx hf).2 rfl b).trans
        (frameSign_basis_of_eq h0))
    simp [b, e]
  -- the projection is a chart
  let P : Coord 3 →L[ℝ] Coord 3 := mfderiv (𝓡 3) (𝓡 3) (proj : Over A → Bifold A) y
  have h2 (v : Coord 3) :
      P (mfderiv (𝓡 3) (𝓡 3) ((overAtlas A).chart y.index) y.coord v) = L v := by
    have h3 : MDifferentiableAt (𝓡 3) (𝓡 3) (proj : Over A → Bifold A) y := by
      refine MDifferentiableAt.congr_of_eventuallyEq (M' := Bifold A)
        (f := A.chart y.index ∘ Over.coord) ((h y.index _ hx hf).1.comp y
          (Over.contMDiff_coord.mdifferentiableAt (by simp))) ?_
      filter_upwards [y.eventually_index] with z hz
      rw [← chart_coord, hz]
      rfl
    have h4 := ((Over.contMDiffOn_mk y.index).contMDiffAt
      ((A.isOpen_domain y.index).mem_nhds hx)).mdifferentiableAt (by simp)
    have h5 : (proj ∘ Over.mk y.index : _ → Bifold A) =ᶠ[𝓝 y.coord] A.chart y.index := by
      filter_upwards [(A.isOpen_domain y.index).mem_nhds hx] with x hx using proj_mk hx
    have h6 := (mfderiv_comp_of_eq (f := Over.mk y.index) h3 h4 y.mk_coord).symm.trans h5.mfderiv_eq
    rw [y.mk_coord] at h6
    exact congrArg (fun f : Coord 3 →L[ℝ] Coord 3 => f v) h6
  obtain ⟨R, hR, h3⟩ := exists_frame_eq_sum (I := 𝓡 3) (overMetric g) (isOriented_overAtlas A)
    (fun i => hA i.1) hx
  obtain ⟨B, hB, h4⟩ := (isPositive_coverFrame (isIsometry_move g ho hA)).exists_matrix y
    (mem_univ y)
  let Q := root (overMetric g) y.index y.coord
  have h5 : 0 < ((B * R * Q.transpose).submatrix e e).det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2, mul_one]
    exact mul_pos hB ((exists_root (overMetric g) y.index).choose_spec.2 _ hx).1.det_pos
  have h6 (a : Fin 3) : P ((overFrame g hA).frame a y) =
      ∑ b, R a b • ∑ μ, Q μ b • L (EuclideanSpace.single μ 1) := by
    have h0 : (overAtlas A).chart y.index y.coord = y := y.mk_coord
    have h7 := congrArg P (h3 a)
    rw [h0] at h7
    refine h7.trans ((map_sum P _ _).trans (Finset.sum_congr rfl fun b _ => ?_))
    refine (map_smul P _ _).trans (congrArg (R a b • ·) ((h2 _).trans ?_))
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (column (overMetric g) y.index b y.coord),
      map_sum]
    exact Finset.sum_congr rfl fun μ _ => (map_smul L _ _).trans (by simp [column, Q])
  refine Eq.trans (congrArg _ (funext fun k => ?_)) (frameSign_sum_smul h1 h5)
  refine (congrArg P ((congrArg (fun f : Coord 3 →L[ℝ] Coord 3 => f _) mfderiv_id.symm).trans
    (h4 (e k)))).trans ((map_sum P _ _).trans (Eq.trans ?_ (e.sum_comp fun μ =>
      (B * R * Q.transpose) (e k) μ • L (EuclideanSpace.single μ 1)).symm))
  rw [sum_mul_smul (V := Coord 3), sum_mul_smul (V := Coord 3)]
  exact Finset.sum_congr rfl fun l _ => (map_smul P _ _).trans (congrArg _ (h6 l))

section Sphere

variable {S : Set ThreeSphere} {A : BifoldAtlas 3 (𝓡 3) ThreeSphere S}

/-- The charts of a positive atlas of the 3-sphere preserve orientations at the free points. -/
theorem preservesAt_chart (h : IsPositiveAtlas A) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i)
    (hf : IsFree (A.axes i) x) :
    (Orientation.euclidean 3).PreservesAt (sphereOrientation 3) (A.chart i) x := by
  refine (preservesAt_euclidean_sphereOrientation_iff 3
    ((A.contMDiffAt_chart i x hx hf).mdifferentiableAt (by simp))).2 ?_
  rw [Basis.det_apply, ← Matrix.det_transpose]
  exact h i x hx hf

/-- **The frames of a positive atlas of the 3-sphere** are positive. -/
theorem isOver_metricFrame_sphere (h : IsPositiveAtlas A) (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) :
    (metricFrame g ho hA : MetricFrame (𝓡 3) (Bifold A) 3).IsOver (sphereOrientation 3) :=
  isOver_metricFrame g ho hA fun i x hx hf =>
    ⟨(A.contMDiffAt_chart i x hx hf).mdifferentiableAt (by simp), preservesAt_chart h hx hf⟩

end Sphere

end FurtherProofs.WebHomology
