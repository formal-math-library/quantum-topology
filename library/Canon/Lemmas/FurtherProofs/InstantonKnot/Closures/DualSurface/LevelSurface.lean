/-
Subsets of a 3-manifold that charts flatten are smooth surfaces.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Flattened surfaces in a 3-manifold without boundary

A subset of a smooth 3-manifold that some chart at each of its points carries to the plane of
vanishing first coordinate is a smooth surface: the other two coordinates of the charts are a
smooth atlas, in which the inclusion is an immersion.

## Main results

* `InstantonKnot.exists_surface_of_slice`: the surface.
-/

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The plane as the plane of vanishing first coordinate. -/
def planeIn : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[0, u 0, u 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun r u => by ext i; fin_cases i <;> simp }

/-- The last two coordinates. -/
def planeOut : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[q 1, q 2]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun r u => by ext i; fin_cases i <;> simp }

theorem planeIn_apply_zero (u : EuclideanSpace ℝ (Fin 2)) : planeIn u 0 = 0 := rfl

theorem planeOut_planeIn (u : EuclideanSpace ℝ (Fin 2)) : planeOut (planeIn u) = u := by
  ext i
  fin_cases i <;> rfl

theorem planeIn_planeOut {q : EuclideanSpace ℝ (Fin 3)} (hq : q 0 = 0) :
    planeIn (planeOut q) = q := by
  ext i
  fin_cases i
  · exact hq.symm
  · rfl
  · rfl

variable {Y : Type*} [TopologicalSpace Y] {S : Set Y}

open Classical in
/-- The chart of a surface from a chart that flattens it. -/
def sliceChart (e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3)))
    (he : ∀ y ∈ e.source, y ∈ S ↔ e y 0 = 0) (x : S) :
    OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)) where
  toFun y := planeOut (e y)
  invFun u := if h : planeIn u ∈ e.target then
    ⟨e.symm (planeIn u), by
      rw [he _ (e.map_target h), e.right_inv h, planeIn_apply_zero]⟩ else x
  source := {y | (y : Y) ∈ e.source}
  target := {u | planeIn u ∈ e.target}
  map_source' y hy := by
    show planeIn (planeOut (e y)) ∈ e.target
    rw [planeIn_planeOut ((he y hy).1 y.2)]
    exact e.map_source hy
  map_target' u hu := by
    rw [dif_pos (show planeIn u ∈ e.target from hu)]
    exact e.map_target hu
  left_inv' y hy := by
    have h : planeIn (planeOut (e y)) = e y := planeIn_planeOut ((he y hy).1 y.2)
    rw [dif_pos (by rw [h]; exact e.map_source hy)]
    exact Subtype.ext ((congrArg e.symm h).trans (e.left_inv hy))
  right_inv' u hu := by
    rw [dif_pos (show planeIn u ∈ e.target from hu)]
    show planeOut (e (e.symm (planeIn u))) = u
    rw [e.right_inv hu, planeOut_planeIn]
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage planeIn.continuous
  continuousOn_toFun := planeOut.continuous.comp_continuousOn
    (e.continuousOn.comp continuous_subtype_val.continuousOn fun y hy => hy)
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine (e.continuousOn_symm.comp planeIn.continuous.continuousOn fun u hu => hu).congr
      fun u hu => ?_
    rw [comp_apply, dif_pos (show planeIn u ∈ e.target from hu)]
    rfl

theorem sliceChart_symm_val {e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3))}
    {he : ∀ y ∈ e.source, y ∈ S ↔ e y 0 = 0} {x : S} {u : EuclideanSpace ℝ (Fin 2)}
    (hu : planeIn u ∈ e.target) : ((sliceChart e he x).symm u : Y) = e.symm (planeIn u) :=
  congrArg Subtype.val (dif_pos hu)

/-- **Flattened subsets are surfaces.** -/
theorem exists_surface_of_slice [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (h : ∀ x ∈ S, ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ Y, x ∈ e.source ∧
      ∀ y ∈ e.source, y ∈ S ↔ e y 0 = 0) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S),
      ContMDiff (𝓡 2) (𝓡 3) ∞ (Subtype.val : S → Y) ∧
        ∀ x : S, Injective (mfderiv (𝓡 2) (𝓡 3) (Subtype.val : S → Y) x) := by
  choose e he hx hiff using fun x : S => h x x.2
  let d : S → OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)) := fun x =>
    sliceChart (e x) (hiff x) x
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    { atlas := range d
      chartAt := d
      mem_chart_source := hx
      chart_mem_atlas := mem_range_self }
  have hsymm : ∀ x, ContMDiffOn (𝓡 2) (𝓡 3) ∞ (fun u => ((d x).symm u : Y)) (d x).target := fun x =>
    ((contMDiffOn_symm_of_mem_maximalAtlas (he x)).comp planeIn.contMDiff.contMDiffOn
      fun u hu => hu).congr fun u hu => sliceChart_symm_val hu
  have hm : IsManifold (𝓡 2) ∞ S := by
    refine isManifold_of_contDiffOn (𝓡 2) ∞ S ?_
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id, range_id, inter_univ]
    exact contMDiffOn_iff_contDiffOn.1 (planeOut.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas (he b)).comp ((hsymm a).mono inter_subset_left)
        fun u hu => hu.2))
  have hd : ∀ x, ContMDiffAt (𝓡 2) (𝓡 2) ∞ (d x) x := fun x =>
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (mem_range_self x)) (hx x)
  have hval : ContMDiff (𝓡 2) (𝓡 3) ∞ (Subtype.val : S → Y) := fun x => by
    have h1 := ((hsymm x).contMDiffAt ((d x).open_target.mem_nhds ((d x).map_source (hx x)))).comp x
      (hd x)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(d x).open_source.mem_nhds (hx x)] with y hy
    exact congrArg Subtype.val ((d x).left_inv hy).symm
  refine ⟨cs, hm, hval, fun x => ?_⟩
  -- the chart is a left inverse of the inclusion
  have hr : MDifferentiableAt (𝓡 3) (𝓡 2) (fun y => planeOut (e x y)) x :=
    (planeOut.contMDiff.contMDiffAt.comp (x : Y) (contMDiffAt_of_mem_maximalAtlas (he x)
      (hx x))).mdifferentiableAt (by simp)
  have h1 : mfderiv (𝓡 2) (𝓡 2) (d x) x = _ := mfderiv_comp (f := (Subtype.val : S → Y))
    (g := fun y => planeOut (e x y)) x hr ((hval x).mdifferentiableAt (by simp))
  have h2 : Injective (mfderiv (𝓡 2) (𝓡 2) (d x) x) :=
    (mdifferentiable_chart (I := 𝓡 2) x).mfderiv_injective (hx x)
  rw [h1] at h2
  exact Injective.of_comp h2

end FurtherProofs.InstantonKnot
