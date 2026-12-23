/-
The atlas of a smooth surface with boundary in Euclidean 3-space.
-/
import Canon.Lemmas.Knot.SeifertSmoothDiscs
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The atlas of a smooth surface with boundary in `ℝ³`

A subset `F` of `ℝ³` that is flattened by charts of `ℝ³` onto a plane near its points off a set
`C` and onto a half-plane with edge `C` near the points of `C` is a smooth surface with boundary
`C`.  This file builds the atlas: every chart of `ℝ³` that flattens `F` onto a half-plane gives a
chart of `F` with values in the half-plane, a flattening onto a whole plane being first composed
with the exponential in one coordinate.

## Main definitions

* `Knot.HalfPlaneChart F p`: a diffeomorphism between open sets of `ℝ³`, defined at the point `p`
  of `F`, that carries `F` onto the closed half-plane `y₀ = 0`, `y₁ ≥ 0`.
* `Knot.HalfPlaneChart.chart`: the chart `x ↦ (Φ x 1, Φ x 2)` of `F` with values in the
  half-plane.
* `Knot.halfPlaneChartedSpace`: the atlas of these charts.

## Main results

* `Knot.exists_chartedSpace_of_isSurfaceAt`: the atlas makes `F` a smooth surface with boundary
  `C`, realised as a smooth domain of `ℝ³` by the inclusion, which has injective differential.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Knot

/-! ### The coordinate plane -/

/-- The second coordinate of the inclusion of the plane. -/
@[simp] theorem planeIncl_apply_one (u : EuclideanSpace ℝ (Fin 2)) : planeIncl u 1 = u 0 := by
  simp [planeIncl]

/-- The first coordinate of the projection onto the last two coordinates. -/
@[simp] theorem planeProj_apply_zero (y : EuclideanSpace ℝ (Fin 3)) : planeProj y 0 = y 1 := by
  simp [planeProj]

/-- The second coordinate of the projection onto the last two coordinates. -/
@[simp] theorem planeProj_apply_one (y : EuclideanSpace ℝ (Fin 3)) : planeProj y 1 = y 2 := by
  simp [planeProj]

/-- The topology of the half-plane is induced from the plane. -/
theorem isInducing_halfPlane_val :
    Topology.IsInducing (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
  Topology.IsInducing.subtypeVal

/-! ### Charts of space that flatten a set onto a half-plane -/

/-- A chart of `ℝ³` that flattens the set `F` onto a half-plane near its point `p`: a
diffeomorphism `Φ` between open subsets of `ℝ³`, defined at `p`, that carries the part of `F` in
its domain onto the part of the closed half-plane `y₀ = 0`, `y₁ ≥ 0` in its range. -/
structure HalfPlaneChart (F : Set (EuclideanSpace ℝ (Fin 3))) (p : F) where
  /-- The diffeomorphism `Φ`. -/
  toFlat : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
  /-- The point `p` lies in the domain. -/
  mem_source : (p : EuclideanSpace ℝ (Fin 3)) ∈ toFlat.source
  /-- The map `Φ` is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ toFlat toFlat.source
  /-- The inverse of `Φ` is smooth. -/
  contDiffOn_symm : ContDiffOn ℝ ∞ toFlat.symm toFlat.target
  /-- The map `Φ` carries `F` onto the closed half-plane `y₀ = 0`, `y₁ ≥ 0`. -/
  image_eq : toFlat '' (toFlat.source ∩ F) =
    toFlat.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1}

namespace HalfPlaneChart

variable {F : Set (EuclideanSpace ℝ (Fin 3))} {p : F}

/-- A flattening chart carries the points of `F` into the closed half-plane. -/
theorem apply_mem (d : HalfPlaneChart F p) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ F)
    (hs : x ∈ d.toFlat.source) : d.toFlat x 0 = 0 ∧ 0 ≤ d.toFlat x 1 := by
  have h : d.toFlat x ∈ d.toFlat '' (d.toFlat.source ∩ F) := ⟨x, ⟨hs, hx⟩, rfl⟩
  rw [d.image_eq] at h
  exact h.2

/-- The inverse of a flattening chart carries the closed half-plane into `F`. -/
theorem symm_mem (d : HalfPlaneChart F p) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ d.toFlat.target) (h0 : y 0 = 0) (h1 : 0 ≤ y 1) : d.toFlat.symm y ∈ F := by
  have h : y ∈ d.toFlat '' (d.toFlat.source ∩ F) := by
    rw [d.image_eq]
    exact ⟨hy, h0, h1⟩
  obtain ⟨x, ⟨hs, hx⟩, rfl⟩ := h
  rwa [d.toFlat.left_inv hs]

/-- On the points of `F` a flattening chart is determined by its last two coordinates. -/
theorem planeIncl_planeProj_apply (d : HalfPlaneChart F p) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ F) (hs : x ∈ d.toFlat.source) : planeIncl (planeProj (d.toFlat x)) = d.toFlat x :=
  planeIncl_planeProj (d.apply_mem hx hs).1

open Classical in
/-- The inverse of the chart of `F` given by a flattening chart: `y ↦ Φ⁻¹ (0, y₀, y₁)` where
this is defined, and the point `p` elsewhere. -/
def chartInv (d : HalfPlaneChart F p) (y : EuclideanHalfSpace 2) : F :=
  if hy : planeIncl y.1 ∈ d.toFlat.target then
    ⟨d.toFlat.symm (planeIncl y.1), d.symm_mem hy (planeIncl_apply_zero _)
      (le_of_le_of_eq y.2 (planeIncl_apply_one _).symm)⟩ else p

/-- The inverse of the chart is `y ↦ Φ⁻¹ (0, y₀, y₁)`. -/
theorem chartInv_val (d : HalfPlaneChart F p) {y : EuclideanHalfSpace 2}
    (hy : planeIncl y.1 ∈ d.toFlat.target) :
    (d.chartInv y : EuclideanSpace ℝ (Fin 3)) = d.toFlat.symm (planeIncl y.1) := by
  rw [chartInv, dif_pos hy]

/-- The map of `F` to the half-plane given by a flattening chart: `x ↦ (Φ x 1, Φ x 2)`, the
first coordinate being cut off at `0` outside the domain of the chart. -/
def toHalf (d : HalfPlaneChart F p) (x : F) : EuclideanHalfSpace 2 :=
  ⟨!₂[max (d.toFlat x 1) 0, d.toFlat x 2], le_max_right _ _⟩

/-- On the domain of the flattening chart, the map to the half-plane consists of the last two
coordinates of the chart. -/
theorem toHalf_val (d : HalfPlaneChart F p) {x : F}
    (hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ d.toFlat.source) :
    (d.toHalf x).1 = planeProj (d.toFlat x) := by
  ext i
  fin_cases i
  · exact (max_eq_left (d.apply_mem x.2 hx).2).trans (planeProj_apply_zero _).symm
  · exact (planeProj_apply_one _).symm

/-- The chart of `F` given by a flattening chart `Φ` of space: `x ↦ (Φ x 1, Φ x 2)`, with values
in the half-plane and inverse `y ↦ Φ⁻¹ (0, y₀, y₁)`. -/
def chart (d : HalfPlaneChart F p) : OpenPartialHomeomorph F (EuclideanHalfSpace 2) where
  toFun := d.toHalf
  invFun := d.chartInv
  source := {x | (x : EuclideanSpace ℝ (Fin 3)) ∈ d.toFlat.source}
  target := {y | planeIncl y.1 ∈ d.toFlat.target}
  map_source' x hx := by
    show planeIncl (d.toHalf x).1 ∈ d.toFlat.target
    rw [d.toHalf_val hx, d.planeIncl_planeProj_apply x.2 hx]
    exact d.toFlat.map_source hx
  map_target' y hy := by
    show (d.chartInv y : EuclideanSpace ℝ (Fin 3)) ∈ d.toFlat.source
    rw [d.chartInv_val hy]
    exact d.toFlat.map_target hy
  left_inv' x hx := by
    have h1 : planeIncl (d.toHalf x).1 = d.toFlat x := by
      rw [d.toHalf_val hx, d.planeIncl_planeProj_apply x.2 hx]
    have h2 : planeIncl (d.toHalf x).1 ∈ d.toFlat.target := by
      rw [h1]
      exact d.toFlat.map_source hx
    apply Subtype.ext
    rw [d.chartInv_val h2, h1]
    exact d.toFlat.left_inv hx
  right_inv' y hy := by
    have h1 : (d.chartInv y : EuclideanSpace ℝ (Fin 3)) ∈ d.toFlat.source := by
      rw [d.chartInv_val hy]
      exact d.toFlat.map_target hy
    apply Subtype.ext
    rw [d.toHalf_val h1, d.chartInv_val hy, d.toFlat.right_inv hy, planeProj_planeIncl]
  open_source := d.toFlat.open_source.preimage continuous_subtype_val
  open_target := d.toFlat.open_target.preimage
    (planeIncl.continuous.comp continuous_subtype_val)
  continuousOn_toFun := by
    rw [isInducing_halfPlane_val.continuousOn_iff]
    have h1 : ContinuousOn (fun x : F => planeProj (d.toFlat x))
        {x | (x : EuclideanSpace ℝ (Fin 3)) ∈ d.toFlat.source} :=
      planeProj.continuous.comp_continuousOn
        (d.toFlat.continuousOn.comp continuous_subtype_val.continuousOn fun x hx => hx)
    exact h1.congr fun x hx => d.toHalf_val hx
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have h1 : ContinuousOn (fun y : EuclideanHalfSpace 2 => d.toFlat.symm (planeIncl y.1))
        {y | planeIncl y.1 ∈ d.toFlat.target} :=
      d.toFlat.continuousOn_symm.comp
        (planeIncl.continuous.comp continuous_subtype_val).continuousOn fun y hy => hy
    exact h1.congr fun y hy => d.chartInv_val hy

/-- The point `p` lies in the domain of the chart at `p`. -/
theorem mem_chart_source (d : HalfPlaneChart F p) : p ∈ d.chart.source := d.mem_source

/-- On its domain, the chart consists of the last two coordinates of the flattening chart. -/
theorem chart_apply_val (d : HalfPlaneChart F p) {x : F} (hx : x ∈ d.chart.source) :
    (d.chart x).1 = planeProj (d.toFlat x) :=
  d.toHalf_val hx

/-- The inverse of the chart is `y ↦ Φ⁻¹ (0, y₀, y₁)`. -/
theorem chart_symm_val (d : HalfPlaneChart F p) {y : EuclideanHalfSpace 2}
    (hy : y ∈ d.chart.target) :
    ((d.chart.symm y : F) : EuclideanSpace ℝ (Fin 3)) = d.toFlat.symm (planeIncl y.1) :=
  d.chartInv_val hy

end HalfPlaneChart

/-! ### Flattening charts at the points of a surface with edge -/

/-- The diffeomorphism `(y₀, y₁, y₂) ↦ (y₀, exp y₁, y₂)` of space onto the open half-space
`y₁ > 0`. -/
def expSecond :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  toFun y := !₂[y 0, Real.exp (y 1), y 2]
  invFun y := !₂[y 0, Real.log (y 1), y 2]
  source := univ
  target := {y | 0 < y 1}
  map_source' y _ := Real.exp_pos (y 1)
  map_target' _ _ := mem_univ _
  left_inv' y _ := by
    ext i
    fin_cases i
    · rfl
    · exact Real.log_exp (y 1)
    · rfl
  right_inv' y hy := by
    ext i
    fin_cases i
    · rfl
    · exact Real.exp_log hy
    · rfl
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := Continuous.continuousOn (by fun_prop)
  continuousOn_invFun := by
    have h : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 3) => Real.log (y 1)) {y | 0 < y 1} :=
      Real.continuousOn_log.comp (Continuous.continuousOn (by fun_prop)) fun y hy => ne_of_gt hy
    fun_prop

/-- The map `(y₀, y₁, y₂) ↦ (y₀, exp y₁, y₂)` is smooth. -/
theorem contDiff_expSecond : ContDiff ℝ ∞ expSecond := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_euclidean.1 contDiff_id 0
  · exact Real.contDiff_exp.comp (contDiff_euclidean.1 contDiff_id 1)
  · exact contDiff_euclidean.1 contDiff_id 2

/-- The map `(y₀, y₁, y₂) ↦ (y₀, log y₁, y₂)` is smooth on the open half-space `y₁ > 0`. -/
theorem contDiffOn_expSecond_symm :
    ContDiffOn ℝ ∞ expSecond.symm {y : EuclideanSpace ℝ (Fin 3) | 0 < y 1} := by
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_euclidean.1 contDiff_id 0).contDiffOn
  · exact Real.contDiffOn_log.comp (contDiff_euclidean.1 contDiff_id 1).contDiffOn
      fun y hy => ne_of_gt hy
  · exact (contDiff_euclidean.1 contDiff_id 2).contDiffOn

/-- Near a point of its edge `C`, a surface with edge has a flattening chart onto a half-plane
whose second coordinate vanishes at that point. -/
theorem exists_halfPlaneChart_of_isSurfaceWithEdgeAt {F C : Set (EuclideanSpace ℝ (Fin 3))}
    (x : F) (h : IsSurfaceWithEdgeAt F C x) (hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ C) :
    ∃ d : HalfPlaneChart F x, d.toFlat x 1 = 0 := by
  obtain ⟨φ, hφ, hxs, hF, hC⟩ := h
  have h1 := contMDiffOn_of_mem_maximalAtlas hφ
  have h2 := contMDiffOn_symm_of_mem_maximalAtlas hφ
  rw [contMDiffOn_iff_contDiffOn] at h1 h2
  refine ⟨⟨φ, hxs, h1, h2, hF⟩, ?_⟩
  have h3 : φ x ∈ φ '' (φ.source ∩ C) := ⟨x, ⟨hxs, hx⟩, rfl⟩
  rw [hC] at h3
  exact h3.2.2

/-- Near a point where it is flattened onto a plane, a surface has a flattening chart onto a
half-plane whose second coordinate does not vanish at that point: the flattening onto the plane
followed by the exponential in the second coordinate. -/
theorem exists_halfPlaneChart_of_isSurfaceAt {F : Set (EuclideanSpace ℝ (Fin 3))}
    (x : F) (h : IsSurfaceAt F x) : ∃ d : HalfPlaneChart F x, d.toFlat x 1 ≠ 0 := by
  obtain ⟨φ, hφ, hxs, hF⟩ := h
  have h1 := contMDiffOn_of_mem_maximalAtlas hφ
  have h2 := contMDiffOn_symm_of_mem_maximalAtlas hφ
  rw [contMDiffOn_iff_contDiffOn] at h1 h2
  have hsrc : (φ.trans expSecond).source = φ.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact inter_eq_left.2 fun y _ => mem_univ _
  have htgt : (φ.trans expSecond).target =
      {y : EuclideanSpace ℝ (Fin 3) | 0 < y 1 ∧ expSecond.symm y ∈ φ.target} := by
    rw [OpenPartialHomeomorph.trans_target]
    rfl
  refine ⟨⟨φ.trans expSecond, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hsrc]
    exact hxs
  · rw [hsrc]
    exact contDiff_expSecond.comp_contDiffOn h1
  · rw [htgt]
    exact h2.comp (contDiffOn_expSecond_symm.mono fun y hy => hy.1) fun y hy => hy.2
  · rw [hsrc, htgt]
    ext y
    constructor
    · rintro ⟨q, ⟨hq, hqF⟩, rfl⟩
      have h3 : φ q ∈ φ '' (φ.source ∩ F) := ⟨q, ⟨hq, hqF⟩, rfl⟩
      rw [hF] at h3
      have h4 : expSecond.symm (expSecond (φ q)) = φ q := expSecond.left_inv (mem_univ _)
      refine ⟨⟨Real.exp_pos _, ?_⟩, h3.2, (Real.exp_pos _).le⟩
      show expSecond.symm (expSecond (φ q)) ∈ φ.target
      rw [h4]
      exact h3.1
    · rintro ⟨⟨hy1, hy2⟩, hy0, -⟩
      have h3 : expSecond.symm y ∈ φ '' (φ.source ∩ F) := by
        rw [hF]
        exact ⟨hy2, hy0⟩
      obtain ⟨q, hq, hqy⟩ := h3
      refine ⟨q, hq, ?_⟩
      show expSecond (φ q) = y
      rw [hqy]
      exact expSecond.right_inv hy1
  · show Real.exp (φ x 1) ≠ 0
    exact (Real.exp_pos _).ne'

/-- Every point of a surface with edge `C` has a flattening chart onto a half-plane whose second
coordinate vanishes at the point exactly when the point lies on `C`. -/
theorem exists_halfPlaneChart {F C : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : ∀ p ∈ F \ C, IsSurfaceAt F p) (hC : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) (x : F) :
    ∃ d : HalfPlaneChart F x, (d.toFlat x 1 = 0 ↔ (x : EuclideanSpace ℝ (Fin 3)) ∈ C) := by
  by_cases hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ C
  · obtain ⟨d, hd⟩ := exists_halfPlaneChart_of_isSurfaceWithEdgeAt x (hC x hx) hx
    exact ⟨d, iff_of_true hd hx⟩
  · obtain ⟨d, hd⟩ := exists_halfPlaneChart_of_isSurfaceAt x (hF x ⟨x.2, hx⟩)
    exact ⟨d, iff_of_false hd hx⟩

/-! ### The atlas -/

section Atlas

variable {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- A point of the plane with nonnegative first coordinate is the value of the model of the
half-plane at the corresponding point of the half-plane. -/
theorem halfPlane_symm_val {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ range (𝓡∂ 2)) :
    ((𝓡∂ 2).symm z).1 = z :=
  (𝓡∂ 2).right_inv hz

/-- The inverse of the chart given by a flattening chart, read in the plane, is
`z ↦ Φ⁻¹ (0, z₀, z₁)`. -/
theorem HalfPlaneChart.chart_symm_model {p : F} (d : HalfPlaneChart F p)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ range (𝓡∂ 2))
    (hz' : planeIncl z ∈ d.toFlat.target) :
    ((d.chart.symm ((𝓡∂ 2).symm z) : F) : EuclideanSpace ℝ (Fin 3)) =
      d.toFlat.symm (planeIncl z) := by
  have h : (𝓡∂ 2).symm z ∈ d.chart.target := by
    show planeIncl ((𝓡∂ 2).symm z).1 ∈ d.toFlat.target
    rwa [halfPlane_symm_val hz]
  rw [d.chart_symm_val h, halfPlane_symm_val hz]

/-- The map `z ↦ Φ⁻¹ (0, z₀, z₁)` is smooth on an open subset of the plane. -/
theorem HalfPlaneChart.contDiffOn_symm_planeIncl {p : F} (d : HalfPlaneChart F p) :
    ContDiffOn ℝ ∞ (fun z => d.toFlat.symm (planeIncl z))
      {z : EuclideanSpace ℝ (Fin 2) | planeIncl z ∈ d.toFlat.target} :=
  d.contDiffOn_symm.comp planeIncl.contDiff.contDiffOn fun _ hz => hz

/-- The map `q ↦ (Φ q 1, Φ q 2)` is smooth on the domain of the flattening chart `Φ`. -/
theorem HalfPlaneChart.contDiffOn_planeProj {p : F} (d : HalfPlaneChart F p) :
    ContDiffOn ℝ ∞ (fun q => planeProj (d.toFlat q)) d.toFlat.source :=
  planeProj.contDiff.comp_contDiffOn d.contDiffOn

/-- The transition between the charts given by two flattening charts, read in the plane, is
smooth on an open subset of the plane. -/
theorem HalfPlaneChart.contDiffOn_transition {p p' : F} (d : HalfPlaneChart F p)
    (d' : HalfPlaneChart F p') :
    ContDiffOn ℝ ∞ (fun z => planeProj (d'.toFlat (d.toFlat.symm (planeIncl z))))
      {z : EuclideanSpace ℝ (Fin 2) | planeIncl z ∈ d.toFlat.target ∧
        d.toFlat.symm (planeIncl z) ∈ d'.toFlat.source} :=
  d'.contDiffOn_planeProj.comp (d.contDiffOn_symm_planeIncl.mono fun _ hz => hz.1)
    fun _ hz => hz.2

/-- The atlas on `F` of the charts given by all flattening charts onto a half-plane, the chart
at each point being the one given by a chosen flattening chart there. -/
@[reducible]
def halfPlaneChartedSpace (D : ∀ x : F, HalfPlaneChart F x) :
    ChartedSpace (EuclideanHalfSpace 2) F where
  atlas := {c | ∃ (p : F) (d : HalfPlaneChart F p), c = d.chart}
  chartAt p := (D p).chart
  mem_chart_source p := (D p).mem_chart_source
  chart_mem_atlas p := ⟨p, D p, rfl⟩

/-- The atlas of the charts given by flattening charts onto a half-plane is smooth. -/
theorem isManifold_halfPlaneChartedSpace (D : ∀ x : F, HalfPlaneChart F x) :
    letI := halfPlaneChartedSpace D
    IsManifold (𝓡∂ 2) ∞ F := by
  let _ := halfPlaneChartedSpace D
  refine isManifold_of_contDiffOn (𝓡∂ 2) ∞ F ?_
  rintro e e' ⟨p, d, rfl⟩ ⟨p', d', rfl⟩
  have key : ∀ z ∈ (𝓡∂ 2).symm ⁻¹' (d.chart.symm.trans d'.chart).source ∩ range (𝓡∂ 2),
      planeIncl z ∈ d.toFlat.target ∧ d.toFlat.symm (planeIncl z) ∈ d'.toFlat.source := by
    rintro z ⟨⟨hz1, hz2⟩, hzr⟩
    have h1 : planeIncl z ∈ d.toFlat.target := by
      have h : planeIncl ((𝓡∂ 2).symm z).1 ∈ d.toFlat.target := hz1
      rwa [halfPlane_symm_val hzr] at h
    refine ⟨h1, ?_⟩
    have h : ((d.chart.symm ((𝓡∂ 2).symm z) : F) : EuclideanSpace ℝ (Fin 3)) ∈
        d'.toFlat.source := hz2
    rwa [d.chart_symm_model hzr h1] at h
  refine ((d.contDiffOn_transition d').mono key).congr fun z hz => ?_
  obtain ⟨h1, h2⟩ := key z hz
  have h3 : d.chart.symm ((𝓡∂ 2).symm z) ∈ d'.chart.source := by
    show ((d.chart.symm ((𝓡∂ 2).symm z) : F) : EuclideanSpace ℝ (Fin 3)) ∈ d'.toFlat.source
    rwa [d.chart_symm_model hz.2 h1]
  show (d'.chart (d.chart.symm ((𝓡∂ 2).symm z))).1 = _
  rw [d'.chart_apply_val h3, d.chart_symm_model hz.2 h1]

/-- The inclusion of `F` into space is smooth for the atlas of the charts given by flattening
charts. -/
theorem contMDiff_val_halfPlaneChartedSpace (D : ∀ x : F, HalfPlaneChart F x) :
    letI := halfPlaneChartedSpace D
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) := by
  let _ := halfPlaneChartedSpace D
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hx : planeIncl ((D x).chart x).1 ∈ (D x).toFlat.target :=
    (D x).chart.map_source (D x).mem_chart_source
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | planeIncl z ∈ (D x).toFlat.target} :=
    (D x).toFlat.open_target.preimage planeIncl.continuous
  have h1 : ContDiffWithinAt ℝ ∞ (fun z => (D x).toFlat.symm (planeIncl z))
      (range (𝓡∂ 2)) ((D x).chart x).1 :=
    ((D x).contDiffOn_symm_planeIncl.contDiffAt (hopen.mem_nhds hx)).contDiffWithinAt
  refine h1.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hx), self_mem_nhdsWithin]
      with z hz hzr
    exact (D x).chart_symm_model hzr hz
  · exact (D x).chart_symm_model ⟨(D x).chart x, rfl⟩ hx

/-- A map into `F` is smooth at a point, for the atlas of the charts given by flattening charts,
as soon as it is smooth there as a map into space. -/
theorem contMDiffAt_of_comp_val_halfPlaneChartedSpace (D : ∀ x : F, HalfPlaneChart F x)
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
    (J : ModelWithCorners ℝ E' H') {X : Type} [TopologicalSpace X] [ChartedSpace H' X]
    (f : X → F) (x : X)
    (hf : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      ((Subtype.val : F → EuclideanSpace ℝ (Fin 3)) ∘ f) x) :
    letI := halfPlaneChartedSpace D
    ContMDiffAt J (𝓡∂ 2) ∞ f x := by
  let _ := halfPlaneChartedSpace D
  rw [contMDiffAt_iff_target]
  have hc : ContinuousAt f x := Topology.IsInducing.subtypeVal.continuousAt_iff.2 hf.continuousAt
  refine ⟨hc, ?_⟩
  have hs : ∀ᶠ y in 𝓝 x, f y ∈ (D (f x)).chart.source :=
    hc.eventually ((D (f x)).chart.open_source.mem_nhds (D (f x)).mem_chart_source)
  have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun q => planeProj ((D (f x)).toFlat q)) (f x : EuclideanSpace ℝ (Fin 3)) :=
    ((D (f x)).contDiffOn_planeProj.contDiffAt
      ((D (f x)).toFlat.open_source.mem_nhds (D (f x)).mem_source)).contMDiffAt
  have h1 : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      ((fun q => planeProj ((D (f x)).toFlat q)) ∘
        ((Subtype.val : F → EuclideanSpace ℝ (Fin 3)) ∘ f)) x :=
    ContMDiffAt.comp x h2 hf
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hs] with y hy
  exact (D (f x)).chart_apply_val hy

/-- The differential of the inclusion of `F` into space is injective at every point. -/
theorem injective_mfderiv_val_halfPlaneChartedSpace (D : ∀ x : F, HalfPlaneChart F x) (x : F) :
    letI := halfPlaneChartedSpace D
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) x) := by
  let _ := halfPlaneChartedSpace D
  have hm : IsManifold (𝓡∂ 2) ∞ F := isManifold_halfPlaneChartedSpace D
  have hm1 : IsManifold (𝓡∂ 2) 1 F := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have hval : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) x :=
    ((contMDiff_val_halfPlaneChartedSpace D) x).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun q => planeProj ((D x).toFlat q)) (x : EuclideanSpace ℝ (Fin 3)) :=
    ((((D x).contDiffOn_planeProj.contDiffAt
      ((D x).toFlat.open_source.mem_nhds (D x).mem_source)).differentiableAt
        (by simp)).mdifferentiableAt)
  have heq : (extChartAt (𝓡∂ 2) x : F → EuclideanSpace ℝ (Fin 2)) =ᶠ[𝓝 x]
      (fun q => planeProj ((D x).toFlat q)) ∘ (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) := by
    filter_upwards [(D x).chart.open_source.mem_nhds (D x).mem_chart_source] with y hy
    exact (D x).chart_apply_val hy
  have hcomp : mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) x =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun q => planeProj ((D x).toFlat q)) (x : EuclideanSpace ℝ (Fin 3))).comp
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) x) := by
    rw [heq.mfderiv_eq, mfderiv_comp x hG hval]
  obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡∂ 2) (mem_extChartAt_source x)
  intro v w hvw
  apply A.injective
  have h3 : ∀ u, A u = mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) x u :=
    fun u => by rw [← hA]; rfl
  rw [h3, h3, hcomp]
  show mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun q => planeProj ((D x).toFlat q)) (x : EuclideanSpace ℝ (Fin 3))
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) x v) = _
  rw [hvw]
  rfl

/-- The boundary of `F`, for the atlas of the charts given by flattening charts, consists of the
points whose chosen flattening chart vanishes in the second coordinate. -/
theorem boundary_halfPlaneChartedSpace (D : ∀ x : F, HalfPlaneChart F x)
    {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : ∀ x : F, (D x).toFlat x 1 = 0 ↔ (x : EuclideanSpace ℝ (Fin 3)) ∈ C) :
    letI := halfPlaneChartedSpace D
    (𝓡∂ 2).boundary F = Subtype.val ⁻¹' C := by
  let _ := halfPlaneChartedSpace D
  ext x
  show (𝓡∂ 2).IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace,
    mem_preimage, ← hD x]
  show 0 = ((D x).chart x).1 0 ↔ _
  rw [(D x).chart_apply_val (D x).mem_chart_source, planeProj_apply_zero]
  exact eq_comm

end Atlas

/-- A subset `F` of `ℝ³` that is a smooth surface near its points off `C` and a smooth surface
with boundary curve `C` near the points of `C` carries an atlas modelled on the half-plane for
which it is a smooth surface with boundary, the inclusion into `ℝ³` realises it as a smooth
domain and has injective differential at every point, and the boundary is `C`. -/
theorem exists_chartedSpace_of_isSurfaceAt {F C : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : ∀ p ∈ F \ C, IsSurfaceAt F p) (hC : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 2) F,
      letI := cs
      IsManifold (𝓡∂ 2) ∞ F ∧
      Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) ∧
      (∀ x : F, Function.Injective
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) x)) ∧
      (𝓡∂ 2).boundary F = Subtype.val ⁻¹' C := by
  choose D hD using exists_halfPlaneChart hF hC
  let _ := halfPlaneChartedSpace D
  exact ⟨halfPlaneChartedSpace D, isManifold_halfPlaneChartedSpace D,
    ⟨Subtype.val_injective, contMDiff_val_halfPlaneChartedSpace D,
      fun J => contMDiffAt_of_comp_val_halfPlaneChartedSpace D J⟩,
    injective_mfderiv_val_halfPlaneChartedSpace D, boundary_halfPlaneChartedSpace D hD⟩

end Knot
