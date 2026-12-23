/-
Cubes in the regular part of a bifold, axial gauges of connections on them and their changes.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.AxialGauge
import Canon.Lemmas.GaugeAnalysis.CritFinite.RotationRetraction
import Canon.Lemmas.GaugeAnalysis.WebRotationFrames
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Patches

A patch of a bifold atlas is a cube in three-space mapped by a diffeomorphism onto a set of regular
points of one chart, on which the chart is injective.  A connection has on each patch an axial
gauge, a field of rotations that is one at the centre.  Where two patches meet, the axial gauges
differ by a rotation `g` with `dg = g a - (χ* a') g`, `a` and `a'` the two axial forms and `χ` the
change of coordinates; this is what the bootstrap for critical connections runs on.

## Main definitions

* `GaugeAnalysis.Patch`, `GaugeAnalysis.Patch.pullForm`, `GaugeAnalysis.Patch.gaugedForm`,
  `GaugeAnalysis.Patch.IsGauge`.
* `GaugeAnalysis.PatchLink`, `GaugeAnalysis.PatchLink.change`.

## Main results

* `GaugeAnalysis.Patch.exists_isGauge`: the axial gauge.
* `GaugeAnalysis.PatchLink.fderiv_change`: the law of the change of gauge.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb Gauge.RadialGauge

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S} {P : BifoldBundle A} {B : FrameOneForm A}

/-- A cube mapped diffeomorphically to regular points of a chart, on which the chart is
injective. -/
structure Patch (A : BifoldAtlas 3 I M S) where
  /-- The chart. -/
  index : A.Index
  /-- The map. -/
  toFun : Coord 3 → Coord 3
  /-- A neighbourhood of the closed cube on which the map is given. -/
  source : Set (Coord 3)
  /-- The neighbourhood is open. -/
  isOpen_source : IsOpen source
  /-- It contains the closed cube of half-width one. -/
  closure_subset : closure (cube 3 1) ⊆ source
  /-- The map is smooth. -/
  contDiffOn_toFun : ContDiffOn ℝ ∞ toFun source
  /-- The values are regular points. -/
  mapsTo : MapsTo toFun source {x | A.IsRegularPoint index x}
  /-- The map is a local diffeomorphism. -/
  bijective_fderiv : ∀ x ∈ source, Function.Bijective (fderiv ℝ toFun x)
  /-- It is injective to the manifold. -/
  injOn_chart : InjOn (fun x => A.chart index (toFun x)) source

namespace Patch

variable (a : Patch A)

/-- The cube lies in the source. -/
theorem cube_subset {r : ℝ} (hr : r ≤ 1) : cube 3 r ⊆ a.source := fun _ hx =>
  a.closure_subset (subset_closure fun μ => (hx μ).trans_le hr)

/-- The point of the manifold under a point of the cube. -/
def point (x : Coord 3) : M :=
  A.chart a.index (a.toFun x)

/-- The components of a one-form pulled back to the cube. -/
def pullForm (B : FrameOneForm A) (μ : Fin 3) (x : Coord 3) : End3 :=
  formPotential B a.index (a.toFun x) (fderiv ℝ a.toFun x (EuclideanSpace.single μ 1))

/-- The components of a connection form on the cube after the gauge `u`. -/
def gaugedForm (B : FrameOneForm A) (u : Coord 3 → End3) (μ : Fin 3) (x : Coord 3) : End3 :=
  transformed u (a.pullForm B μ) (EuclideanSpace.single μ 1) x

/-- An axial gauge of the connection on the patch: rotations, one at the centre, after which the
form is axial. -/
def IsGauge (B : FrameOneForm A) (u : Coord 3 → End3) : Prop :=
  ContDiffOn ℝ ∞ u (cube 3 1) ∧ (∀ x ∈ cube 3 1, IsRotation (u x)) ∧ u 0 = 1 ∧
    IsAxial (a.gaugedForm B u) (cube 3 1)

/-- The pulled back components are smooth. -/
theorem contDiffOn_pullForm (hB : P.IsConnection B) (μ : Fin 3) :
    ContDiffOn ℝ ∞ (a.pullForm B μ) a.source := by
  refine (contDiffOn_formPotential (B := fun _ => B) (f := a.toFun) fun ν =>
    (hB.1 a.index ν).comp a.contDiffOn_toFun fun x hx => (a.mapsTo hx).1).clm_apply
      ((a.contDiffOn_toFun.fderiv_of_isOpen a.isOpen_source le_rfl).clm_apply contDiffOn_const)

/-- The pulled back components are skew. -/
theorem star_pullForm (hB : P.IsConnection B) (μ : Fin 3) (x : Coord 3) :
    star (a.pullForm B μ x) = -a.pullForm B μ x := by
  rw [pullForm, formPotential_apply]
  refine (map_sum (starL' ℝ : End3 ≃L[ℝ] End3) _ Finset.univ).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul]
  change _ • star (B a.index (a.toFun x) ν) = _
  rw [hB.2.2.1]
  exact smul_neg _ _

/-- **Every connection has an axial gauge on every patch.** -/
theorem exists_isGauge (hB : P.IsConnection B) : ∃ u, a.IsGauge B u := by
  obtain ⟨u, hu, huU, hu0, hax⟩ := exists_axialGauge zero_lt_one
    (fun μ => (a.contDiffOn_pullForm hB μ).mono (a.cube_subset le_rfl))
    fun μ x _ => a.star_pullForm hB μ x
  refine ⟨u, hu, fun x hx => ⟨(Unitary.mem_iff.1 (huU x hx)).1, ?_⟩, hu0, hax⟩
  have hd : ∀ y ∈ cube 3 1, (u y).det = 1 ∨ (u y).det = -1 := fun y hy => by
    have h := congrArg ContinuousLinearMap.det (Unitary.mem_iff.1 (huU y hy)).1
    rw [det_mul_end, det_star_end, det_one_end] at h
    exact mul_self_eq_one_iff.1 h
  have hc : ContinuousOn (fun y => (u y).det) (cube 3 1) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hu.continuousOn
  refine (hd x hx).resolve_right fun hneg => ?_
  obtain ⟨y, hy, hy0⟩ := (convex_cube (n := 3) 1).isPreconnected.intermediate_value₂ hx
    (zero_mem_cube zero_lt_one) hc continuousOn_const
    (show (u x).det ≤ 0 by rw [hneg]; norm_num)
    (show (0 : ℝ) ≤ (u 0).det by rw [hu0, det_one_end]; norm_num)
  rcases hd y hy with h | h <;> rw [hy0] at h <;> norm_num at h

/-- The components in a gauge are smooth. -/
theorem contDiffOn_gaugedForm (hB : P.IsConnection B) {u : Coord 3 → End3}
    (hu : a.IsGauge B u) (μ : Fin 3) : ContDiffOn ℝ ∞ (a.gaugedForm B u μ) (cube 3 1) := by
  have hus : ContDiffOn ℝ ∞ (fun y => star (u y)) (cube 3 1) :=
    (starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn hu.1
  exact ((hus.mul ((a.contDiffOn_pullForm hB μ).mono (a.cube_subset le_rfl))).mul hu.1).add
    (hus.mul ((hu.1.fderiv_of_isOpen (isOpen_cube 1) le_rfl).clm_apply contDiffOn_const))

end Patch

/-- A change of coordinates from one patch to another over a set of the first cube. -/
structure PatchLink (a b : Patch A) where
  /-- The set. -/
  set : Set (Coord 3)
  /-- The change of coordinates. -/
  map : Coord 3 → Coord 3
  /-- The set is open. -/
  isOpen_set : IsOpen set
  /-- It lies in the first cube. -/
  subset_cube : set ⊆ cube 3 1
  /-- The values lie in the second cube. -/
  mapsTo : MapsTo map set (cube 3 1)
  /-- The change is smooth. -/
  contDiffOn_map : ContDiffOn ℝ ∞ map set
  /-- It lies over the identity. -/
  point_eq : ∀ x ∈ set, b.point (map x) = a.point x

namespace PatchLink

variable {a b : Patch A} (l : PatchLink a b)

/-- The change between the gauges `u` and `v` of the two patches. -/
def change (P : BifoldBundle A) (u v : Coord 3 → End3) (x : Coord 3) : End3 :=
  star (v (l.map x)) * P.transition a.index b.index (a.toFun x) (b.toFun (l.map x)) * u x

/-- The change of gauge has rotations for values. -/
theorem isRotation_change {u v : Coord 3 → End3} (hu : ∀ x ∈ cube 3 1, IsRotation (u x))
    (hv : ∀ x ∈ cube 3 1, IsRotation (v x)) {x : Coord 3} (hx : x ∈ l.set) :
    IsRotation (l.change P u v x) := by
  refine isRotation_mul (isRotation_mul ?_ ?_) (hu x (l.subset_cube hx))
  · have h := hv _ (l.mapsTo hx)
    exact ⟨by rw [star_star]; exact (Unitary.mem_iff.1 (mem_unitary_of_isRotation h)).2,
      by rw [det_star_end, h.2]⟩
  · exact P.isRotation _ _ _ _ (a.mapsTo (a.cube_subset le_rfl (l.subset_cube hx)))
      (b.mapsTo (b.cube_subset le_rfl (l.mapsTo hx))) (l.point_eq x hx).symm

variable [IsManifold I ∞ M]

/-- The change of gauge is smooth. -/
theorem contDiffOn_change {u v : Coord 3 → End3} (hu : ContDiffOn ℝ ∞ u (cube 3 1))
    (hv : ContDiffOn ℝ ∞ v (cube 3 1)) : ContDiffOn ℝ ∞ (l.change P u v) l.set := by
  have h1 : ContDiffOn ℝ ∞ (fun x => star (v (l.map x))) l.set :=
    (starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn (hv.comp l.contDiffOn_map l.mapsTo)
  have h2 : ContDiffOn ℝ ∞
      (fun x => P.transition a.index b.index (a.toFun x) (b.toFun (l.map x))) l.set := by
    intro x hx
    have hxa := a.cube_subset le_rfl (l.subset_cube hx)
    have hxb := b.cube_subset le_rfl (l.mapsTo hx)
    refine ((rotationFrames P).contDiffAt_trans
      (a.contDiffOn_toFun.contDiffAt (a.isOpen_source.mem_nhds hxa))
      ((b.contDiffOn_toFun.contDiffAt (b.isOpen_source.mem_nhds hxb)).comp x
        (l.contDiffOn_map.contDiffAt (l.isOpen_set.mem_nhds hx))) ?_).contDiffWithinAt
    filter_upwards [l.isOpen_set.mem_nhds hx] with r hr
    exact ⟨a.mapsTo (a.cube_subset le_rfl (l.subset_cube hr)),
      b.mapsTo (b.cube_subset le_rfl (l.mapsTo hr)), (l.point_eq r hr).symm⟩
  exact (h1.mul h2).mul (hu.mono l.subset_cube)

/-- The second form pulled back by the change of coordinates. -/
def pullBack (c : Fin 3 → Coord 3 → End3) (μ : Fin 3) (x : Coord 3) : End3 :=
  ∑ ν, fderiv ℝ l.map x (EuclideanSpace.single μ 1) ν • c ν (l.map x)

/-- The algebra of the law of the change of gauge. -/
theorem change_algebra {R : Type*} [Ring R] {sv v T u du sdv dT dv a' c Aa Ab : R}
    (hsdv : sdv = -(sv * dv * sv)) (hdT : dT = T * Aa - Ab * T) (hv : v * sv = 1)
    (hv' : sv * v = 1) (hdu : du = u * a' - Aa * u) (hdv : dv = v * c - Ab * v) :
    sv * T * du + (sv * dT + sdv * T) * u = sv * T * u * a' - c * (sv * T * u) := by
  subst hsdv hdT hdu
  have h1 : sv * dv * sv = sv * v * c * sv - sv * Ab := by
    rw [hdv]
    simp only [mul_sub, sub_mul, mul_assoc, hv, mul_one]
  rw [h1, hv', one_mul]
  noncomm_ring

omit [IsManifold I ∞ M] in
/-- The derivative of a gauge along a vector, through the gauged form. -/
theorem fderiv_gauge {c : Patch A} {B : FrameOneForm A} {u : Coord 3 → End3} {x : Coord 3}
    (hu : c.IsGauge B u) (hx : x ∈ cube 3 1) (w : Coord 3) :
    fderiv ℝ u x w = u x * (∑ ν, w ν • c.gaugedForm B u ν x) -
      formPotential B c.index (c.toFun x) (fderiv ℝ c.toFun x w) * u x := by
  have h1 := (Unitary.mem_iff.1 (mem_unitary_of_isRotation (hu.2.1 x hx))).2
  have e : ∀ ν, fderiv ℝ u x (EuclideanSpace.single ν 1) =
      u x * c.gaugedForm B u ν x - c.pullForm B ν x * u x := fun ν => by
    simp only [Patch.gaugedForm, transformed, mul_add, ← mul_assoc, h1, one_mul]
    abel
  have hw : w = ∑ ν, w ν • EuclideanSpace.single ν (1 : ℝ) := by ext i; simp [Pi.single_apply]
  conv_lhs => rw [hw, map_sum]
  have e' : ∀ (t : ℝ) ν, fderiv ℝ u x (t • EuclideanSpace.single ν 1) =
      u x * (t • c.gaugedForm B u ν x) - t • c.pullForm B ν x * u x := fun t ν => by
    rw [map_smul, e ν, smul_sub,
      show u x * (t • c.gaugedForm B u ν x) = t • (u x * c.gaugedForm B u ν x) from
        ContinuousLinearMap.comp_smul (u x) t _,
      show t • c.pullForm B ν x * u x = t • (c.pullForm B ν x * u x) from
        ContinuousLinearMap.smul_comp t _ (u x)]
  rw [Finset.sum_congr rfl fun ν _ => e' (w ν) ν, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  congr 2
  conv_rhs => rw [hw, map_sum, map_sum]
  simp [Patch.pullForm]

/-- **The law of the change of gauge.** -/
theorem fderiv_change (hB : P.IsConnection B) {u v : Coord 3 → End3} (hu : a.IsGauge B u)
    (hv : b.IsGauge B v) {x : Coord 3} (hx : x ∈ l.set) (μ : Fin 3) :
    fderiv ℝ (l.change P u v) x (EuclideanSpace.single μ 1) =
      l.change P u v x * a.gaugedForm B u μ x -
        l.pullBack (b.gaugedForm B v) μ x * l.change P u v x := by
  set e : Coord 3 := EuclideanSpace.single μ 1
  have hxa := l.subset_cube hx
  have hxb := l.mapsTo hx
  have hc := (isOpen_cube (n := 3) 1)
  have hdl : DifferentiableAt ℝ l.map x :=
    (l.contDiffOn_map.differentiableOn (by simp)).differentiableAt (l.isOpen_set.mem_nhds hx)
  have hda : DifferentiableAt ℝ a.toFun x := (a.contDiffOn_toFun.differentiableOn (by simp)
    ).differentiableAt (a.isOpen_source.mem_nhds (a.cube_subset le_rfl hxa))
  have hdb : DifferentiableAt ℝ b.toFun (l.map x) := (b.contDiffOn_toFun.differentiableOn
    (by simp)).differentiableAt (b.isOpen_source.mem_nhds (b.cube_subset le_rfl hxb))
  have hdu : DifferentiableAt ℝ u x :=
    (hu.1.differentiableOn (by simp)).differentiableAt (hc.mem_nhds hxa)
  have hdv : DifferentiableAt ℝ v (l.map x) :=
    (hv.1.differentiableOn (by simp)).differentiableAt (hc.mem_nhds hxb)
  set T : Coord 3 → End3 := fun y => P.transition a.index b.index (a.toFun y) (b.toFun (l.map y))
  have hev : ∀ᶠ y in 𝓝 x, a.toFun y ∈ (rotationFrames P).dom a.index ∧
      b.toFun (l.map y) ∈ (rotationFrames P).dom b.index ∧
      (rotationFrames P).chart a.index (a.toFun y) =
        (rotationFrames P).chart b.index (b.toFun (l.map y)) := by
    filter_upwards [l.isOpen_set.mem_nhds hx] with r hr
    exact ⟨a.mapsTo (a.cube_subset le_rfl (l.subset_cube hr)),
      b.mapsTo (b.cube_subset le_rfl (l.mapsTo hr)), (l.point_eq r hr).symm⟩
  have hdT : DifferentiableAt ℝ T x := ((rotationFrames P).contDiffAt_trans
    (a.contDiffOn_toFun.contDiffAt (a.isOpen_source.mem_nhds (a.cube_subset le_rfl hxa)))
    ((b.contDiffOn_toFun.contDiffAt (b.isOpen_source.mem_nhds (b.cube_subset le_rfl hxb))).comp x
      (l.contDiffOn_map.contDiffAt (l.isOpen_set.mem_nhds hx))) hev).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hx0 : x + (0 : ℝ) • e = x := by simp
  have hT : fderiv ℝ T x e = T x * formPotential B a.index (a.toFun x) (fderiv ℝ a.toFun x e) -
      formPotential B b.index (b.toFun (l.map x))
        (fderiv ℝ b.toFun (l.map x) (fderiv ℝ l.map x e)) * T x := by
    have hγ : HasDerivAt (fun t : ℝ => a.toFun (x + t • e)) (fderiv ℝ a.toFun x e) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [hx0]; exact hda.hasFDerivAt) hline
    have hbl : HasFDerivAt (fun y => b.toFun (l.map y))
        ((fderiv ℝ b.toFun (l.map x)).comp (fderiv ℝ l.map x)) (x + (0 : ℝ) • e) := by
      rw [hx0]; exact hdb.hasFDerivAt.comp x hdl.hasFDerivAt
    have hδ : HasDerivAt (fun t : ℝ => b.toFun (l.map (x + t • e)))
        (fderiv ℝ b.toFun (l.map x) (fderiv ℝ l.map x e)) 0 :=
      hbl.comp_hasDerivAt (f := fun t : ℝ => x + t • e) (0 : ℝ) hline
    have h := (rotationFrames P).hasDerivAt_trans (isPotential_formPotential hB)
      hγ.differentiableAt hδ.continuousAt
      ((show Tendsto (fun t : ℝ => x + t • e) (𝓝 0) (𝓝 x) by
        simpa using hline.continuousAt.tendsto).eventually hev)
    rw [hγ.deriv, hδ.deriv, hx0] at h
    have hT0 : HasFDerivAt T (fderiv ℝ T x) (x + (0 : ℝ) • e) := by
      rw [hx0]; exact hdT.hasFDerivAt
    exact (hT0.comp_hasDerivAt (f := fun t : ℝ => x + t • e) (0 : ℝ) hline).unique h
  have hvs : DifferentiableAt ℝ (fun y => star (v (l.map y))) x := (hdv.comp x hdl).star
  have hsv : fderiv ℝ (fun y => star (v (l.map y))) x e =
      -(star (v (l.map x)) * fderiv ℝ v (l.map x) (fderiv ℝ l.map x e) * star (v (l.map x))) := by
    rw [fderiv_star_apply_of_unitary (u := fun y => v (l.map y)) l.isOpen_set (hdv.comp x hdl)
      (fun y hy => mem_unitary_of_isRotation (hv.2.1 _ (l.mapsTo hy))) hx,
      show (fun y => v (l.map y)) = v ∘ l.map from rfl, fderiv_comp x hdv hdl]
    rfl
  show fderiv ℝ (fun y => star (v (l.map y)) * T y * u y) x e = _
  rw [fderiv_mul_apply (hvs.fun_mul hdT) hdu, fderiv_mul_apply hvs hdT]
  have hvv := mem_unitary_of_isRotation (hv.2.1 _ hxb)
  refine change_algebra hsv hT (Unitary.mem_iff.1 hvv).2 (Unitary.mem_iff.1 hvv).1 ?_
    (fderiv_gauge hv hxb (fderiv ℝ l.map x e))
  rw [fderiv_gauge hu hxa e]
  congr 2
  simp only [e, PiLp.single_apply]
  refine (Finset.sum_eq_single μ (fun ν _ hν => ?_) fun h => (h (Finset.mem_univ μ)).elim).trans ?_
  · rw [if_neg hν]
    exact zero_smul ℝ (a.gaugedForm B u ν x)
  · rw [if_pos rfl]
    exact one_smul ℝ (a.gaugedForm B u μ x)

end PatchLink

end GaugeAnalysis
