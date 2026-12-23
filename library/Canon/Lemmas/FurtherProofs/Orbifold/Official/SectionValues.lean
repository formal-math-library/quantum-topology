/-
Sections of the bundle of quaternion algebras of a bifold bundle in the frames of the charts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsoMaps

/-!
# Sections in the frames of the charts

A section of the bundle of quaternion algebras over the orbifold has a value in the frame of each
chart at each regular point.  It is smooth at a point if these values are smooth near it, up to the
singular points.

## Main definition

* `FurtherProofs.Orbifold.Official.sectionValue`: the values.

## Main results

* `FurtherProofs.Orbifold.Official.turn_sectionValue`: changes of frames.
* `FurtherProofs.Orbifold.Official.exists_contDiffAt_sectionValue`: smooth sections have smooth
  values.
* `FurtherProofs.Orbifold.Official.exists_isSmoothAt_of_sectionValue`: sections which are given on
  a dense set and have smooth values there extend.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis
open GaugeAnalysis.BifoldConnection (contDiff_star)
open FarTopology.Excision.FrameHolonomy (isRotation_star)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot.Official (exists_contDiff_quaternionTurn quaternionTurn
  quaternionTurn_mul_apply quaternionTurn_one)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [LindelofSpace M] [T2Space M] {S : Set M} {A : BifoldAtlas n I M S}
  {P : BifoldBundle A} {f : Bifold A → ℍ[ℝ]} {i j : A.Index} {x y : Coord n}

/-- The value of a section in the frame of a chart, at a regular point. -/
def sectionValue (P : BifoldBundle A) (f : Bifold A → ℍ[ℝ]) (i : A.Index) (x : Coord n) : ℍ[ℝ] :=
  quaternionTurn (P.transition (chosen i x).index i (chosen i x).coord x) (f (A.chart i x))

/-- **Changes of frames** carry the values of a section to each other. -/
theorem turn_sectionValue (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y)
    (e : A.chart i x = A.chart j y) :
    quaternionTurn (P.transition i j x y) (sectionValue P f i x) = sectionValue P f j y := by
  have h1 := isRegularPoint_chosen hx
  have h2 : chosen j y = chosen i x := congrArg lift e.symm
  rw [sectionValue, sectionValue, h2, ← e, ← quaternionTurn_mul_apply (P.isRotation _ _ _ _ hx hy e)
    (P.isRotation _ _ _ _ h1 hx (chart_chosen i x)),
    P.transition_comp _ _ _ _ _ _ h1 hx hy (chart_chosen i x) e]

/-- The values of a section at the points of the manifold over the bifold. -/
theorem sectionValue_eq_pullSection {z : Over A} (hz : z ∈ (regular : Set (Over A))) :
    sectionValue P f z.index z.coord =
      pullSection (fun m y => quaternionTurn (rotation P m y)) f z := by
  have h1 : chosen z.index.1 z.coord = lift (proj z : Bifold A) := congrArg lift (chart_coord z)
  rw [pullSection, rotation_base P hz, sectionValue, h1, chart_coord]

section Smooth

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {B : FrameOneForm A} (hB : P.IsConnection B)

/-- The smooth sections on the manifold over the bifold are the smooth functions. -/
private theorem isSmoothAt_over_iff {φ : Over A → ℍ[ℝ]} {z : Over A} :
    (overQuaternions g hA hB).IsSmoothAt φ z ↔ ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, ℍ[ℝ]) ∞ φ z := by
  rw [InstantonKnot.MetricBundle.isSmoothAt_iff ((overFrame g hA).mem_source_index z)]
  exact iff_of_eq (congrArg (ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, ℍ[ℝ]) ∞ · z) (funext fun y =>
    congrArg (fun e : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => e (φ y)) (turn_overQuaternions g hA hB _ y)))

/-- Smooth sections are smooth functions on the manifold over the bifold. -/
private theorem isSmoothAt_iff {z : Over A} : (quaternionBundle g ho hA hB).IsSmoothAt f (proj z) ↔
    ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, ℍ[ℝ]) ∞
      (pullSection (fun m y => quaternionTurn (rotation P m y)) f) z := by
  rw [← isSmoothAt_over_iff g hA hB, MetricBundle.isSmoothAt_proj,
    ← (isInvariant_overQuaternions g ho hA hB).isSmoothAt_cover]
  exact iff_of_eq (congrArg ((quaternionBundle g ho hA hB).cover.IsSmoothAt · z)
    (funext fun y => (LinearIsometryEquiv.symm_apply_apply _ _).symm))

include g ho hA hB

/-- **Smooth sections have smooth values** in the charts, up to the singular points. -/
theorem exists_contDiffAt_sectionValue (hx : x ∈ A.domain i)
    (hf : (quaternionBundle g ho hA hB).IsSmoothAt f (A.chart i x)) :
    ∃ G, ContDiffAt ℝ ∞ G x ∧ ∀ᶠ r in 𝓝 x, IsFree (A.axes i) r → sectionValue P f i r = G r := by
  obtain ⟨U, h, H, hxU, hx', -⟩ := exists_isFrameChange_toChosen P hx
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
  let a (r : Coord n) : Over A := Over.mk (chosen i x).index (toChosen i x r)
  have ha : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ a x :=
    ((Over.contMDiffOn_mk _).comp H.isLift.2.2.2.1.contMDiffOn H.isLift.2.2.1).contMDiffAt
      (H.isLift.1.mem_nhds hxU)
  have hp (r) (hr : r ∈ U) : (proj (a r) : Bifold A) = A.chart i r := proj_mk_of_isLift H.isLift hr
  rw [← hp x hxU, isSmoothAt_iff g ho hA hB] at hf
  refine ⟨fun r => Λ (star (h r)) (pullSection (fun m y => quaternionTurn (rotation P m y)) f
    (a r)), (hΛ.contDiffAt.comp x (contDiff_star.contDiffAt.comp x (H.contDiffOn.contDiffAt
      (H.isLift.1.mem_nhds hxU)))).clm_apply (hf.comp x ha).contDiffAt, ?_⟩
  filter_upwards [H.isLift.1.mem_nhds hxU] with r hr hfree
  have h1 : A.IsRegularPoint i r := ⟨H.isLift.2.1 hr, hfree⟩
  have h2 : A.IsRegularPoint (chosen i x).index (toChosen i x r) :=
    ⟨H.isLift.2.2.1 hr, (isFree_iff_of_isLift H.isLift hr).2 hfree⟩
  have h3 : a r ∈ (regular : Set (Over A)) := mem_regular_iff.2 (by
    rw [Over.index_mk, Over.coord_mk h2.1]
    exact h2.2)
  have h4 := H.isRotation hr
  rw [hΛ' _ (isRotation_star h4), ← sectionValue_eq_pullSection h3, Over.index_mk,
    Over.coord_mk h2.1, ← turn_sectionValue h1 h2 (H.isLift.2.2.2.2 r hr).symm,
    ← H.apply_eq hr hfree, ← quaternionTurn_mul_apply (isRotation_star h4) h4, h4.1,
    quaternionTurn_one]

/-- **Sections which are given on a dense set** extend over an open set if their values extend to
smooth functions on the manifold over the bifold near each point. -/
theorem exists_isSmoothAt_of_sectionValue {D V : Set (Bifold A)}
    (hD : Dense (proj ⁻¹' D : Set (Over A))) (hr : proj ⁻¹' D ⊆ (regular : Set (Over A)))
    (hV : IsOpen V) (h : ∀ p ∈ V, ∃ φ : Over A → ℍ[ℝ],
      ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, ℍ[ℝ]) ∞ φ (lift p) ∧
        ∀ᶠ z : Over A in 𝓝 (lift p), proj z ∈ D → φ z = sectionValue P f z.index z.coord) :
    ∃ F : Bifold A → ℍ[ℝ], ∀ p ∈ V, (quaternionBundle g ho hA hB).IsSmoothAt F p ∧
      (p ∈ D → F p = f p) := by
  refine MetricBundle.exists_isSmoothAt_of_dense
    (F := (quaternionBundle g ho hA hB).toMetricBundle) hD hV fun p hp => ?_
  obtain ⟨φ, hφ, hφf⟩ := h p hp
  refine ⟨_, (isInvariant_overQuaternions g ho hA hB).isSmoothAt_cover.2
    ((isSmoothAt_over_iff g hA hB).2 hφ), hφf.mono fun z hz hzD => ?_⟩
  beta_reduce
  rw [hz hzD, sectionValue_eq_pullSection (hr hzD), LinearIsometryEquiv.symm_apply_eq]
  rfl

end Smooth

end FurtherProofs.Orbifold.Official
