/-
The regular part of an orbifold, as a manifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Partition
import Canon.Lemmas.FurtherProofs.Orbifold.Uniformized
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The regular part of an orbifold

Near a regular point the projection of the manifold over an orbifold is injective.  So the regular
points of the orbifold form a manifold, with the sheets of the projection as local diffeomorphisms.

## Main definitions

* `FurtherProofs.Orbifold.RegularPart I X`: the regular part.
* `FurtherProofs.Orbifold.RegularPart.IsSheet`: local sections of the projection.

## Main results

* `FurtherProofs.Orbifold.RegularPart.exists_isSheet`: each regular point lies in a sheet.
* `FurtherProofs.Orbifold.RegularPart.IsSheet.contMDiffOn`: sheets are smooth.
-/

open scoped Manifold ContDiff
open Set Filter Topology

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- Near a regular point the projection is injective. -/
theorem OrbifoldSpace.exists_injOn_proj {u : Cover I X} (hu : u ∈ regular) :
    ∃ W, IsOpen W ∧ u ∈ W ∧ W ⊆ regular ∧ InjOn (proj : Cover I X → X) W := by
  classical
  obtain ⟨W, s, huW, hW⟩ := exists_isUniformized u
  obtain ⟨m, hm, hmu⟩ := hW.surjOn huW ⟨huW, rfl⟩
  have h1 : ∀ᶠ p : Cover I X × Cover I X in 𝓝 u ×ˢ 𝓝 u, ∀ l ∈ s.erase m, move l p.1 ≠ p.2 := by
    refine (eventually_all_finset _).2 fun l hl => ?_
    obtain ⟨hlm, hl⟩ := Finset.mem_erase.1 hl
    have h2 : move l u ≠ u := fun h => hlm (hW.injOn huW hu hl hm (h.trans hmu.symm))
    have h3 : Tendsto (fun p : Cover I X × Cover I X => (move l p.1, p.2)) (𝓝 u ×ˢ 𝓝 u)
        (𝓝 (move l u, u)) := by
      rw [nhds_prod_eq]
      exact (((move l).continuousAt (hW.subset_source hl huW)).tendsto.comp tendsto_fst).prodMk
        tendsto_snd
    exact h3.eventually (isClosed_diagonal.isOpen_compl.mem_nhds h2)
  obtain ⟨N, hN, h4⟩ := (eventually_prod_self_iff
    (r := fun w z : Cover I X => ∀ l ∈ s.erase m, move l w ≠ z)).1 h1
  obtain ⟨A, hA, hAo, huA⟩ := mem_nhds_iff.1
    (inter_mem hN (inter_mem (hW.isOpen.mem_nhds huW) (isOpen_regular.mem_nhds hu)))
  refine ⟨A, hAo, huA, fun w hw => (hA hw).2.2, fun w hw z hz hwz => ?_⟩
  have h5 {v : Cover I X} (hv : v ∈ A) (hvw : proj v = proj w) : move m w = v := by
    obtain ⟨l, hl, hlv⟩ := hW.surjOn (hA hw).2.1 ⟨(hA hv).2.1, hvw⟩
    by_cases h : l = m
    · rw [← h]
      exact hlv
    · exact absurd hlv (h4 w (hA hw).1 v (hA hv).1 l (Finset.mem_erase.2 ⟨h, hl⟩))
  exact (h5 hw rfl).symm.trans (h5 hz hwz.symm)

variable (I X) in
/-- The regular part of an orbifold. -/
def RegularPart : Type _ := {x : X // lift x ∈ (regular : Set (Cover I X))}

namespace RegularPart

/-- The inclusion of the regular part. -/
abbrev val (x : RegularPart I X) : X := Subtype.val x

instance : TopologicalSpace (RegularPart I X) := instTopologicalSpaceSubtype

/-- The regular part is open in the orbifold. -/
theorem isOpenEmbedding_val : IsOpenEmbedding (val : RegularPart I X → X) := by
  refine ⟨.subtypeVal, ?_⟩
  have h : range (val : RegularPart I X → X) = proj '' (regular : Set (Cover I X)) := by
    ext x
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, x.2, proj_lift _⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨proj y, lift_mem_regular_iff.2 hy⟩, rfl⟩
  rw [h]
  exact isOpenMap_proj _ isOpen_regular

instance [T2Space X] : T2Space (RegularPart I X) := inferInstanceAs (T2Space (Subtype _))

instance : SecondCountableTopology (RegularPart I X) :=
  have : SecondCountableTopology X :=
    (isOpenQuotientMap_proj I X).isQuotientMap.secondCountableTopology isOpenMap_proj
  Topology.IsInducing.subtypeVal.secondCountableTopology

instance [MeasurableSpace X] : MeasurableSpace (RegularPart I X) := Subtype.instMeasurableSpace

instance [MeasurableSpace X] [BorelSpace X] : BorelSpace (RegularPart I X) :=
  Subtype.borelSpace _

/-- The regular point below a point of the manifold. -/
def below (u : Cover I X) (hu : u ∈ regular) : RegularPart I X :=
  ⟨proj u, lift_mem_regular_iff.2 hu⟩

/-- A local section of the projection. -/
def IsSheet (e : OpenPartialHomeomorph (RegularPart I X) (Cover I X)) : Prop :=
  ∀ x ∈ e.source, proj (e x) = x.1

/-- The points of a sheet are determined by their images. -/
theorem IsSheet.apply_eq {e : OpenPartialHomeomorph (RegularPart I X) (Cover I X)} (he : IsSheet e)
    {u : Cover I X} (hu : u ∈ e.target) {x : RegularPart I X} (h : proj u = x.1) : e x = u := by
  have h1 : e.symm u = x := Subtype.ext ((he _ (e.map_target hu)).symm.trans
    ((congrArg proj (e.right_inv hu)).trans h))
  rw [← h1, e.right_inv hu]

/-- **Each point over a regular point lies in a sheet.** -/
theorem exists_isSheet {x : RegularPart I X} {u : Cover I X} (h : proj u = x.1) :
    ∃ e : OpenPartialHomeomorph (RegularPart I X) (Cover I X), IsSheet e ∧ x ∈ e.source ∧
      e x = u := by
  classical
  have hu : u ∈ regular := by
    rw [← lift_mem_regular_iff, h]
    exact x.2
  obtain rfl : below u hu = x := Subtype.ext h
  obtain ⟨W, hW, huW, hWr, hinj⟩ := exists_injOn_proj hu
  set f : Cover I X → RegularPart I X := fun w => if h : w ∈ regular then below w h else below u hu
    with hf
  have hfW {w : Cover I X} (hw : w ∈ W) : f w = below w (hWr hw) := dif_pos (hWr hw)
  have hfinj : InjOn f W := fun w hw z hz hwz => by
    rw [hfW hw, hfW hz] at hwz
    exact hinj hw hz (congrArg Subtype.val hwz)
  have : Nonempty (Cover I X) := ⟨u⟩
  have hc : ContinuousOn f W := Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (continuous_proj.continuousOn.congr fun w hw => congrArg Subtype.val (hfW hw))
  have ho : IsOpenMap (W.domRestrict f) := fun A hA => by
    have h1 : W.domRestrict f '' A = Subtype.val ⁻¹' (proj '' (Subtype.val '' A)) := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, ⟨w, hw, rfl⟩, (congrArg Subtype.val (hfW w.2)).symm⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, hx⟩
        exact ⟨w, hw, (hfW w.2).trans (Subtype.ext hx)⟩
    rw [h1]
    exact (isOpenMap_proj _ (hW.isOpenMap_subtype_val A hA)).preimage continuous_subtype_val
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hfinj.toPartialEquiv f W) hc ho hW
  refine ⟨e.symm, fun x hx => ?_, ?_, ?_⟩
  · have h1 := e.map_target hx
    exact (congrArg Subtype.val (hfW h1)).symm.trans (congrArg Subtype.val (e.right_inv hx))
  · rw [← hfW huW]
    exact e.map_source huW
  · rw [← hfW huW]
    exact e.left_inv huW

/-- Changes of sheets are smooth. -/
private theorem contMDiffOn_change {e e' : OpenPartialHomeomorph (RegularPart I X) (Cover I X)}
    (he : IsSheet e) (he' : IsSheet e') :
    ContMDiffOn I I ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := fun u hu => by
  obtain ⟨hu1, hu2⟩ : u ∈ e.target ∧ e.symm u ∈ e'.source := hu
  have h1 : proj u = proj (e' (e.symm u)) := by
    rw [he' _ hu2, ← he _ (e.map_target hu1), e.right_inv hu1]
  obtain ⟨g, hg, hgu, hgs, hgp⟩ := exists_between h1
  refine ((hgs.contMDiffAt (g.open_source.mem_nhds hg)).congr_of_eventuallyEq ?_).contMDiffWithinAt
  have h2 : ∀ᶠ w in 𝓝 u, g w ∈ e'.target :=
    (g.continuousAt hg).eventually_mem (e'.open_target.mem_nhds (hgu ▸ e'.map_source hu2))
  filter_upwards [h2, g.open_source.mem_nhds hg, (e.symm ≫ₕ e').open_source.mem_nhds ⟨hu1, hu2⟩]
    with w hw hw' hw''
  exact he'.apply_eq hw ((hgp w hw').trans ((congrArg proj (e.right_inv hw''.1)).symm.trans
    (he _ (e.map_target hw''.1))))

variable (I X) in
/-- Smooth maps between open sets of the manifold over an orbifold. -/
private def smoothMaps : Pregroupoid (Cover I X) where
  property f s := ContMDiffOn I I ∞ f s
  comp hf hg _ _ _ := hg.comp (hf.mono inter_subset_left) inter_subset_right
  id_mem := contMDiffOn_id
  locality _ h := contMDiffOn_of_locally_contMDiffOn h
  congr _ h hf := hf.congr h

/-- The sheet through the chosen point over a point. -/
def sheetAt (x : RegularPart I X) : OpenPartialHomeomorph (RegularPart I X) (Cover I X) :=
  (exists_isSheet (proj_lift x.1)).choose

theorem isSheet_sheetAt (x : RegularPart I X) : IsSheet (sheetAt x) :=
  (exists_isSheet (proj_lift x.1)).choose_spec.1

theorem mem_source_sheetAt (x : RegularPart I X) : x ∈ (sheetAt x).source :=
  (exists_isSheet (proj_lift x.1)).choose_spec.2.1

theorem sheetAt_self (x : RegularPart I X) : sheetAt x x = lift x.1 :=
  (exists_isSheet (proj_lift x.1)).choose_spec.2.2

/-- The regular part is modelled on the manifold over the orbifold. -/
@[instance_reducible]
private def sheets : ChartedSpace (Cover I X) (RegularPart I X) where
  atlas := {e | IsSheet e}
  chartAt := sheetAt
  mem_chart_source := mem_source_sheetAt
  chart_mem_atlas := isSheet_sheetAt

instance : ChartedSpace H (RegularPart I X) :=
  letI := sheets (I := I) (X := X)
  ChartedSpace.comp H (Cover I X) (RegularPart I X)

theorem chartAt_eq (x : RegularPart I X) :
    chartAt H x = sheetAt x ≫ₕ chartAt H (sheetAt x x) := rfl

/-- **The regular part of an orbifold is a manifold.** -/
instance : IsManifold I ∞ (RegularPart I X) :=
  letI := sheets (I := I) (X := X)
  have : HasGroupoid (RegularPart I X) (smoothMaps I X).groupoid :=
    hasGroupoid_of_pregroupoid _ fun he he' => contMDiffOn_change he he'
  { StructureGroupoid.HasGroupoid.comp (smoothMaps I X).groupoid fun e he =>
      (isLocalStructomorphOn_contDiffGroupoid_iff e).2 (mem_groupoid_of_pregroupoid.1 he) with }

instance : SigmaCompactSpace (RegularPart I X) :=
  have : LocallyCompactSpace (RegularPart I X) := Manifold.locallyCompact_of_finiteDimensional I
  inferInstance

private theorem extChartAt_sheetAt (x : RegularPart I X) :
    ∀ᶠ z in 𝓝[range I] extChartAt I x x,
      (extChartAt I (sheetAt x x) ∘ sheetAt x ∘ (extChartAt I x).symm) z = z := by
  filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz using (extChartAt I x).right_inv hz

private theorem contMDiffAt_sheetAt (x : RegularPart I X) : ContMDiffAt I I ∞ (sheetAt x) x :=
  contMDiffAt_iff.2 ⟨(sheetAt x).continuousAt (mem_source_sheetAt x),
    contDiffWithinAt_id.congr_of_eventuallyEq (extChartAt_sheetAt x)
      ((extChartAt I x).right_inv (mem_extChartAt_target x))⟩

/-- The sheet through the chosen point does not change tangent vectors. -/
theorem mfderiv_sheetAt (x : RegularPart I X) (v : TangentSpace I x) :
    mfderiv I I (sheetAt x) x v = v := by
  rw [((contMDiffAt_sheetAt x).mdifferentiableAt (by simp)).mfderiv]
  have h1 := Filter.EventuallyEq.fderivWithin_eq (𝕜 := ℝ) (f := id) (extChartAt_sheetAt x)
    ((extChartAt I x).right_inv (mem_extChartAt_target x))
  exact congrArg (fun L : E →L[ℝ] E => L v) (h1.trans (fderivWithin_id
    (I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x)))))

/-- **Sheets are smooth.** -/
theorem IsSheet.contMDiffOn {e : OpenPartialHomeomorph (RegularPart I X) (Cover I X)}
    (he : IsSheet e) : ContMDiffOn I I ∞ e e.source := fun x hx => by
  have h1 : sheetAt x x ∈ ((sheetAt x).symm ≫ₕ e).source :=
    ⟨(sheetAt x).map_source (mem_source_sheetAt x), by
      rwa [← (sheetAt x).left_inv (mem_source_sheetAt x)] at hx⟩
  have h2 := ((contMDiffOn_change (isSheet_sheetAt x) he).contMDiffAt
    (((sheetAt x).symm ≫ₕ e).open_source.mem_nhds h1)).comp x (contMDiffAt_sheetAt x)
  refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(sheetAt x).open_source.mem_nhds (mem_source_sheetAt x)] with z hz
  exact congrArg e ((sheetAt x).left_inv hz).symm

theorem IsSheet.contMDiffOn_symm {e : OpenPartialHomeomorph (RegularPart I X) (Cover I X)}
    (he : IsSheet e) : ContMDiffOn I I ∞ e.symm e.target := fun u hu => by
  set x := e.symm u
  have h1 := mem_source_sheetAt x
  -- the inverse of the sheet through the chosen point
  have h2 : ContMDiffAt I I ∞ (sheetAt x).symm (sheetAt x x) := by
    have h3 := (sheetAt x).map_source h1
    refine (contMDiffAt_iff_of_mem_source (x := sheetAt x x) (y := x) (mem_chart_source H _)
      (by rw [(sheetAt x).left_inv h1]; exact mem_chart_source H x)).2
        ⟨(sheetAt x).continuousAt_symm h3, ?_⟩
    have h4 : ∀ᶠ z in 𝓝[range I] extChartAt I (sheetAt x x) (sheetAt x x),
        (extChartAt I x ∘ (sheetAt x).symm ∘ (extChartAt I (sheetAt x x)).symm) z = z := by
      have h5 : Tendsto (extChartAt I (sheetAt x x)).symm
          (𝓝[range I] extChartAt I (sheetAt x x) (sheetAt x x)) (𝓝 (sheetAt x x)) := by
        have h := continuousAt_extChartAt_symm (I := I) (sheetAt x x)
        rw [ContinuousAt, extChartAt_to_inv] at h
        exact h.mono_left nhdsWithin_le_nhds
      filter_upwards [h5.eventually ((sheetAt x).open_target.mem_nhds h3),
        extChartAt_target_mem_nhdsWithin (I := I) (sheetAt x x)] with z hz hz'
      have h6 : extChartAt I x ((sheetAt x).symm ((extChartAt I (sheetAt x x)).symm z)) =
          extChartAt I (sheetAt x x) (sheetAt x ((sheetAt x).symm
            ((extChartAt I (sheetAt x x)).symm z))) := rfl
      rw [Function.comp_apply, Function.comp_apply, h6, (sheetAt x).right_inv hz,
        (extChartAt I (sheetAt x x)).right_inv hz']
    exact contDiffWithinAt_id.congr_of_eventuallyEq h4
      (h4.self_of_nhdsWithin (extChartAt_target_subset_range _ (mem_extChartAt_target _)))
  have h3 : u ∈ (e.symm ≫ₕ sheetAt x).source := ⟨hu, h1⟩
  refine ((h2.comp u ((contMDiffOn_change he (isSheet_sheetAt x)).contMDiffAt
    ((e.symm ≫ₕ sheetAt x).open_source.mem_nhds h3))).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(e.symm ≫ₕ sheetAt x).open_source.mem_nhds h3] with w hw
  exact ((sheetAt x).left_inv hw.2).symm

end RegularPart

end FurtherProofs.Orbifold
