/-
Open parts of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Lift

/-!
# Open parts of orbifolds

An open part of an orbifold is an orbifold: the manifold over it is part of the manifold over the
whole, and the moves are restricted to it.

## Main definitions

* `FurtherProofs.Orbifold.OrbifoldSpace.coverOver`: the manifold over an open part.
* `FurtherProofs.Orbifold.OrbifoldSpace.openPart`: open parts are orbifolds.
-/

open scoped Manifold ContDiff Topology
open Set TopologicalSpace MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

variable (I) in
/-- The part of the manifold over an open part of an orbifold. -/
def coverOver (O : Opens X) : Opens (Cover I X) := ⟨proj ⁻¹' O, O.2.preimage continuous_proj⟩

variable {O : Opens X} {m : Move I X}

theorem proj_mem (y : coverOver I O) : proj y.1 ∈ O := y.2

theorem move_mem {y : Cover I X} (hy : y ∈ coverOver I O) (h : y ∈ (move m).source) :
    move m y ∈ coverOver I O := by
  show proj (move m y) ∈ O
  rw [proj_move m h]
  exact hy

theorem move_symm_mem {y : Cover I X} (hy : y ∈ coverOver I O) (h : y ∈ (move m).target) :
    (move m).symm y ∈ coverOver I O := by
  show proj ((move m).symm y) ∈ O
  rw [← proj_move m ((move m).map_target h), (move m).right_inv h]
  exact hy

open Classical in
private def moveOn (m : Move I X) (y : coverOver I O) : coverOver I O :=
  if h : y.1 ∈ (move m).source then ⟨move m y, move_mem y.2 h⟩ else y

open Classical in
private def moveBack (m : Move I X) (y : coverOver I O) : coverOver I O :=
  if h : y.1 ∈ (move m).target then ⟨(move m).symm y, move_symm_mem y.2 h⟩ else y

private theorem coe_moveOn {y : coverOver I O} (hy : y.1 ∈ (move m).source) :
    (moveOn m y).1 = move m y.1 := congrArg Subtype.val (dif_pos hy)

private theorem coe_moveBack {y : coverOver I O} (hy : y.1 ∈ (move m).target) :
    (moveBack m y).1 = (move m).symm y.1 := congrArg Subtype.val (dif_pos hy)

variable (O m) in
/-- The restriction of a move to the part over an open part of the orbifold. -/
def moveOver : OpenPartialHomeomorph (coverOver I O) (coverOver I O) where
  toFun := moveOn m
  invFun := moveBack m
  source := Subtype.val ⁻¹' (move m).source
  target := Subtype.val ⁻¹' (move m).target
  map_source' y hy := by
    rw [mem_preimage, coe_moveOn hy]
    exact (move m).map_source hy
  map_target' y hy := by
    rw [mem_preimage, coe_moveBack hy]
    exact (move m).map_target hy
  left_inv' y hy := Subtype.ext (by
    rw [coe_moveBack (by rw [coe_moveOn hy]; exact (move m).map_source hy), coe_moveOn hy]
    exact (move m).left_inv hy)
  right_inv' y hy := Subtype.ext (by
    rw [coe_moveOn (by rw [coe_moveBack hy]; exact (move m).map_target hy), coe_moveBack hy]
    exact (move m).right_inv hy)
  open_source := (move m).open_source.preimage continuous_subtype_val
  open_target := (move m).open_target.preimage continuous_subtype_val
  continuousOn_toFun := Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (((move m).continuousOn.comp continuous_subtype_val.continuousOn fun _ hy => hy).congr
      fun _ hy => coe_moveOn hy)
  continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (((move m).continuousOn_symm.comp continuous_subtype_val.continuousOn fun _ hy => hy).congr
      fun _ hy => coe_moveBack hy)

theorem coe_moveOver {y : coverOver I O} (hy : y.1 ∈ (move m).source) :
    (moveOver O m y).1 = move m y.1 := coe_moveOn hy

theorem coe_moveOver_symm {y : coverOver I O} (hy : y.1 ∈ (move m).target) :
    ((moveOver O m).symm y).1 = (move m).symm y.1 := coe_moveBack hy

/-- **An open part of an orbifold is an orbifold.** -/
instance openPart (O : Opens X) : OrbifoldSpace I O where
  Cover := coverOver I O
  sigmaCompactSpace := by
    have : SecondCountableTopology H := I.isClosedEmbedding.isEmbedding.secondCountableTopology
    have : SecondCountableTopology (Cover I X) := ChartedSpace.secondCountable_of_sigmaCompact H _
    have : LocallyCompactSpace (Cover I X) := Manifold.locallyCompact_of_finiteDimensional I
    have : LocallyCompactSpace (coverOver I O) := (coverOver I O).2.locallyCompactSpace
    infer_instance
  measurableSpace := Subtype.instMeasurableSpace
  borelSpace := inferInstance
  proj y := ⟨proj y.1, y.2⟩
  continuous_proj := (continuous_proj.comp continuous_subtype_val).subtype_mk _
  isOpenMap_proj :=
    (isOpenMap_proj.comp (coverOver I O).2.isOpenMap_subtype_val).subtype_mk _
  Move := Move I X
  move := moveOver O
  contMDiffOn_move m y hy := (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1
    ((((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hy)).comp y
      contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt.congr (fun _ => coe_moveOver)
        (coe_moveOver hy))
  contMDiffOn_move_symm m y hy := (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1
    ((((contMDiffOn_move_symm m).contMDiffAt ((move m).open_target.mem_nhds hy)).comp y
      contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt.congr (fun _ => coe_moveOver_symm)
        (coe_moveOver_symm hy))
  proj_move m y hy := Subtype.ext ((congrArg proj (coe_moveOver hy)).trans (proj_move m hy))
  regular := Subtype.val ⁻¹' regular
  isOpen_regular := isOpen_regular.preimage continuous_subtype_val
  move_mem_regular_iff m y hy := by
    rw [mem_preimage, coe_moveOver hy]
    exact move_mem_regular_iff m hy
  null_compl_regular c := by
    refine measure_mono_null (fun z hz => ?_) (null_compl_regular c.1)
    have h1 := (extChartAt_target (I := I) c).le hz.1
    have h2 : I.symm z ∈ ((chartAt H c.1).subtypeRestr ⟨c⟩).target := h1.1
    have h3 : ((extChartAt I c).symm z).1 = (extChartAt I c.1).symm z :=
      (chartAt H c.1).subtypeRestr_symm_apply ⟨c⟩ h2
    exact ⟨(extChartAt_target (I := I) c.1).ge
      ⟨(chartAt H c.1).subtypeRestr_target_subset _ h2, h1.2⟩, fun h => hz.2 (h3 ▸ h :)⟩
  exists_orbit y := by
    obtain ⟨W, hW, hy, s, h1, h2, h3⟩ := exists_orbit y.1
    refine ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val, hy, s, fun m hm => ?_,
      fun u hu v hv => ?_, fun u hu m hm m' hm' h => ?_⟩
    · refine ⟨fun u hu => (h1 m hm).1 hu, fun u hu => ?_⟩
      rw [mem_preimage, coe_moveOver ((h1 m hm).1 hu)]
      exact (h1 m hm).2 hu
    · obtain ⟨m, hm, h4⟩ := h2 u.1 hu ⟨hv.1, congrArg Subtype.val hv.2⟩
      exact ⟨m, hm, Subtype.ext ((coe_moveOver ((h1 m hm).1 hu)).trans h4)⟩
    · refine h3 u.1 hu hm hm' ?_
      show move m u.1 = move m' u.1
      rw [← coe_moveOver ((h1 m hm).1 hu.1), ← coe_moveOver ((h1 m' hm').1 hu.1)]
      exact congrArg Subtype.val h
  lift x := ⟨lift x.1, show proj (lift x.1) ∈ O by rw [proj_lift]; exact x.2⟩
  proj_lift x := Subtype.ext (proj_lift x.1)
  measurable_lift := by
    intro _ _
    borelize X
    exact (measurable_lift.comp continuous_subtype_val.measurable).subtype_mk
  base y := base y.1
  measurableSet_base m := measurable_subtype_coe (measurableSet_base m)
  lift_mem_source y := lift_mem_source y.1
  move_base y := Subtype.ext ((coe_moveOver (lift_mem_source y.1)).trans (move_base y.1))
  base_lift x := by
    have h1 := lift_mem_source (lift x.1 : Cover I X)
    rw [proj_lift] at h1
    filter_upwards [continuous_subtype_val.continuousAt.eventually (base_lift x.1),
      continuous_subtype_val.continuousAt.eventually ((move _).open_source.mem_nhds h1)]
      with y h2 h3 using Subtype.ext ((coe_moveOver h3).trans h2)

end FurtherProofs.Orbifold.OrbifoldSpace
