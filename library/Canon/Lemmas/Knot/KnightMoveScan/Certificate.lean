/-
The certificate of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Final
import Canon.Lemmas.Knot.KnightMoveScan.Steps1
import Canon.Lemmas.Knot.KnightMoveScan.Steps2
import Canon.Lemmas.Knot.KnightMoveScan.Steps3
import Canon.Lemmas.Knot.KnightMoveScan.Steps4
import Canon.Lemmas.Knot.KnightMoveScan.Steps5
import Canon.Lemmas.Knot.KnightMoveScan.Steps6
import Canon.Lemmas.Knot.KnightMoveScan.Steps7
import Canon.Lemmas.Knot.KnightMoveScan.Steps8
import Canon.Lemmas.Knot.KnightMoveScan.Steps9
import Canon.Lemmas.Knot.KnightMoveScan.Steps10
import Canon.Lemmas.Knot.KnightMoveScan.Steps11
import Canon.Lemmas.Knot.KnightMoveScan.Steps12
import Canon.Lemmas.Knot.KnightMoveScan.Steps13
import Canon.Lemmas.Knot.KnightMoveScan.Steps14
import Canon.Lemmas.Knot.KnightMoveScan.Steps15
import Canon.Lemmas.Knot.KnightMoveScan.Steps16
import Canon.Lemmas.Knot.KnightMoveScan.Steps17
import Canon.Lemmas.Knot.KnightMoveScan.Steps18
import Canon.Lemmas.Knot.KnightMoveScan.Steps19
import Canon.Lemmas.Knot.KnightMoveScan.Steps20
import Canon.Lemmas.Knot.KnightMoveScan.Steps21

/-!
# The certificate of the scan of the counterexample

The checked steps compose to a splitting of the complex of `Knot.knightMoveDiagram` onto the last
stage, a matrix of integers on which the statements about two empty bidegrees, one class and one
long differential are decided.

* `Knot.knightMoveLastStage`: the last stage.
* `Knot.exists_isSplit_knightMoveLastStage`: the splitting.
* `Knot.noGenAt_knightMoveLastStage`, `Knot.classAt_knightMoveLastStage`,
  `Knot.shiftAt_knightMoveLastStage`: what the last stage says.
-/

namespace Knot

open KhovanovB KhovanovB.ColourScan KnightMoveScan

/-- The points at a crossing by number. -/
theorem knightMovePoints_a_b (c : knightMoveDiagram.Crossing) :
    knightMovePoints.a c = ColourCycle.point 76 (2 * c.val) ∧
      knightMovePoints.b c = ColourCycle.point 76 (2 * c.val + 1) := by
  have h : c.val < 38 := c.isLt
  constructor <;> exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm

/-- The circles of the states of the diagram are a setting of a scan. -/
theorem isSetting_knightMoveTable :
    IsSetting 38 knightMoveTable (ColourCycle.statePerm knightMovePoints) :=
  ⟨statePerm_knightMovePoints_point, statePerm_knightMovePoints_update⟩

/-- The last stage of the scan. -/
noncomputable def knightMoveLastStage : Stage := stage38

/-- **Lee's complex of the diagram splits onto the last stage.** -/
theorem exists_isSplit_knightMoveLastStage :
    ∃ ι, IsSplit (initialStage.diff 38)
      (initialStage.complex 38 (ColourCycle.statePerm knightMovePoints))
      (knightMoveLastStage.diff 38)
      (knightMoveLastStage.complex 38 (ColourCycle.statePerm knightMovePoints)) ι := by
  have hπ := isSetting_knightMoveTable
  have h0 : stageOK 76 38 initialStage = true := by decide +kernel
  have d0 : ∀ i p v, v ∈ initialStage.complex 38 (ColourCycle.statePerm knightMovePoints) i p →
      initialStage.diff 38 (initialStage.diff 38 v) = 0 := fun i p v hv =>
    initialStage_diff_diff (Q := knightMovePoints) knightMoveOrientation rfl
      (fun c => (knightMovePoints_a_b c).1) (fun c => (knightMovePoints_a_b c).2) i p v hv
  obtain ⟨_, t1⟩ := exists_isSplit_step0 hπ h0 d0
  obtain ⟨_, u1⟩ := exists_isSplit_step1 hπ stageOK_stage1
    (t1.diff_diff (isFiltered_of_stageOK hπ stageOK_stage1) d0)
  have t2 := t1.comp (isFiltered_of_stageOK hπ stageOK_stage1) u1
  obtain ⟨_, u2⟩ := exists_isSplit_step2 hπ stageOK_stage2
    (t2.diff_diff (isFiltered_of_stageOK hπ stageOK_stage2) d0)
  have t3 := t2.comp (isFiltered_of_stageOK hπ stageOK_stage2) u2
  obtain ⟨_, u3⟩ := exists_isSplit_step3 hπ stageOK_stage3
    (t3.diff_diff (isFiltered_of_stageOK hπ stageOK_stage3) d0)
  have t4 := t3.comp (isFiltered_of_stageOK hπ stageOK_stage3) u3
  obtain ⟨_, u4⟩ := exists_isSplit_step4 hπ stageOK_stage4
    (t4.diff_diff (isFiltered_of_stageOK hπ stageOK_stage4) d0)
  have t5 := t4.comp (isFiltered_of_stageOK hπ stageOK_stage4) u4
  obtain ⟨_, u5⟩ := exists_isSplit_step5 hπ stageOK_stage5
    (t5.diff_diff (isFiltered_of_stageOK hπ stageOK_stage5) d0)
  have t6 := t5.comp (isFiltered_of_stageOK hπ stageOK_stage5) u5
  obtain ⟨_, u6⟩ := exists_isSplit_step6 hπ stageOK_stage6
    (t6.diff_diff (isFiltered_of_stageOK hπ stageOK_stage6) d0)
  have t7 := t6.comp (isFiltered_of_stageOK hπ stageOK_stage6) u6
  obtain ⟨_, u7⟩ := exists_isSplit_step7 hπ stageOK_stage7
    (t7.diff_diff (isFiltered_of_stageOK hπ stageOK_stage7) d0)
  have t8 := t7.comp (isFiltered_of_stageOK hπ stageOK_stage7) u7
  obtain ⟨_, u8⟩ := exists_isSplit_step8 hπ stageOK_stage8
    (t8.diff_diff (isFiltered_of_stageOK hπ stageOK_stage8) d0)
  have t9 := t8.comp (isFiltered_of_stageOK hπ stageOK_stage8) u8
  obtain ⟨_, u9⟩ := exists_isSplit_step9 hπ stageOK_stage9
    (t9.diff_diff (isFiltered_of_stageOK hπ stageOK_stage9) d0)
  have t10 := t9.comp (isFiltered_of_stageOK hπ stageOK_stage9) u9
  obtain ⟨_, u10⟩ := exists_isSplit_step10 hπ stageOK_stage10
    (t10.diff_diff (isFiltered_of_stageOK hπ stageOK_stage10) d0)
  have t11 := t10.comp (isFiltered_of_stageOK hπ stageOK_stage10) u10
  obtain ⟨_, u11⟩ := exists_isSplit_step11 hπ stageOK_stage11
    (t11.diff_diff (isFiltered_of_stageOK hπ stageOK_stage11) d0)
  have t12 := t11.comp (isFiltered_of_stageOK hπ stageOK_stage11) u11
  obtain ⟨_, u12⟩ := exists_isSplit_step12 hπ stageOK_stage12
    (t12.diff_diff (isFiltered_of_stageOK hπ stageOK_stage12) d0)
  have t13 := t12.comp (isFiltered_of_stageOK hπ stageOK_stage12) u12
  obtain ⟨_, u13⟩ := exists_isSplit_step13 hπ stageOK_stage13
    (t13.diff_diff (isFiltered_of_stageOK hπ stageOK_stage13) d0)
  have t14 := t13.comp (isFiltered_of_stageOK hπ stageOK_stage13) u13
  obtain ⟨_, u14⟩ := exists_isSplit_step14 hπ stageOK_stage14
    (t14.diff_diff (isFiltered_of_stageOK hπ stageOK_stage14) d0)
  have t15 := t14.comp (isFiltered_of_stageOK hπ stageOK_stage14) u14
  obtain ⟨_, u15⟩ := exists_isSplit_step15 hπ stageOK_stage15
    (t15.diff_diff (isFiltered_of_stageOK hπ stageOK_stage15) d0)
  have t16 := t15.comp (isFiltered_of_stageOK hπ stageOK_stage15) u15
  obtain ⟨_, u16⟩ := exists_isSplit_step16 hπ stageOK_stage16
    (t16.diff_diff (isFiltered_of_stageOK hπ stageOK_stage16) d0)
  have t17 := t16.comp (isFiltered_of_stageOK hπ stageOK_stage16) u16
  obtain ⟨_, u17⟩ := exists_isSplit_step17 hπ stageOK_stage17
    (t17.diff_diff (isFiltered_of_stageOK hπ stageOK_stage17) d0)
  have t18 := t17.comp (isFiltered_of_stageOK hπ stageOK_stage17) u17
  obtain ⟨_, u18⟩ := exists_isSplit_step18 hπ stageOK_stage18
    (t18.diff_diff (isFiltered_of_stageOK hπ stageOK_stage18) d0)
  have t19 := t18.comp (isFiltered_of_stageOK hπ stageOK_stage18) u18
  obtain ⟨_, u19⟩ := exists_isSplit_step19 hπ stageOK_stage19
    (t19.diff_diff (isFiltered_of_stageOK hπ stageOK_stage19) d0)
  have t20 := t19.comp (isFiltered_of_stageOK hπ stageOK_stage19) u19
  obtain ⟨_, u20⟩ := exists_isSplit_step20 hπ stageOK_stage20
    (t20.diff_diff (isFiltered_of_stageOK hπ stageOK_stage20) d0)
  have t21 := t20.comp (isFiltered_of_stageOK hπ stageOK_stage20) u20
  obtain ⟨_, u21⟩ := exists_isSplit_step21 hπ stageOK_stage21
    (t21.diff_diff (isFiltered_of_stageOK hπ stageOK_stage21) d0)
  have t22 := t21.comp (isFiltered_of_stageOK hπ stageOK_stage21) u21
  obtain ⟨_, u22⟩ := exists_isSplit_step22 hπ stageOK_stage22
    (t22.diff_diff (isFiltered_of_stageOK hπ stageOK_stage22) d0)
  have t23 := t22.comp (isFiltered_of_stageOK hπ stageOK_stage22) u22
  obtain ⟨_, u23⟩ := exists_isSplit_step23 hπ stageOK_stage23
    (t23.diff_diff (isFiltered_of_stageOK hπ stageOK_stage23) d0)
  have t24 := t23.comp (isFiltered_of_stageOK hπ stageOK_stage23) u23
  obtain ⟨_, u24⟩ := exists_isSplit_step24 hπ stageOK_stage24
    (t24.diff_diff (isFiltered_of_stageOK hπ stageOK_stage24) d0)
  have t25 := t24.comp (isFiltered_of_stageOK hπ stageOK_stage24) u24
  obtain ⟨_, u25⟩ := exists_isSplit_step25 hπ stageOK_stage25
    (t25.diff_diff (isFiltered_of_stageOK hπ stageOK_stage25) d0)
  have t26 := t25.comp (isFiltered_of_stageOK hπ stageOK_stage25) u25
  obtain ⟨_, u26⟩ := exists_isSplit_step26 hπ stageOK_stage26
    (t26.diff_diff (isFiltered_of_stageOK hπ stageOK_stage26) d0)
  have t27 := t26.comp (isFiltered_of_stageOK hπ stageOK_stage26) u26
  obtain ⟨_, u27⟩ := exists_isSplit_step27 hπ stageOK_stage27
    (t27.diff_diff (isFiltered_of_stageOK hπ stageOK_stage27) d0)
  have t28 := t27.comp (isFiltered_of_stageOK hπ stageOK_stage27) u27
  obtain ⟨_, u28⟩ := exists_isSplit_step28 hπ stageOK_stage28
    (t28.diff_diff (isFiltered_of_stageOK hπ stageOK_stage28) d0)
  have t29 := t28.comp (isFiltered_of_stageOK hπ stageOK_stage28) u28
  obtain ⟨_, u29⟩ := exists_isSplit_step29 hπ stageOK_stage29
    (t29.diff_diff (isFiltered_of_stageOK hπ stageOK_stage29) d0)
  have t30 := t29.comp (isFiltered_of_stageOK hπ stageOK_stage29) u29
  obtain ⟨_, u30⟩ := exists_isSplit_step30 hπ stageOK_stage30
    (t30.diff_diff (isFiltered_of_stageOK hπ stageOK_stage30) d0)
  have t31 := t30.comp (isFiltered_of_stageOK hπ stageOK_stage30) u30
  obtain ⟨_, u31⟩ := exists_isSplit_step31 hπ stageOK_stage31
    (t31.diff_diff (isFiltered_of_stageOK hπ stageOK_stage31) d0)
  have t32 := t31.comp (isFiltered_of_stageOK hπ stageOK_stage31) u31
  obtain ⟨_, u32⟩ := exists_isSplit_step32 hπ stageOK_stage32
    (t32.diff_diff (isFiltered_of_stageOK hπ stageOK_stage32) d0)
  have t33 := t32.comp (isFiltered_of_stageOK hπ stageOK_stage32) u32
  obtain ⟨_, u33⟩ := exists_isSplit_step33 hπ stageOK_stage33
    (t33.diff_diff (isFiltered_of_stageOK hπ stageOK_stage33) d0)
  have t34 := t33.comp (isFiltered_of_stageOK hπ stageOK_stage33) u33
  obtain ⟨_, u34⟩ := exists_isSplit_step34 hπ stageOK_stage34
    (t34.diff_diff (isFiltered_of_stageOK hπ stageOK_stage34) d0)
  have t35 := t34.comp (isFiltered_of_stageOK hπ stageOK_stage34) u34
  obtain ⟨_, u35⟩ := exists_isSplit_step35 hπ stageOK_stage35
    (t35.diff_diff (isFiltered_of_stageOK hπ stageOK_stage35) d0)
  have t36 := t35.comp (isFiltered_of_stageOK hπ stageOK_stage35) u35
  obtain ⟨_, u36⟩ := exists_isSplit_step36 hπ stageOK_stage36
    (t36.diff_diff (isFiltered_of_stageOK hπ stageOK_stage36) d0)
  have t37 := t36.comp (isFiltered_of_stageOK hπ stageOK_stage36) u36
  obtain ⟨_, u37⟩ := exists_isSplit_step37 hπ stageOK_stage37
    (t37.diff_diff (isFiltered_of_stageOK hπ stageOK_stage37) d0)
  have t38 := t37.comp (isFiltered_of_stageOK hπ stageOK_stage37) u37
  exact ⟨_, t38⟩

/-- **The last stage is a filtered complex.** -/
theorem isFiltered_knightMoveLastStage :
    IsFiltered (knightMoveLastStage.diff (N := 76) 38)
      (knightMoveLastStage.complex 38 (ColourCycle.statePerm knightMovePoints)) :=
  isFiltered_of_stageOK isSetting_knightMoveTable stageOK_stage38

set_option maxRecDepth 100000 in
/-- **The last stage passes the check of a last stage.** -/
theorem lastOK_knightMoveLastStage :
    knightMoveLastStage.lastOK 76 38 knightMoveTable = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The last stage has nothing in the two bidegrees.** -/
theorem noGenAt_knightMoveLastStage :
    knightMoveLastStage.noGenAt 18 13 = true ∧ knightMoveLastStage.noGenAt 20 21 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **A class of the last stage.** -/
theorem classAt_knightMoveLastStage :
    ∃ g, knightMoveLastStage.classAt g 19 17 = true :=
  ⟨263, by decide +kernel⟩

set_option maxRecDepth 100000 in
/-- **A long differential of the last stage.** -/
theorem shiftAt_knightMoveLastStage :
    ∃ φ g, knightMoveLastStage.shiftAt φ g 19 17 = true :=
  ⟨[(142, 1)], 263, by decide +kernel⟩

end Knot
