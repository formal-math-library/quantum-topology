/-
The pushed reading of the whole and the glued pushed readings of the parts agree.
-/
import Canon.Lemmas.Lasagna.GlTwo.Insert.CollarCharts
import Canon.Lemmas.Lasagna.GlTwo.Insert.WholeSetup

/-!
# Agreement of the maps into the regions

At the last stage of the collapse of the middle collar the map of the whole is the map of the outer
diagram away from the cap, and in it, over the core and over the cap of directions that see the
middle link, the map of the inner diagram in the coordinates of the gluing map, carried by the
middle ball.  Over the other directions it misses the surface.

## Main definitions and results

* `InsertPlan.Model.wholeMap`, `InsertPlan.IsGood.innerMap`: the maps at the last stage.
* `InsertPlan.Model.wholeMap_outer`: away from the cap.
* `InsertPlan.IsSeen`: core and cap of directions.
* `InsertPlan.Model.wholeMap_inner`, `InsertPlan.Model.exists_isSeen`: in the cap.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

namespace FlowData

variable (d : FlowData)

/-- At time `1` the flow takes the directions between the rim and the sphere. -/
theorem map_one_of_mem {y : E4} (h1 : d.rim ≤ ‖y‖) (h2 : ‖y‖ ≤ 1) :
    d.map (1, y) = ‖y‖⁻¹ • y := by
  rw [d.map_of_one_le le_rfl h1,
    radialPush_of_le (w := fun _ : ℝ => d.width) (p := (1 : ℝ)) d.width_pos h2]

/-- So the image of a multiple of a unit vector there is that vector. -/
theorem map_one_smul {r : ℝ} {u : E4} (hu : ‖u‖ = 1) (h1 : d.rim ≤ r) (h2 : r ≤ 1) :
    d.map (1, r • u) = u := by
  have hr : 0 < r := (d.inner_pos.trans d.inner_lt_rim).trans_le h1
  have hn : ‖r • u‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
  rw [d.map_one_of_mem (by rwa [hn]) (by rwa [hn]), hn, inv_smul_smul₀ hr.ne']

end FlowData

variable {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K T : SphereLink} {D₁ : Lasagna.Diagram L₁ K}
  {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T}

namespace InsertPlan

variable {S : InsertPlan D₁ D₂ D} {ρ ε : ℝ} (hS : S.IsGood ρ ε)

theorem middleSlice_apply (y : E4) : S.middle.slice 0 y = S.middle.coord (0, y) := rfl

include hS in
/-- Outside the inner part the inner map is the view. -/
theorem IsGood.coneMap_inner_of_view {p : ℝ} {w : R3 × ℝ} {y : E4}
    (e : S.innerFrame.view.toFun (p, w) = S.middle.coord (0, y)) (h1 : S.flow.inner ≤ ‖y‖)
    (h2 : ‖y‖ ≤ 1) :
    ConeSetup.IsOff S.innerFrame (p, w) ∧
      hS.innerSetup.coneMap (p, w) = S.middle.coord (0, y) := by
  have hout : ∀ j, (p, S.innerFrame.view.toFun (p, w)) ∉
      collarDom S.innerFrame hS.innerSetup.width j := by
    rintro j ⟨ht, hlt⟩
    obtain ⟨y', hy', e'⟩ := hS.collar_inner j _ hlt.le
    have e'' := S.innerFrame.coord_coordInv j ht
    rw [S.coord_inner, ← e', e] at e''
    have h3 := congrArg (fun x => S.middle.coordInv (0, x)) e''
    simp only [S.middle.coordInv_coord (S.middle.mem_source' 0 y h2),
      S.middle.coordInv_coord (S.middle.mem_source' 0 y' (by
        linarith [S.flow.inner_lt_rim, S.flow.rim_le_one]))] at h3
    exact absurd (h3 ▸ hy') (not_lt.2 h1)
  refine ⟨fun j ej => hout j ?_, ?_⟩
  · change w = S.innerFrame.place j p at ej
    rw [ej, (S.innerFrame.place_spec j p).2]
    exact hS.innerSetup.isWidth'.coord_zero_mem j p
  · rw [hS.innerSetup.coneMap_of_notMem (q := (p, w))
      (IsCollarWidth.notMem_innerCollar fun ⟨j, hj⟩ => hout j hj), e]

/-- The map of the inner diagram at the last stage of the collapse. -/
def IsGood.innerMap (w : R3 × ℝ) : E4 :=
  S.flow.chartPush (S.middle.slice 0) (1, hS.innerSetup.coneMap (1, w))

include hS in
/-- Outside the inner part of the collar the inner map takes directions. -/
theorem IsGood.innerMap_of_view {w : R3 × ℝ} {r : ℝ} {u : E4} (hu : ‖u‖ = 1) (hr : S.core ≤ r)
    (hr1 : r ≤ 1) (e : S.innerFrame.view.toFun (1, w) = S.middle.coord (0, r • u)) :
    ConeSetup.IsOff S.innerFrame (1, w) ∧ hS.innerMap w = S.middle.coord (0, u) := by
  have hpos : 0 ≤ r := by
    linarith [hS.rim_lt_core, S.flow.inner_pos, S.flow.inner_lt_rim]
  have hn : ‖r • u‖ = r := by rw [norm_smul, Real.norm_of_nonneg hpos, hu, mul_one]
  obtain ⟨ho, hc⟩ := hS.coneMap_inner_of_view e
    (by rw [hn]; linarith [hS.inner_lt_core]) (by rwa [hn])
  refine ⟨ho, ?_⟩
  rw [IsGood.innerMap, hc, ← middleSlice_apply, hS.isCollarChart_inner.chartPush_apply 1
    (by rw [hn]; linarith [S.flow.width_pos]),
    S.flow.map_one_smul hu (by linarith [hS.rim_lt_core]) hr1]
  rfl

include hS in
/-- At the middle cone point the linear part is the identity. -/
theorem IsGood.linearPart_middle (p : ℝ) :
    linearPart (S.outerFrame.chartMap none) p = ContinuousLinearMap.id ℝ E4 := by
  rw [linearPart, Filter.EventuallyEq.fderiv_eq (f := fun x : ℝ × E4 => x.2)
    (eventually_of_mem ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds
      (show (p, (0 : E4)) ∈ {x : ℝ × E4 | ‖x.2‖ < S.outerRadius none} by
        simpa using (hS.outer_radius none).pos 0))
      fun x hx => show S.outerFrame.chartMap none x = x.2 from
        hS.middle_germ x.2 (le_of_lt hx)), fderiv_snd]
  exact ContinuousLinearMap.ext fun _ => rfl

/-- The inner point is over the core or over the cap of directions. -/
def IsSeen (ρ ε : ℝ) (w : R3 × ℝ) : Prop :=
  ‖spaceToBall w‖ < ρ ∨ (ρ ≤ ‖spaceToBall w‖ ∧
    (‖spaceToBall w‖ = ρ ∨ ∃ x : R3, ‖x‖ < ε ∧
      ‖spaceToBall w‖⁻¹ • spaceToBall w = (skyPoint x : E4)))

include hS in
/-- The flow moves nothing in an outer collar. -/
theorem chartPush_of_notMem_whole (M : S.Model ρ ε) (i : ι₂) {v : E4}
    (hv : ‖v‖ ≤ 1 + 2 * S.flow.width) :
    S.flow.chartPush S.middleChart (1, (S.wholeFrame M.view).coord (.inr i) (1, v)) =
      (S.wholeFrame M.view).coord (.inr i) (1, v) :=
  FlowData.chartPush_of_notMem _ _ fun ⟨y, hy, e⟩ => hS.coord_whole_inr_ne M.view 1 i hv
    (by linarith [mem_closedBall_zero_iff.1 hy.1, S.flow.width_pos]) e.symm

include hS in
/-- In the middle ball the two flows correspond. -/
theorem chartPush_ball (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) {x : E4}
    (hx : ‖x‖ ≤ 1) :
    S.flow.chartPush S.middleChart (1, (D₂.ball none).toFun x) =
      (D₂.ball none).toFun (S.flow.chartPush (S.middle.slice 0) (1, x)) := by
  obtain ⟨y, hy, rfl⟩ := S.middle.exists_coord_eq 0 hx
  have hy' : ‖y‖ < 1 + 2 * S.flow.width := by linarith [S.flow.width_pos]
  rw [← middleChart_apply, (hS.isCollarChart_middle h).chartPush_apply 1 hy', middleChart_apply,
    ← middleSlice_apply y, hS.isCollarChart_inner.chartPush_apply 1 hy', middleSlice_apply]

namespace Model

variable (M : S.Model ρ ε)

include hS in
/-- Outside the inner part of the middle collar the map of the whole is the view. -/
theorem coneMap_whole_of_view {p : ℝ} {z : R3 × ℝ} {y : E4}
    (e : (S.wholeFrame M.view).view.toFun (p, z) = S.middleChart y)
    (h1 : S.flow.inner ≤ ‖y‖) (h2 : ‖y‖ ≤ 1 + 2 * S.flow.width) :
    ConeSetup.IsOff (S.wholeFrame M.view) (p, z) ∧
      (M.setup hS).coneMap (p, z) = S.middleChart y := by
  have hout : ∀ i, (p, (S.wholeFrame M.view).view.toFun (p, z)) ∉
      collarDom (S.wholeFrame M.view) (M.setup hS).width i := fun i =>
    e ▸ hS.notMem_collarDom_whole M.view rfl h2 h1 i
  refine ⟨fun i ei => hout i ?_, ?_⟩
  · change z = (S.wholeFrame M.view).place i p at ei
    rw [ei, ((S.wholeFrame M.view).place_spec i p).2]
    exact (M.setup hS).isWidth'.coord_zero_mem i p
  · rw [(M.setup hS).coneMap_of_notMem (q := (p, z))
      (IsCollarWidth.notMem_innerCollar fun ⟨i, hi⟩ => hout i hi), e]

/-- The map of the whole at the last stage of the collapse. -/
def wholeMap (hS : S.IsGood ρ ε) (z : R3 × ℝ) : E4 :=
  S.flow.chartPush S.middleChart (1, (M.setup hS).coneMap (1, z))

variable (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)
include hS h

/-- At a point seen at a multiple of a unit vector in the collar the map takes that vector. -/
theorem wholeMap_of_view {z : R3 × ℝ} {r : ℝ} {u : E4} (hu : ‖u‖ = 1) (hr : S.core ≤ r)
    (hr1 : r ≤ 1) (e : (S.wholeFrame M.view).view.toFun (1, z) = S.middleChart (r • u)) :
    ConeSetup.IsOff (S.wholeFrame M.view) (1, z) ∧ M.wholeMap hS z = S.middleChart u := by
  have hpos : 0 ≤ r := by
    linarith [hS.rim_lt_core, S.flow.inner_pos, S.flow.inner_lt_rim]
  have hn : ‖r • u‖ = r := by rw [norm_smul, Real.norm_of_nonneg hpos, hu, mul_one]
  obtain ⟨ho, hc⟩ := M.coneMap_whole_of_view hS e
    (by rw [hn]; linarith [hS.inner_lt_core]) (by rw [hn]; linarith [S.flow.width_pos])
  refine ⟨ho, ?_⟩
  rw [wholeMap, hc, (hS.isCollarChart_middle h).chartPush_apply 1
    (by rw [hn]; linarith [S.flow.width_pos]),
    S.flow.map_one_smul hu (by linarith [hS.rim_lt_core]) hr1]

omit h in
theorem norm_place_inl_lt (j : ι₁) :
    ‖spaceTime.symm ((S.wholeFrame M.view).place (.inl j) 0 - S.outerFrame.place none 0)‖ <
      4 * M.size := by
  have hm := (M.isSimilarOn hS 0).place_mem j
  rw [(M.isSimilarOn hS 0).place_eq j, M.origin_add_smul (by linarith [hm.1]), ← smul_capVector,
    add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply, norm_smul,
    Real.norm_of_nonneg M.size_pos.le, mul_comm]
  exact mul_lt_mul_of_pos_right (M.norm_capVector_lt hm.2.le) M.size_pos

omit h in
/-- Away from the cap the places are those of the outer diagram. -/
theorem isOff_iff_outer {z : R3 × ℝ}
    (hz : 4 * M.size ≤ ‖ConeSetup.offset S.outerFrame none (1, z)‖) :
    ConeSetup.IsOff (S.wholeFrame M.view) (1, z) ↔ ConeSetup.IsOff S.outerFrame (1, z) := by
  refine ⟨fun ho i e => ?_, fun ho i e => ?_⟩
  · cases i with
    | none =>
      change z = S.outerFrame.place none 1 at e
      simp [ConeSetup.offset, e] at hz
      linarith [M.size_pos]
    | some i => exact ho (.inr i) (e.trans (M.isWholeView.place_inr hS 1 i).symm)
  · cases i with
    | inl j =>
      change z = (S.wholeFrame M.view).place (.inl j) 1 at e
      subst e
      exact absurd (M.norm_place_inl_lt hS j) (not_lt.2 hz)
    | inr i => exact ho (some i) (e.trans (M.isWholeView.place_inr hS 1 i))

/-- **Away from the cap it is the map of the outer diagram.** -/
theorem wholeMap_outer {z : R3 × ℝ}
    (hz : 4 * M.size ≤ ‖ConeSetup.offset S.outerFrame none (1, z)‖)
    (ho : ConeSetup.IsOff S.outerFrame (1, z)) :
    M.wholeMap hS z = hS.outerSetup.coneMap (1, z) := by
  have hw := S.flow.width_pos
  have hq : (0 : ℝ) < S.bound := by
    linarith [hS.core_lt, hS.rim_lt_core, S.flow.inner_pos, S.flow.inner_lt_rim]
  by_cases hn : ∃ i, hS.outerSetup.IsNear i (1, z)
  · obtain ⟨i, hi⟩ := hn
    cases i with
    | none =>
      set v := ConeSetup.offset S.outerFrame none (1, z) with hv
      have hvR : ‖v‖ < S.outerRadius none := hi
      have ev : S.outerFrame.view.toFun (1, z) = S.middleChart v := by
        rw [← hS.view_outer_middle (p := 1) hvR.le]
        congr 2
        exact (ConeSetup.place_add_offset (F := S.outerFrame) none (1, z)).symm
      obtain ⟨r, hr, hrq, -, hJ⟩ := M.outer v hz
      have hv0 : 0 < ‖v‖ := by linarith [M.size_pos]
      set u := spin (Twist.const (0 : R3) 1 one_pos : Twist ℝ) (fun _ => S.outerRadius none) (0, v)
      have hu : ‖u‖ = ‖v‖ := norm_spin _ _ _
      have hu1 : ‖‖v‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, hu, inv_mul_cancel₀ hv0.ne']
      have hvq : ‖v‖ ≤ S.bound := by linarith [hS.middle_radius, hS.core_lt]
      have hev := M.isWholeView.view_eq hS (p := 1) (z := z)
        (show ‖v‖ ≤ 1 + 2 * S.flow.width by linarith [hS.bound_lt]) ev
      rw [hJ] at hev
      rw [(M.wholeMap_of_view hS h hu1 hr ((hrq hvq).trans hS.bound_lt.le) hev).2,
        hS.outerSetup.coneMap_of_near hi]
      have hs : hS.outerSetup.straightMap none (1, z) = u := by
        show straight (S.outerFrame.chartMap none) (fun _ => S.outerRadius none)
          (1, spin (S.outerTwists none) (fun _ => S.outerRadius none) (1, v)) = u
        have hsp : spin (S.outerTwists none) (fun _ => S.outerRadius none) (1, v) = u := rfl
        rw [hsp, straight, hS.linearPart_middle,
          show S.outerFrame.chartMap none (1, u) = u from hS.middle_germ u (by linarith)]
        simp
      rw [hs, hu, S.coord_outer_none]
    | some i =>
      obtain ⟨hmem, -, hch⟩ := hS.outerSetup.view_of_near hi
      set x := S.outerFrame.chartMap (some i) (1, ConeSetup.offset S.outerFrame (some i) (1, z))
      have ex : S.outerFrame.view.toFun (1, z) = S.outerFrame.coord (some i) (1, x) := by
        rw [← hch]
        exact (S.outerFrame.coord_coordInv (some i) hmem.1).symm
      have hx : ‖x‖ ≤ 1 + 2 * S.flow.width := by
        have := hmem.2
        rw [hch] at this
        exact this.le
      have hoff : ConeSetup.offset (S.wholeFrame M.view) (.inr i) (1, z) =
          ConeSetup.offset S.outerFrame (some i) (1, z) := by
        simp only [ConeSetup.offset, M.isWholeView.place_inr hS 1 i]
      have hnear : (M.setup hS).IsNear (.inr i) (1, z) := by
        show ‖ConeSetup.offset (S.wholeFrame M.view) (.inr i) (1, z)‖ < S.outerRadius (some i)
        rw [hoff]
        exact hi
      have hs : (M.setup hS).straightMap (.inr i) (1, z) =
          hS.outerSetup.straightMap (some i) (1, z) := by
        set u := spin (S.outerTwists (some i)) (fun _ => S.outerRadius (some i))
          (1, ConeSetup.offset S.outerFrame (some i) (1, z))
        have hu : ‖u‖ ≤ S.outerRadius (some i) := by
          rw [norm_spin]
          exact le_of_lt hi
        show straight ((S.wholeFrame M.view).chartMap (.inr i)) (fun _ => S.outerRadius (some i))
          (1, spin (S.outerTwists (some i)) (fun _ => S.outerRadius (some i))
            (1, ConeSetup.offset (S.wholeFrame M.view) (.inr i) (1, z))) =
          straight (S.outerFrame.chartMap (some i)) (fun _ => S.outerRadius (some i)) (1, u)
        rw [hoff, straight, straight,
          show linearPart ((S.wholeFrame M.view).chartMap (.inr i)) 1 =
            linearPart (S.outerFrame.chartMap (some i)) 1 by
          rw [linearPart, linearPart, (M.isWholeView.eventually_chartMap_inr hS 1 i).fderiv_eq],
          (M.isWholeView.chartMap_inr hS ((hS.outer_radius (some i)).mem 1 u hu)).2]
      have hn1 : ‖‖hS.outerSetup.straightMap (some i) (1, z)‖⁻¹ •
          hS.outerSetup.straightMap (some i) (1, z)‖ ≤ 1 + 2 * S.flow.width := by
        rw [norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (hS.outerSetup.straightMap_ne_zero hi (ho (some i))))]
        linarith
      rw [wholeMap, (M.setup hS).coneMap_of_near hnear, hs, hS.outerSetup.coneMap_of_near hi,
        chartPush_of_notMem_whole hS M i hn1, hS.coord_whole_inr M.view 1 i hn1]
  · have hn' := not_exists.1 hn
    rw [hS.outerSetup.coneMap_of_far hn']
    set y := S.outerFrame.view.toFun (1, z)
    by_cases hm : (1, y) ∈ collarDom S.outerFrame hS.outerSetup.width none
    · set v := S.outerFrame.coordInv none (1, y)
      have hv2 : ‖v‖ < 1 + 2 * S.flow.width := hm.2
      have ev : y = S.middleChart v := by
        rw [← S.coord_outer_none 1 v]
        exact (S.outerFrame.coord_coordInv none hm.1).symm
      have hz0 : z.2 < 0 := (S.outerFrame.view.norm_lt_one_iff 1 z).1
        (hS.outerSetup.isWidth'.norm_lt hm)
      have hvR : S.outerRadius none ≤ ‖v‖ := not_lt.1 fun hlt => hn' none (by
        have e := hS.view_outer_middle (p := 1) hlt.le
        rw [← ev] at e
        have hneg := (S.outerFrame.view.norm_lt_one_iff 1 _).1
          (e.symm ▸ hS.outerSetup.isWidth'.norm_lt hm)
        have e' := S.outerFrame.view.place_apply' 1 _ hneg
        rw [e, show S.outerFrame.view.place (1, y) = z from
          S.outerFrame.view.place_apply' 1 z hz0] at e'
        show ‖ConeSetup.offset S.outerFrame none (1, z)‖ < S.outerRadius none
        rw [e']
        simpa [ConeSetup.offset] using hlt)
      have hv0 : v ≠ 0 := fun e0 => by
        rw [e0, norm_zero] at hvR
        linarith [(hS.outer_radius none).pos 0]
      obtain ⟨r, hr, hrq, hrv, hJ⟩ := M.outer v (by
        linarith [M.size_le, M.size_pos])
      rw [spin_of_ge (p := (0 : ℝ)) ((hS.outer_radius none).pos 0) (by linarith [norm_nonneg v])]
        at hJ
      have hev := M.isWholeView.view_eq hS hv2.le ev
      rw [hJ] at hev
      have hrpos : 0 < r := by
        linarith [hS.rim_lt_core, S.flow.inner_pos, S.flow.inner_lt_rim]
      have hn1 : ‖r • (‖v‖⁻¹ • v)‖ = r := by
        rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0),
          mul_one, Real.norm_of_nonneg hrpos.le]
      have hr2 : r < 1 + 2 * S.flow.width := by
        rcases le_or_gt ‖v‖ S.bound with hb | hb
        · linarith [hrq hb, hS.bound_lt]
        · rwa [hrv hb.le]
      obtain ⟨-, hc⟩ := M.coneMap_whole_of_view hS hev (by linarith [hS.inner_lt_core])
        (by linarith)
      rw [wholeMap, hc, (hS.isCollarChart_middle h).chartPush_apply 1 (hn1.trans_lt hr2),
        hS.outerSetup.isWidth'.collapse_eq hm, S.flow.map_of_one_le le_rfl
          (by linarith [hS.rim_lt_core]), S.coord_outer_none]
      congr 1
      rcases le_or_gt ‖v‖ S.bound with hb | hb
      · show radialPush (fun _ : ℝ => S.flow.width) (1, r • (‖v‖⁻¹ • v)) =
          radialPush (fun _ : ℝ => S.flow.width) (1, v)
        rw [radialPush_of_le (w := fun _ : ℝ => S.flow.width) (p := (1 : ℝ)) hw
            (by rw [hn1]; exact (hrq hb).trans hS.bound_lt.le),
          radialPush_of_le (w := fun _ : ℝ => S.flow.width) (p := (1 : ℝ)) (y := v) hw
            (hb.trans hS.bound_lt.le),
          hn1, inv_smul_smul₀ hrpos.ne']
      · rw [hrv hb.le, smul_inv_smul₀ (norm_ne_zero_iff.2 hv0)]
        rfl
    · have hnm : ∀ x, ‖x‖ < 1 + 2 * S.flow.width → y ≠ S.middleChart x := fun x hx e => hm (by
        rw [e, ← S.coord_outer_none 1 x]
        exact hS.outerSetup.isWidth'.coord_mem hx)
      have hv' : (S.wholeFrame M.view).view.toFun (1, z) = y :=
        M.isWholeView.view_eq_of_notMem fun ⟨x, hx, e⟩ => hnm x
          (by linarith [mem_closedBall_zero_iff.1 hx, hS.bound_lt]) e.symm
      have hfar : ∀ i, ¬(M.setup hS).IsNear i (1, z) := by
        rintro (j | i) hi
        · obtain ⟨hmem, -⟩ := (M.setup hS).view_of_near hi
          obtain ⟨x, hx, e⟩ := hS.exists_whole_inl M.view 1 j hmem.2.le
          refine hnm x (by linarith [S.flow.inner_lt_rim, S.flow.rim_le_one]) ?_
          rw [← hv', ← e]
          exact ((S.wholeFrame M.view).coord_coordInv _ hmem.1).symm
        · refine hn' (some i) ?_
          show ‖ConeSetup.offset S.outerFrame (some i) (1, z)‖ < S.outerRadius (some i)
          rw [show ConeSetup.offset S.outerFrame (some i) (1, z) =
            ConeSetup.offset (S.wholeFrame M.view) (.inr i) (1, z) by
            simp only [ConeSetup.offset, M.isWholeView.place_inr hS 1 i]]
          exact hi
      rw [wholeMap, (M.setup hS).coneMap_of_far hfar, hv']
      by_cases hi : ∃ i, (1, y) ∈ collarDom S.outerFrame hS.outerSetup.width i
      · obtain ⟨i, hi⟩ := hi
        cases i with
        | none => exact absurd hi hm
        | some i =>
          set x := S.outerFrame.coordInv (some i) (1, y)
          have hx : ‖x‖ < 1 + 2 * S.flow.width := hi.2
          have e : (S.wholeFrame M.view).coord (.inr i) (1, x) = y := by
            rw [hS.coord_whole_inr M.view 1 i hx.le]
            exact S.outerFrame.coord_coordInv (some i) hi.1
          have hmem : (1, y) ∈ collarDom (S.wholeFrame M.view) (M.setup hS).width (.inr i) :=
            e ▸ (M.setup hS).isWidth'.coord_mem hx
          have hx0 : x ≠ 0 := IsCollarWidth.coordInv_ne_zero hi fun e0 => ho (some i) (by
            show z = _
            rw [BallFrame.place, ← e0]
            exact (S.outerFrame.view.place_apply' 1 z ((S.outerFrame.view.norm_lt_one_iff 1 z).1
              (hS.outerSetup.isWidth'.norm_lt hi))).symm)
          have hp : ‖radialPush (fun _ : ℝ => S.flow.width) (1, x)‖ ≤ 1 + 2 * S.flow.width :=
            (hS.outerSetup.isWidth'.norm_push_lt hx hx0).le
          rw [(M.setup hS).isWidth'.collapse_eq hmem, hS.outerSetup.isWidth'.collapse_eq hi,
            show (S.wholeFrame M.view).coordInv (.inr i) (1, y) = x by
              rw [← e, (S.wholeFrame M.view).coordInv_coord _
                ((M.setup hS).isWidth'.mem _ 1 x hx.le).1]]
          show S.flow.chartPush S.middleChart (1, (S.wholeFrame M.view).coord (.inr i)
            (1, radialPush (fun _ : ℝ => S.flow.width) (1, x))) = _
          rw [chartPush_of_notMem_whole hS M i hp, hS.coord_whole_inr M.view 1 i hp]
          rfl
      · rw [hS.outerSetup.isWidth'.collapse_of_far (IsCollarWidth.notMem_innerCollar hi),
          (M.setup hS).isWidth'.collapse_of_far (IsCollarWidth.notMem_innerCollar ?_)]
        · exact FlowData.chartPush_of_notMem _ _ fun ⟨x, hx, e⟩ => hnm x
            (by linarith [mem_closedBall_zero_iff.1 hx.1]) e.symm
        · rintro ⟨j | i, hj⟩
          · obtain ⟨x, hx, e⟩ := hS.exists_whole_inl M.view 1 j hj.2.le
            refine hnm x (by linarith [S.flow.inner_lt_rim, S.flow.rim_le_one]) ?_
            rw [← e]
            exact ((S.wholeFrame M.view).coord_coordInv _ hj.1).symm
          · refine hi ⟨some i, ?_⟩
            rw [← (S.wholeFrame M.view).coord_coordInv _ hj.1,
              hS.coord_whole_inr M.view 1 i hj.2.le]
            exact hS.outerSetup.isWidth'.coord_mem hj.2

/-- **Over core and cap it is the map of the inner diagram.** -/
theorem wholeMap_inner {w : R3 × ℝ} (hv : 2 * ‖M.size • capVector w‖ ≤ S.outerRadius none)
    (hw : IsSeen ρ ε w) :
    (ConeSetup.IsOff (S.wholeFrame M.view)
        (1, glueMap (S.outerFrame.place none 0) M.size (1 / 4) w) ↔
      ConeSetup.IsOff S.innerFrame (1, w)) ∧
    (ConeSetup.IsOff S.innerFrame (1, w) →
      M.wholeMap hS (glueMap (S.outerFrame.place none 0) M.size (1 / 4) w) =
        (D₂.ball none).toFun (hS.innerMap w)) := by
  rcases hw with hw | ⟨hw, hd⟩
  · have hneg : w.2 < 0 := snd_neg_of_norm_spaceToBall_lt (hw.trans M.rho_lt_one)
    obtain ⟨hoff, heq⟩ := (M.isSimilarOn hS 1).coneMap_eq (Tw := S.innerTwists) (Tw' := M.twists)
      (X := hS.innerSetup) (X' := M.setup hS) (fun _ => ⟨rfl, rfl⟩) rfl
      (fun j v hv => hS.coord_whole_inl M.view 1 j hv) (fun _ => rfl)
      (fun j v hv => ⟨snd_neg_of_norm_spaceToBall_lt ((hS.inner_core j v hv).trans M.rho_lt_one),
        hS.inner_core j v hv⟩)
      (fun i hi v hv hmem => by
        obtain ⟨x, hx, e⟩ := hmem
        cases i with
        | inl j => exact hi ⟨j, rfl⟩
        | inr i =>
          obtain ⟨y, hy, e'⟩ := S.middle.exists_coord_eq 0 (mem_closedBall_zero_iff.1 hx)
          refine hS.coord_whole_inr_ne M.view 1 i hv
            (show ‖y‖ ≤ 1 + 2 * S.flow.width by linarith [S.flow.width_pos]) ?_
          rw [middleChart_apply, e']
          exact e.symm)
      (z := w) ⟨hneg, hw⟩
    rw [M.origin_add_smul (by linarith)] at hoff heq
    refine ⟨hoff, fun ho => ?_⟩
    rw [wholeMap, IsGood.innerMap]
    rw [heq ho]
    exact chartPush_ball hS h (mem_closedBall_zero_iff.1 (hS.innerSetup.coneMap_mem ho).1)
  · have hpos : 0 < ‖spaceToBall w‖ := M.rho_pos.trans_le hw
    set u := ‖spaceToBall w‖⁻¹ • spaceToBall w with hu
    have hu1 : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    obtain ⟨hcm, hdir⟩ : ρ ≤ ‖M.coreMap (capVector w)‖ ∧
        ‖M.coreMap (capVector w)‖⁻¹ • M.coreMap (capVector w) = u := by
      rcases hd with hρ | ⟨x, hx, e⟩
      · rw [(M.core w hρ.le).2]
        exact ⟨hw, rfl⟩
      · obtain ⟨-, h1, h2⟩ := M.cap w hw x hx e
        exact ⟨h1, h2.trans e.symm⟩
    have hv' : ‖M.size • capVector w‖ ≤ S.outerRadius none := by
      linarith [norm_nonneg (M.size • capVector w)]
    obtain ⟨r, hr, hrq, hJ⟩ := (M.inner _ hv).2 (by rwa [inv_smul_smul₀ M.size_pos.ne'])
    rw [inv_smul_smul₀ M.size_pos.ne', hdir] at hJ
    have e1 := hS.view_outer_middle (p := 1) hv'
    rw [show S.outerFrame.place none 1 = S.outerFrame.place none 0 from rfl, smul_capVector] at e1
    have e2 := M.isWholeView.view_eq hS
      (show ‖M.size • capVector w‖ ≤ 1 + 2 * S.flow.width by
        linarith [hS.middle_radius, hS.core_lt, hS.bound_lt, S.flow.width_pos]) e1
    rw [hJ] at e2
    obtain ⟨hoD, heD⟩ := M.wholeMap_of_view hS h hu1 hr (hrq.trans hS.bound_lt.le) e2
    obtain ⟨r', hr', hr1, e3, -⟩ :=
      hS.shrink_off (spaceToBall w) hw (norm_spaceToBall_le_one w)
    obtain ⟨hoI, heI⟩ := hS.innerMap_of_view hu1 hr' hr1 (w := w) (by rw [view_inner, e3])
    exact ⟨iff_of_true hoD hoI, fun _ => by rw [heD, heI, middleChart_apply]⟩

/-- Where the map meets the surface in the cap the point is over core or cap. -/
theorem exists_isSeen {v : E4} (hv : 2 * ‖v‖ ≤ S.outerRadius none)
    (hS' : M.wholeMap hS (S.outerFrame.place none 0 + spaceTime v) ∈ D.surface.carrier) :
    ∃ w, v = M.size • capVector w ∧ IsSeen ρ ε w := by
  set y := M.coreMap (M.size⁻¹ • v)
  rcases le_or_gt ‖y‖ ρ with hy | hy
  · obtain ⟨-, e⟩ := ballToSpace_spec (y := y) (hy.trans_lt M.rho_lt_one)
    refine ⟨ballToSpace y, ?_, ?_⟩
    · have h1 : M.coreMap (capVector (ballToSpace y)) = y := by
        rw [(M.core _ (by rwa [e])).2, e]
      rw [M.injective h1, smul_inv_smul₀ M.size_pos.ne']
    · rcases hy.lt_or_eq with hlt | heq
      · exact Or.inl (by rwa [e])
      · exact Or.inr ⟨by rw [e, heq], Or.inl (by rw [e, heq])⟩
  · have hy0 : 0 < ‖y‖ := M.rho_pos.trans hy
    obtain ⟨r, hr, hrq, hJ⟩ := (M.inner v hv).2 hy.le
    set u := ‖y‖⁻¹ • y
    have hu1 : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
    have hv' : ‖v‖ ≤ S.outerRadius none := by linarith [norm_nonneg v]
    have e2 := M.isWholeView.view_eq hS
      (show ‖v‖ ≤ 1 + 2 * S.flow.width by
        linarith [hS.middle_radius, hS.core_lt, hS.bound_lt, S.flow.width_pos])
      (hS.view_outer_middle (p := 1) hv')
    rw [hJ] at e2
    have e3 := (M.wholeMap_of_view hS h hu1 hr (hrq.trans hS.bound_lt.le) e2).2
    rw [show S.outerFrame.place none 1 = S.outerFrame.place none 0 from rfl] at e3
    rw [e3, middleChart_apply] at hS'
    have hc : S.middle.sphereDiffeo 0 ⟨u, mem_sphere_zero_iff_norm.2 hu1⟩ ∈ K.carrier :=
      (coe_mem_carrier_iff D₁ _).1
        ((mem_insertion_iff h (mem_closedBall_zero_iff.2 (S.middle.norm_coord_le 0 hu1.le))).1 hS')
    obtain ⟨x, hx, ex⟩ := hS.cap _ hc
    obtain ⟨w, hwv, hwρ, hwd⟩ :=
      M.cap_converse _ hy.le x hx (show u = _ from congrArg Subtype.val ex)
    exact ⟨w, by rw [hwv, smul_inv_smul₀ M.size_pos.ne'], Or.inr ⟨hwρ, Or.inr ⟨x, hx, hwd⟩⟩⟩

end Model

end InsertPlan

end Lasagna.GlTwo

end
