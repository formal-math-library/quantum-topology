/-
Lines between the discs of two flows.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.Graphs

/-!
# Lines between the discs of two flows

The orbit over a saddle of index two on a rim comes to the inside of a disc, and so do the orbits
nearby.  So there is a line from the disc of the saddle to this disc.  Lines on which two flows are
equal are lines of both.

## Main results

* `RimField.FlowBoxes.HasLinesIn.exists_hasLineIn`: the line beside the branch out of a saddle;
* `RimField.TwoFlows.hasLineIn_partner_iff`: the lines of two flows.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

variable {M : ClosedOrientedManifold 3} {N : ℕ}

namespace FlowBoxes

variable {B : FlowBoxes M.carrier N} {U : Set M.carrier}

/-- Near an orbit to the inside of a disc all orbits go to the inside of this disc. -/
theorem eventually_exists_point {x : M.carrier} {s : ℝ} (hs : 0 < s) {j : Fin N} {p : ℂ × ℝ}
    (hp2 : p.2 = -2) (hp : ‖p.1‖ < B.radius) (hx : B.flow s x = B.point j p) {O : Set M.carrier}
    (hO : IsOpen O) (h : ∀ σ ∈ Icc 0 s, B.flow σ x ∈ O) : ∀ᶠ y in 𝓝 x, ∃ (q : ℂ × ℝ) (r : ℝ),
      q.2 = -2 ∧ ‖q.1‖ < B.radius ∧ 0 ≤ r ∧ B.flow r y = B.point j q ∧
        ∀ σ ∈ Icc 0 r, B.flow σ y ∈ O := by
  have hδ := B.halfHeight_pos
  have hc : Continuous fun q : ℝ × M.carrier => B.flow q.1 q.2 := B.isFlow.contMDiff.continuous
  have hpn := normSq_le_of_norm_le hp.le
  -- a point above the bottom
  have hx1 : B.flow (s + B.halfHeight / 2) x = B.point j (p.1, -1) := by
    have h1 := B.flow_vertical j hpn (a := -2) (b := -1) le_rfl (by norm_num) (by norm_num)
    rw [← hp2, Prod.mk.eta, ← hx, ← B.isFlow.map_add] at h1
    rw [← h1, hp2, add_comm]
    congr 2
    field_simp
    norm_num
  have hpb : (p.1, (-1 : ℝ)) ∈ box B.thickness := ⟨hpn, by norm_num⟩
  set f : M.carrier → M.carrier := B.flow (s + B.halfHeight / 2)
  have hf : ContinuousAt f x := (hc.comp (continuous_const.prodMk continuous_id)).continuousAt
  have hfj : f x ∈ (B.chart j).source := hx1 ▸ B.point_mem_source j hpb
  have hq : ContinuousAt (fun y => B.coord j (f y)) x :=
    ((B.continuousOn_coord j).continuousAt ((B.chart j).open_source.mem_nhds hfj)).comp hf
  have hqx : B.coord j (f x) = (p.1, -1) := by rw [hx1, B.coord_point j hpb]
  obtain ⟨η, hη, hηO⟩ : ∃ η > 0, ∀ σ ∈ Icc 0 (s + η), B.flow σ x ∈ O := by
    have h1 : ∀ᶠ σ in 𝓝 s, B.flow σ x ∈ O :=
      (hc.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
        (hO.mem_nhds (h s ⟨hs.le, le_rfl⟩))
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨η / 2, half_pos hη, fun σ hσ => ?_⟩
    rcases le_total σ s with h3 | h3
    · exact h σ ⟨hσ.1, h3⟩
    · refine h2 ?_
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [hσ.2]
  have h1 : ∀ᶠ y in 𝓝 x, ∀ σ ∈ Icc 0 (s + η), B.flow σ y ∈ O :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun σ hσ =>
      (hc.comp continuous_swap).continuousAt.eventually (hO.mem_nhds (hηO σ hσ))
  set r : M.carrier → ℝ := fun y => s - B.halfHeight / 2 * ((B.coord j (f y)).2 + 1)
  have hr : ContinuousAt r x := continuousAt_const.sub (continuousAt_const.mul
    ((continuous_snd.continuousAt.comp hq).add continuousAt_const))
  have hrx : r x = s := by simp [r, hqx]
  filter_upwards [h1, hf.eventually ((B.chart j).open_source.mem_nhds hfj),
    (continuous_norm.continuousAt.comp (continuous_fst.continuousAt.comp hq)).eventually
      (gt_mem_nhds (show _ < B.radius by simpa [hqx] using hp)),
    (continuous_snd.continuousAt.comp hq).eventually (Icc_mem_nhds
      (show (-2 : ℝ) < _ by norm_num [hqx]) (show _ < (2 : ℝ) by norm_num [hqx])),
    hr.eventually (Icc_mem_nhds (show 0 < r x by rwa [hrx]) (show r x < s + η by linarith))]
    with y h1 h2 h3 h4 h5
  refine ⟨((B.coord j (f y)).1, -2), r y, rfl, h3, h5.1, ?_, fun σ hσ => h1 σ ⟨hσ.1,
    hσ.2.trans h5.2⟩⟩
  have h6 := B.flow_vertical j (normSq_le_of_norm_le (B := B) (v := (B.coord j (f y)).1) h3.le)
    (a := -2) (b := (B.coord j (f y)).2) le_rfl h4.1 h4.2
  rw [Prod.mk.eta, B.point_coord j h2] at h6
  have h7 := congrArg (B.flow (-(((B.coord j (f y)).2 - -2) / (2 / B.halfHeight)))) h6
  rw [B.isFlow.neg_apply, ← B.isFlow.map_add] at h7
  rw [h7]
  congr 1
  simp only [r]
  field_simp
  ring

/-- **The branch out of a box** from a saddle of index two goes to a sink, and there is a line from
the box to the box of this sink. -/
theorem HasLinesIn.exists_hasLineIn (hU : IsOpen U) (hl : B.HasLinesIn U) {i : Fin N} {w : ℂ}
    (hw : w ∈ rimZeros (B.turning i) (-1)) {ψ : ℝ → M.carrier → M.carrier}
    (hψ : IsFlowOf ψ B.newField) : ∃ j, B.HasLineIn U i j ∧
      Tendsto (fun t => ψ t (B.point i (B.radius * w, 2))) atTop (𝓝 (B.point j (0, -1))) := by
  obtain ⟨j, p, hp2, hp, s, hs, hsp, h⟩ := hl i w hw
  have hn : ‖(B.radius * w : ℂ)‖ ≤ B.radius := by simp [hw.1, abs_of_pos B.radius_pos]
  have hb : ((B.radius * w : ℂ), (2 : ℝ)) ∈ box B.thickness :=
    ⟨normSq_le_of_norm_le hn, by norm_num⟩
  have hpb : p ∈ box B.thickness := ⟨normSq_le_of_norm_le hp.le, by rw [hp2]; norm_num⟩
  have hs0 : 0 < s := hs.lt_of_ne fun h0 => by
    rw [← h0, B.isFlow.map_zero] at hsp
    obtain rfl : i = j := by_contra fun hne => disjoint_left.1 (B.disjoint hne)
      (B.point_mem_source i hb) (hsp ▸ B.point_mem_source j hpb)
    have h1 := congrArg Prod.snd (congrArg (B.coord i) hsp)
    rw [B.coord_point i hb, B.coord_point i hpb, hp2] at h1
    norm_num at h1
  refine ⟨j, ?_, Enters.tendsto_sink hψ ⟨hp2, normSq_le_of_norm_le hp.le, s, hs, hsp,
    fun σ hσ h1 => (h σ hσ).2 (subset_closure h1)⟩
    (.inr (mem_iUnion.2 ⟨i, _, ⟨rfl, normSq_le_of_norm_le hn⟩, rfl⟩)) hp⟩
  have h1 : Tendsto (fun r : ℝ => B.point i (r * w, 2)) (𝓝[<] B.radius)
      (𝓝 (B.point i (B.radius * w, 2))) := by
    have h2 : Continuous fun r : ℝ => ((r * w : ℂ), (2 : ℝ)) := by fun_prop
    exact ((B.continuousAt_point i hb).tendsto.comp (h2.tendsto _)).mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr, hr0, hr1⟩ := ((h1.eventually (eventually_exists_point hs0 hp2 hp hsp
    (hU.sdiff isClosed_closure) h)).and (Ioo_mem_nhdsLT B.radius_pos)).exists
  obtain ⟨q, s', hq2, hq, hs', hsq, h2⟩ := hr
  exact ⟨r * w, q, s', by simpa [hw.1, abs_of_pos hr0] using hr1, hq2, hq, hs', hsq, h2⟩

theorem core_reverse : B.reverse.core = B.core := by
  ext x
  simp only [core, mem_iUnion, mem_ofPred_eq, coord_reverse]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  simp only [level, toPlane, neg_sq]
  rfl

/-- The lines of the reversed flow are the lines run backwards. -/
theorem HasLineIn.of_reverse {i j : Fin N} (h : B.reverse.HasLineIn U i j) :
    B.HasLineIn U j i := by
  obtain ⟨v, p, s, hv, hp2, hp, hs, hsp, h⟩ := h
  simp only [point_reverse, core_reverse, hp2, neg_neg] at hsp h
  have h1 (σ : ℝ) : B.flow σ (B.point j (p.1, 2)) = B.flow (-(s - σ)) (B.point i (v, -2)) := by
    rw [← hsp]
    refine (B.isFlow.map_add σ (-s) _).symm.trans (congrArg (fun t => B.flow t _) (by ring))
  refine ⟨p.1, (v, -2), s, hp, rfl, hv, hs, ?_, fun σ hσ => ?_⟩
  · rw [h1, sub_self, neg_zero, B.isFlow.map_zero]
  · rw [h1]
    exact h _ ⟨by linarith [hσ.2], by linarith [hσ.1]⟩

end FlowBoxes

section Congr

variable {B B' : FlowBoxes M.carrier N} {U : Set M.carrier} (hf : EqOn B'.field B.field U)
  (hp : B'.point = B.point) (hc : B'.core = B.core) (hr : B'.radius = B.radius)
include hf

/-- An orbit along which another field is the same is an orbit of this field. -/
theorem FlowBoxes.flow_congr {x : M.carrier} {s : ℝ}
    (h : ∀ σ ∈ Icc 0 s, B.flow σ x ∈ U \ closure B.core) {σ : ℝ} (hσ : σ ∈ Icc 0 s) :
    B'.flow σ x = B.flow σ x :=
  (Canon.Sutured.flow_eq_of_field_eq B'.contMDiff_field B.isFlow B'.isFlow fun u hu => by
    rw [uIcc_of_le hσ.1] at hu
    exact (hf (h u ⟨hu.1, hu.2.trans hσ.2⟩).1).symm).symm

include hp hc hr

/-- Lines along which the fields are equal are lines of both flows. -/
theorem FlowBoxes.HasLineIn.congr {i j : Fin N} (h : B.HasLineIn U i j) : B'.HasLineIn U i j := by
  obtain ⟨v, p, s, hv, hp2, hpr, hs, hsp, h⟩ := h
  have h1 := fun σ hσ => flow_congr hf h (σ := σ) hσ
  refine ⟨v, p, s, hr ▸ hv, hp2, hr ▸ hpr, hs, ?_, fun σ hσ => ?_⟩
  · rw [hp, h1 s ⟨hs, le_rfl⟩, hsp]
  · rw [hp, hc, h1 σ hσ]
    exact h σ hσ

/-- The same for the orbits over the saddles. -/
theorem FlowBoxes.HasLinesIn.congr (ht : B'.turning = B.turning) (h : B.HasLinesIn U) :
    B'.HasLinesIn U := by
  intro i w hw
  obtain ⟨j, p, hp2, hpr, s, hs, hsp, h⟩ := h i w (ht ▸ hw)
  have h1 := fun σ hσ => flow_congr hf h (σ := σ) hσ
  refine ⟨j, p, hp2, hr ▸ hpr, s, hs, ?_, fun σ hσ => ?_⟩
  · rw [hp, hr, h1 s ⟨hs, le_rfl⟩, hsp]
  · rw [hp, hr, hc, h1 σ hσ]
    exact h σ hσ

end Congr

namespace TwoFlows

variable (T : TwoFlows M N)

/-- The lines of both flows are the same. -/
theorem hasLineIn_partner_iff {i j : Fin N} :
    (T.boxes.withPartner T.partner).HasLineIn T.common i j ↔ T.boxes.HasLineIn T.common i j :=
  ⟨.congr (B := T.boxes.withPartner T.partner) (B' := T.boxes) T.eqOn.symm rfl rfl rfl,
    .congr (B := T.boxes) (B' := T.boxes.withPartner T.partner) T.eqOn rfl rfl rfl⟩

/-- The orbits over the saddles are the same. -/
theorem hasLinesIn_partner : (T.boxes.withPartner T.partner).HasLinesIn T.common :=
  T.hasLines.congr (B' := T.boxes.withPartner T.partner) T.eqOn rfl rfl rfl rfl

/-- The orbits under the saddles are the same. -/
theorem hasLinesIn_partner_reverse :
    (T.boxes.withPartner T.partner).reverse.HasLinesIn T.common :=
  .congr (B := T.boxes.reverse) (B' := (T.boxes.withPartner T.partner).reverse)
    (fun _ hx => congrArg Neg.neg (T.eqOn hx)) rfl rfl rfl rfl T.hasLines_reverse

end TwoFlows

end FurtherProofs.TautFoliation.RimField

end
