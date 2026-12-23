/-
The graphs of two flows with the same boxes lie where the flows are equal.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.MiddleForced
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.Basic

/-!
# The graphs of two flows with the same boxes

The branches of the saddles on the rims run inside the boxes and along orbits from disc to disc.  So
the graphs of two changed flows lie where the flows are equal.  An orbit from disc to disc on which
they are equal is part of a common orbit of the changed flows from a source to a sink.

## Main results

* `RimField.TwoFlows.lowGraph_subset`, `RimField.TwoFlows.highGraph_subset`: the graphs.
* `RimField.FlowBoxes.HasLineIn.exists_orbit`: the common orbits.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

variable {M : ClosedOrientedManifold 3} {N : ℕ}

namespace FlowBoxes

variable {B : FlowBoxes M.carrier N}

theorem normSq_le_of_norm_le {v : ℂ} (hv : ‖v‖ ≤ B.radius) : normSq v ≤ 1 + 2 * B.thickness := by
  rw [normSq_eq_norm_sq]
  nlinarith [B.isThreshold.sq_lt, norm_nonneg v, B.radius_pos]

variable {ψ : ℝ → M.carrier → M.carrier} (hψ : IsFlowOf ψ B.newField) {U : Set M.carrier}
  (hU : ∀ i, (B.chart i).source ⊆ U)
include hψ hU

/-- An orbit that comes through `U` to a box, within the threshold radius, stays in `U`. -/
theorem forall_mem_of_enters {x : M.carrier} {s : ℝ} (hs : 0 ≤ s) {j : Fin N} {p : ℂ × ℝ}
    (hx : B.flow s x = B.point j p) (hp2 : p.2 = -2) (hp : ‖p.1‖ ≤ B.radius)
    (h : ∀ σ ∈ Icc 0 s, B.flow σ x ∈ U \ B.core) {t : ℝ} (ht : 0 ≤ t) : ψ t x ∈ U := by
  have heq : ∀ t ∈ Icc 0 s, ψ t x = B.flow t x := fun t ht =>
    (Canon.Sutured.flow_eq_of_field_eq B.contMDiff_newField B.isFlow hψ fun u hu => by
      rw [uIcc_of_le ht.1] at hu
      exact (B.newField_eq_of_notMem_core (h u ⟨hu.1, hu.2.trans ht.2⟩).2).symm).symm
  rcases le_total t s with hts | hts
  · exact heq t ⟨ht, hts⟩ ▸ (h t ⟨ht, hts⟩).1
  obtain ⟨Θ, -, hΘ0, hΘ, -⟩ := exists_flow B.thickness_pos (2 / B.halfHeight)
    (B.isTurning j).contDiff
  have hγ : ∀ τ, HasDerivAt (fun σ => Θ σ p)
      (spaceField B.thickness (2 / B.halfHeight) (B.turning j) (Θ τ p)) τ := fun τ => hΘ τ p
  obtain ⟨z, hz⟩ : ∃ z, Tendsto (fun σ => Θ σ p) atTop (𝓝 z) := by
    rcases hp.lt_or_eq with hp | hp
    · exact ⟨_, B.isThreshold.tendsto_sink (B.isTurning j) hγ (a := 0) (by rwa [hΘ0])
        (by rwa [hΘ0])⟩
    · obtain ⟨w, -, -, hw⟩ := B.isThreshold.tendsto_rim (B.isTurning j) hγ (a := 0)
        (by rwa [hΘ0]) (by rwa [hΘ0])
      exact ⟨_, hw⟩
  have hpb : Θ 0 p ∈ box B.thickness := by
    rw [hΘ0]
    exact ⟨normSq_le_of_norm_le hp, by rw [hp2]; norm_num⟩
  have hb : ∀ τ, 0 ≤ τ → Θ τ p ∈ box B.thickness := fun τ hτ =>
    mem_box_of_tendsto B.thickness_pos B.thickness_le_one B.speed_pos (B.isTurning j).contDiff hγ
      hz hpb hτ
  have h1 := B.flow_point hψ j hγ (sub_nonneg.2 hts) fun τ hτ => hb τ hτ.1
  rw [sub_zero, hΘ0, ← hx, ← heq s ⟨hs, le_rfl⟩, ← hψ.map_add, sub_add_cancel] at h1
  exact h1 ▸ hU j (B.point_mem_source j (hb _ (sub_nonneg.2 hts)))

/-- An orbit that leaves a box within the threshold radius was in `U` before. -/
theorem forall_mem_of_top (i : Fin N) {v : ℂ} (hv : ‖v‖ ≤ B.radius) {t : ℝ} (ht : t ≤ 0) :
    ψ t (B.point i (v, 2)) ∈ U := by
  have hn : B.reverse.newField = fun y => -B.newField y := funext B.newField_reverse
  have hx : B.reverse.point i (v, -2) = B.point i (v, 2) := by rw [B.point_reverse, neg_neg]
  have hvn := normSq_le_of_norm_le hv
  have h := forall_mem_of_enters (B := B.reverse) (hn ▸ hψ.reverse) hU (x := B.point i (v, 2))
    le_rfl (j := i) (p := (v, -2)) ((B.reverse.isFlow.map_zero _).trans hx.symm) rfl hv
    (fun σ hσ => ?_) (neg_nonneg.2 ht)
  · rwa [neg_neg] at h
  · rw [le_antisymm hσ.2 hσ.1, B.reverse.isFlow.map_zero]
    exact ⟨hU i (B.point_mem_source i ⟨hvn, by norm_num⟩), (B.reverse.eventually_notMem_core
      (.inr (mem_iUnion.2 ⟨i, _, ⟨.inr rfl, hvn⟩, hx⟩))).self_of_nhds⟩

/-- **The branches of the saddles of index two** lie in `U` when the lines over them do. -/
theorem forall_mem_of_tendsto_atBot (hl : B.HasLinesIn U) {i : Fin N} {w : ℂ}
    (hw : w ∈ rimZeros (B.turning i) (-1)) {x : M.carrier}
    (h : Tendsto (fun t => ψ t x) atBot (𝓝 (B.point i (w, 0)))) (t : ℝ) : ψ t x ∈ U := by
  by_cases hx : x = B.point i (w, 0)
  · rw [hx, hψ.eq_self_of_field_eq_zero B.contMDiff_newField
      (B.isLinearZero (k := 2) (mem_iUnion.2 ⟨i, w, hw, rfl⟩)).field_eq_zero]
    exact hU i (B.point_mem_source i (B.mem_box_rim hw.1))
  obtain ⟨h1, -⟩ | ⟨T, hT⟩ := flow_eq_or hψ hw hx h
  · obtain ⟨p, hp, -, h2⟩ := h1 t
    exact h2 ▸ hU i (B.point_mem_source i hp)
  rw [← sub_add_cancel t T, hψ.map_add, hT]
  rcases le_total (t - T) 0 with ht | ht
  · exact forall_mem_of_top hψ hU i (by simp [hw.1, abs_of_pos B.radius_pos]) ht
  · obtain ⟨j, p, hp2, hp, s, hs, hsp, h3⟩ := hl i w hw
    exact forall_mem_of_enters hψ hU hs hsp hp2 hp.le
      (fun σ hσ => ⟨(h3 σ hσ).1, fun h => (h3 σ hσ).2 (subset_closure h)⟩) ht

omit hU in
/-- An orbit that leaves a box near its axis comes from the source. -/
theorem tendsto_source (i : Fin N) {v : ℂ} (hv : ‖v‖ < B.radius) :
    Tendsto (fun t => ψ t (B.point i (v, 2))) atBot (𝓝 (B.point i (0, 1))) := by
  have hn : B.reverse.newField = fun y => -B.newField y := funext B.newField_reverse
  obtain ⟨Θ, -, hΘ0, hΘ, -⟩ := exists_flow B.thickness_pos (2 / B.halfHeight)
    (B.reverse.isTurning i).contDiff
  have h1 := B.isThreshold.tendsto_sink (B.reverse.isTurning i) (fun τ => hΘ τ (v, -2)) (a := 0)
    (by rw [hΘ0]) (by rwa [hΘ0])
  have h2 := B.reverse.tendsto_point (hn ▸ hψ.reverse) i (γ := fun τ => Θ τ (v, -2))
    (fun τ => hΘ τ _) (by
      rw [hΘ0]
      exact ⟨normSq_le_of_norm_le hv.le, by norm_num⟩) h1
  rw [hΘ0, B.point_reverse, B.point_reverse] at h2
  simp only [neg_neg] at h2
  exact (h2.comp tendsto_neg_atBot_atTop).congr fun t => by simp

/-- **Common orbits**: a line from disc to disc is part of an orbit from a source to a sink. -/
theorem HasLineIn.exists_orbit {i j : Fin N} (h : B.HasLineIn U i j) : ∃ x, (∀ t, ψ t x ∈ U) ∧
    Tendsto (fun t => ψ t x) atBot (𝓝 (B.point i (0, 1))) ∧
      Tendsto (fun t => ψ t x) atTop (𝓝 (B.point j (0, -1))) := by
  obtain ⟨v, p, s, hv, hp2, hp, hs, hsp, h1⟩ := h
  have h2 : ∀ σ ∈ Icc 0 s, B.flow σ (B.point i (v, 2)) ∈ U \ B.core := fun σ hσ =>
    ⟨(h1 σ hσ).1, fun h => (h1 σ hσ).2 (subset_closure h)⟩
  refine ⟨B.point i (v, 2), fun t => ?_, tendsto_source hψ i hv, Enters.tendsto_sink hψ
    ⟨hp2, normSq_le_of_norm_le hp.le, s, hs, hsp, fun σ hσ => (h2 σ hσ).2⟩
    (.inr (mem_iUnion.2 ⟨i, _, ⟨rfl, normSq_le_of_norm_le hv.le⟩, rfl⟩)) hp⟩
  rcases le_total t 0 with ht | ht
  exacts [forall_mem_of_top hψ hU i hv.le ht, forall_mem_of_enters hψ hU hs hsp hp2 hp.le h2 ht]

omit hψ hU

/-- Lines in a set are lines. -/
theorem HasLinesIn.hasLines {U : Set M.carrier} (h : B.HasLinesIn U) : B.HasLines := by
  intro i w hw
  obtain ⟨j, p, hp2, hp, s, hs, hsp, h1⟩ := h i w hw
  exact ⟨j, p, ⟨hp2, normSq_le_of_norm_le hp.le, s, hs, hsp, fun σ hσ h =>
    (h1 σ hσ).2 (subset_closure h)⟩, hp⟩

end FlowBoxes

namespace TwoFlows

variable (T : TwoFlows M N)

/-- The changed fields are equal where the old ones are. -/
theorem eqOn_field : EqOn T.second.field T.first.field T.common := fun x hx => by
  change T.partner.field x + _ = T.boxes.field x + _
  rw [T.eqOn hx]
  rfl

/-- The upper graph lies where the flows are equal. -/
theorem highGraph_subset : T.first.highGraph ⊆ T.common := by
  rintro x (hx | ⟨q, hq, h⟩)
  · obtain ⟨i, rfl⟩ := (T.boxes.finite_zerosOf 3).mem_toFinset.1 hx
    exact T.source_subset i (T.boxes.point_mem_source i (T.boxes.mem_box_axis (by norm_num)))
  · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 ((T.boxes.finite_zerosOf 2).mem_toFinset.1 hq)
    simpa [T.first.isFlow.map_zero] using FlowBoxes.forall_mem_of_tendsto_atBot T.first.isFlow
      T.source_subset T.hasLines hw h 0

/-- The lower graph lies where the flows are equal. -/
theorem lowGraph_subset : T.first.lowGraph ⊆ T.common := by
  have hn : T.boxes.reverse.newField = fun y => -T.boxes.newField y :=
    funext T.boxes.newField_reverse
  rintro x (hx | ⟨q, hq, h⟩)
  · obtain ⟨i, rfl⟩ := (T.boxes.finite_zerosOf 0).mem_toFinset.1 hx
    exact T.source_subset i (T.boxes.point_mem_source i (T.boxes.mem_box_axis (by norm_num)))
  · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 ((T.boxes.finite_zerosOf 1).mem_toFinset.1 hq)
    have hw' : w ∈ rimZeros (T.boxes.reverse.turning i) (-1) := by
      rw [show T.boxes.reverse.turning i = fun z => -T.boxes.turning i z from rfl, rimZeros_neg,
        neg_neg]
      exact hw
    have h1 := FlowBoxes.forall_mem_of_tendsto_atBot (B := T.boxes.reverse)
      (ψ := fun t => T.first.flow (-t)) (hn ▸ T.first.isFlow.reverse) T.source_subset
      T.hasLines_reverse hw' (x := x) (by
        rw [FlowBoxes.point_reverse, neg_zero]
        exact h.comp tendsto_neg_atBot_atTop) 0
    simpa [T.first.isFlow.map_zero] using h1

/-- The branches of the saddles of the first flow end at sources and at sinks. -/
theorem hasBranchesToExtrema_first : T.first.HasBranchesToExtrema :=
  FlowBoxes.hasBranchesToExtrema T.settles T.settles_reverse T.hasLines.hasLines
    T.hasLines_reverse.hasLines

end TwoFlows

end FurtherProofs.TautFoliation.RimField

end
