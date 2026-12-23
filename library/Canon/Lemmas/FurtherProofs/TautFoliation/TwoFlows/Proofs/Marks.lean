/-
Marks on the diagrams of two flows with the same boxes.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.Proofs.Quarters
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Basin
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.ToRims
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.Sides

/-!
# Marks on the diagrams of two flows

The diagrams of two flows with the same boxes have the same short crossings.  Near these, and along
the lines from disc to disc, both flows have the same orbits.  So there are points on common orbits
which count, for both diagrams, the points of generators at the short crossings.

## Main results

* `RimField.TwoFlows.exists_lineFeet`: the feet of the lines;
* `RimField.TwoFlows.exists_marks`: the marks.
-/

noncomputable section

open Set Filter Topology
open Canon (LinearZeroFlow)
open FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

namespace FlowReading

variable {M : Canon.ClosedOrientedManifold 3} {H : LinearZeroFlow M} {D : PointedDiagram}
  (R : FlowReading H D)

/-- The pieces cut out by the lower circles are the feet of the sources. -/
theorem lower_piece_eq {p : M.carrier} (hp : p ∈ H.zeros 0) {z : D.Surface}
    (hz : z ∈ comingFrom R.collar p) :
    connectedComponentIn (⋃ i, range (D.lower i))ᶜ z = comingFrom R.collar p := by
  rw [R.iUnion_range_lower]
  exact R.isFlowCollar.connectedComponentIn_eq hp (R.isFlowCollar.isPreconnected_comingFrom hp) hz

/-- The pieces cut out by the upper circles are the feet of the sinks. -/
theorem upper_piece_eq {p : M.carrier} (hp : p ∈ H.zeros 3) {z : D.Surface}
    (hz : z ∈ goingTo R.collar p) :
    connectedComponentIn (⋃ i, range (D.upper i))ᶜ z = goingTo R.collar p := by
  have hC := R.isFlowCollar.reverse
  have hp' : p ∈ H.reverse.zeros 0 := (H.reverse_zeros (show 0 ≤ 3 by omega)).symm ▸ hp
  rw [R.iUnion_range_upper, ← lowerFeet_reverse, ← comingFrom_timeReversed]
  exact hC.connectedComponentIn_eq hp' (hC.isPreconnected_comingFrom hp')
    ((comingFrom_timeReversed (C := R.collar) p).symm ▸ hz)

end FlowReading

namespace RimField.TwoFlows

variable {M : Canon.ClosedOrientedManifold 3} {N : ℕ} (T : TwoFlows M N)

/-- **The feet of the lines** from disc to disc. -/
theorem exists_lineFeet {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] {C : X × ℝ → M.carrier} (hC : IsFlowCollar E T.first C) :
    ∃ F : Set X, F.Finite ∧ (∀ z ∈ F, (∀ t, C (z, t) ∈ T.common) ∧ z ∉ lowerFeet T.first C) ∧
      ∀ i j, T.boxes.HasLineIn T.common i j → ∃ z ∈ F,
        z ∈ comingFrom C (T.boxes.point i (0, 1)) ∧ z ∈ goingTo C (T.boxes.point j (0, -1)) := by
  have h0 : ∀ i, T.boxes.point i (0, 1) ∈ T.first.zeros 0 := fun i =>
    (T.boxes.finite_zerosOf 0).mem_toFinset.2 ⟨i, rfl⟩
  have h1 : ∀ p : {p : Fin N × Fin N // T.boxes.HasLineIn T.common p.1 p.2}, ∃ z,
      (∀ t, C (z, t) ∈ T.common) ∧ z ∈ comingFrom C (T.boxes.point p.1.1 (0, 1)) ∧
        z ∈ goingTo C (T.boxes.point p.1.2 (0, -1)) := fun p => by
    obtain ⟨x, hx, h1, h2⟩ := p.2.exists_orbit T.first.isFlow T.source_subset
    obtain ⟨⟨z, s⟩, rfl⟩ := hC.mem_range_of_tendsto (h0 _) zero_le_one
      ((T.boxes.finite_zerosOf 3).mem_toFinset.2 ⟨p.1.2, rfl⟩) (by norm_num) h1 h2
    refine ⟨z, fun t => ?_, hC.tendsto_atBot_iff.1 h1, hC.tendsto_atTop_iff.1 h2⟩
    have h3 := hx (t - s)
    rwa [hC.flow_collar, sub_add_cancel] at h3
  choose f hf using h1
  refine ⟨range f, finite_range f, ?_, fun i j h => ⟨_, ⟨⟨(i, j), h⟩, rfl⟩, (hf _).2⟩⟩
  rintro _ ⟨p, rfl⟩
  refine ⟨(hf p).1, fun ⟨q, hq, h⟩ => ?_⟩
  exact LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one hq
    (eq_of_mem_comingFrom (hf p).2.1 h ▸ h0 _)

/-- **Marks on the diagrams of two flows.**  Let one diagram read the second flow and one the first,
and let a homeomorphism of their surfaces carry the lines over an open set `W` to the same lines.
If `W` contains the regions of the basepoints with their corners and a foot of each line from disc
to disc, there are points in `W` of total multiplicity zero on periodic domains which count, for
both diagrams, the common points with the first and with the second short crossings. -/
theorem exists_marks (hM : ∀ u : C(M.carrier, Circle), Bruschlinsky.IsNull u)
    (ho : ∀ i, ∀ x ∈ (T.boxes.chart i).source,
      (Manifold.Orientation.ofOther M.orientation).PreservesAt
        (Manifold.Orientation.euclidean 3) (T.boxes.chart i) x)
    {H H' : LinearZeroFlow M} {D D' : PointedDiagram}
    (hD : D.IsDiagramOf (Manifold.Orientation.ofOther M.orientation))
    {R : FlowReading H D} {R' : FlowReading H' D'} {C : D.Surface × ℝ → M.carrier}
    {C' : D'.Surface × ℝ → M.carrier}
    (hB : FlowBoxes.ReadsBoxes T.settles_partner T.settles_partner_reverse R C)
    (hB' : FlowBoxes.ReadsBoxes T.settles T.settles_reverse R' C')
    {σ : Fin D.k ≃ Fin N}
    (hσ : ∀ m, D.w m ∈ (T.boxes.withPartner T.partner).middleFeet C (σ m) (Metric.ball 0 1))
    {σ' : Fin D'.k ≃ Fin N}
    (hσ' : ∀ m, D'.w m ∈ T.boxes.middleFeet C' (σ' m) (Metric.ball 0 1))
    (e : D.Surface ≃ₜ D'.Surface) {W : Set D.Surface} (hW : IsOpen W)
    (hcommon : ∀ p ∈ W, ∀ t, R'.collar (e p, t) = R.collar (p, t))
    (hmiddle : ∀ i, closure ((T.boxes.withPartner T.partner).middleFeet C i (Metric.ball 0 1)) ⊆ W)
    (hline : ∀ i j, T.boxes.HasLineIn T.common i j → ∃ p ∈ W,
      p ∈ comingFrom R.collar (T.boxes.point i (0, 1)) ∧
        p ∈ goingTo R.collar (T.boxes.point j (0, -1)))
    {m : ℕ} (hm : 0 < m) :
    ∃ z : Finset D.Surface,
      (∀ p ∈ z, p ∈ W ∧ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) ∧
      D.VanishesOnPeriodic z ∧
      HasHeights D z m
        ((hB.toRims σ hσ T.hasLinesIn_partner.hasLines T.hasLinesIn_partner_reverse.hasLines
          ho).state ∅)
        ((hB.toRims σ hσ T.hasLinesIn_partner.hasLines T.hasLinesIn_partner_reverse.hasLines
          ho).state Finset.univ) ∧
      HasHeights D' (z.map e.toEquiv.toEmbedding) m
        ((hB'.toRims σ' hσ' T.hasLines.hasLines T.hasLines_reverse.hasLines ho).state ∅)
        ((hB'.toRims σ' hσ' T.hasLines.hasLines T.hasLines_reverse.hasLines ho).state
          Finset.univ) := by
  set P := hB.toRims σ hσ T.hasLinesIn_partner.hasLines T.hasLinesIn_partner_reverse.hasLines ho
  set P' := hB'.toRims σ' hσ' T.hasLines.hasLines T.hasLines_reverse.hasLines ho
  have : Fintype (RimSaddle (T.boxes.withPartner T.partner).turning) :=
    Fintype.ofEquiv _ P.low.symm
  have hz : H'.zeros = H.zeros := hB'.zeros_eq.trans hB.zeros_eq.symm
  have hlow : ∀ p ∈ W, p ∈ ⋃ i, range (D.lower i) ↔ e p ∈ ⋃ i, range (D'.lower i) := fun p hp => by
    simp only [R.iUnion_range_lower, R'.iUnion_range_lower, lowerFeet, comingFrom, mem_ofPred_eq,
      hcommon p hp, hz]
  have hup : ∀ p ∈ W, p ∈ ⋃ i, range (D.upper i) ↔ e p ∈ ⋃ i, range (D'.upper i) := fun p hp => by
    simp only [R.iUnion_range_upper, R'.iUnion_range_upper, upperFeet, goingTo, mem_ofPred_eq,
      hcommon p hp, hz]
  have h0 : ∀ i, T.boxes.point i (0, 1) ∈ H.zeros 0 := fun i => by
    rw [hB.zeros_eq]
    exact (T.boxes.finite_zerosOf 0).mem_toFinset.2 ⟨i, rfl⟩
  have h3 : ∀ i, T.boxes.point i (0, -1) ∈ H.zeros 3 := fun i => by
    rw [hB.zeros_eq]
    exact (T.boxes.finite_zerosOf 3).mem_toFinset.2 ⟨i, rfl⟩
  have hbase : ∀ m, D.w m ∈ comingFrom R.collar (T.boxes.point (σ m) (0, 1)) ∧
      D.w m ∈ goingTo R.collar (T.boxes.point (σ m) (0, -1)) := fun m => by
    have h1 := (hB.eventually_eq _ _ (subset_closure (hσ m))).self_of_nhds
    have h2 := FlowBoxes.mem_comingFrom_of_middle hB.isFlowCollar (hσ m)
    simp only [comingFrom, goingTo, mem_ofPred_eq, h1] at h2 ⊢
    exact h2
  -- the short crossings
  have hpoint : ∀ b (l : RimSaddle T.boxes.turning), ∃ t, C (P.point b l, t) =
      T.boxes.point l.1 (shortOrbit (T.boxes.isTurning l.1) b l.2 0, 0) ∧
      P.point b l ∈ closure ((T.boxes.withPartner T.partner).middleFeet C l.1 (Metric.ball 0 1)) ∧
      e (P.point b l) = P'.point b l := fun b l => by
    obtain ⟨z, hz, t, ht⟩ := FlowBoxes.exists_foot_rim _ _ hB.isFlowCollar
      (isRimOrbit_shortOrbit (T.boxes.isTurning l.1) b l.2)
    have h1 := (hB.eventually_eq _ z hz).self_of_nhds t
    have h2 : P.point b l = z := (congrArg R.foot (h1.trans ht)).symm.trans (R.foot_collar _)
    rw [h2]
    refine ⟨t, ht, hz, ?_⟩
    exact (R'.foot_collar (e z, t)).symm.trans
      (congrArg R'.foot ((hcommon z (hmiddle _ hz) t).trans (h1.trans ht)))
  refine exists_marks_of_rims hD hM (R := P) P' e hW (fun p hp h => ?_) (fun b l => ?_)
    (r := fun m n => T.boxes.HasLineIn T.common (σ m) (σ n)) (fun i j h => ?_) (fun i j h => ?_)
    (fun b l => ?_) hm
  · exact fun h1 => h (h1.imp (hlow p hp).2 (hup p hp).2)
  · obtain ⟨t, ht, hcl, he⟩ := hpoint b l
    have hWe := hW.eventually_mem (hmiddle _ hcl)
    refine hWe.and (P.eventually_mem_quarter P' he ?_)
    filter_upwards [hWe] with p hp
    refine ⟨hlow p hp, hup p hp, fun h => ?_⟩
    rw [hB.baseRegion_eq (hσ _)] at h
    rw [hB'.baseRegion_eq (hσ' _)]
    change p ∈ (T.boxes.withPartner T.partner).middleFeet C (σ (σ.symm l.1)) (Metric.ball 0 1) at h
    change e p ∈ T.boxes.middleFeet C' (σ' (σ'.symm l.1)) (Metric.ball 0 1)
    rw [Equiv.apply_symm_apply] at h ⊢
    have h1 := (hB.eventually_eq _ p (subset_closure h)).self_of_nhds
    obtain ⟨s, w, hw, hs⟩ := h
    obtain ⟨⟨z, r⟩, hr⟩ : T.boxes.point l.1 (w, 0) ∈ range C' := hB'.isFlowCollar.range_eq ▸
      FlowBoxes.notMem_graphs_of_middle _ _ l.1 (mem_ball_zero_iff.1 hw)
    have hz : z ∈ T.boxes.middleFeet C' l.1 (Metric.ball 0 1) := ⟨r, w, hw, hr⟩
    have h2 := (hB'.eventually_eq _ z (subset_closure hz)).self_of_nhds r
    have h3 := R'.isFlowCollar.injective
      ((h2.trans hr).trans ((hcommon p hp s).trans ((h1 s).trans hs)).symm)
    exact (show z = e p from congrArg Prod.fst h3) ▸ hz
  · have h1 := (T.reflTransGen _ _ h).lift σ.symm (p := fun m n => T.boxes.HasLineIn T.common
      (σ m) (σ n)) fun a b h => by simpa [Function.onFun] using h
    simpa [Function.onFun] using h1
  · obtain ⟨p, hp, h1, h2⟩ := hline _ _ h
    refine ⟨p, hp, ?_, ?_⟩
    · exact (R.lower_piece_eq (h0 _) (hbase i).1).symm ▸ h1
    · exact (R.upper_piece_eq (h3 _) (hbase j).2).symm ▸ h2
  · obtain ⟨t, ht, hcl, -⟩ := hpoint b l
    have hu := isRimOrbit_shortOrbit (T.boxes.isTurning l.1) b l.2
    obtain ⟨i, hi, hi1, hi2⟩ := FlowBoxes.exists_lower_sides
      (B := T.boxes.withPartner T.partner) (ho l.1) hB.isFlowCollar T.isOpen_common hu ht
      T.hasLinesIn_partner_reverse
    obtain ⟨j, hj, hj1, hj2⟩ := FlowBoxes.exists_upper_sides
      (B := T.boxes.withPartner T.partner) (ho l.1) hB.isFlowCollar T.isOpen_common hu ht
      T.hasLinesIn_partner
    have hev := hB.eventually_eq _ _ hcl
    have hd : σ (P.disc l) = l.1 := σ.apply_symm_apply l.1
    refine ⟨σ.symm i, σ.symm j, ?_, ?_, ?_⟩
    · simpa [hd] using T.hasLineIn_partner_iff.1 hi
    · simpa [hd] using T.hasLineIn_partner_iff.1 hj
    have hpl : ∀ m, connectedComponentIn (⋃ i, range (D.lower i))ᶜ (D.w m) =
        comingFrom R.collar (T.boxes.point (σ m) (0, 1)) := fun m =>
      R.lower_piece_eq (h0 _) (hbase m).1
    have hpu : ∀ m, connectedComponentIn (⋃ i, range (D.upper i))ᶜ (D.w m) =
        goingTo R.collar (T.boxes.point (σ m) (0, -1)) := fun m =>
      R.upper_piece_eq (h3 _) (hbase m).2
    have hcl : ∀ {x : D.Surface}, (∀ t, R.collar (x, t) = C (x, t)) → ∀ q,
        (x ∈ comingFrom R.collar q ↔ x ∈ comingFrom C q) ∧
          (x ∈ goingTo R.collar q ↔ x ∈ goingTo C q) := fun hx q => by
      simp only [comingFrom, goingTo, mem_ofPred_eq, hx, and_self]
    refine Eventually.and ?_ ?_
    · refine Rims.eventually_mem_piece (P.isStraightening b l) Complex.imCLM
        (A := ⋃ i, range (D.lower i)) (P.mem_lower_iff b l) (a := D.w (P.disc l))
        (fun x hx h => P.mem_lower_piece b l hx h) ?_ ?_
      · filter_upwards [hi1, hev] with x hx hxR
        rwa [hpl, hpl, hd, σ.apply_symm_apply, hB.mem_lower_iff hxR, (hcl hxR _).1, (hcl hxR _).1]
      · refine (hi2.and_eventually hev).mono fun x ⟨hx, hxR⟩ => ?_
        rwa [hpl, σ.apply_symm_apply, (hcl hxR _).1]
    · have hs : side b ≠ 0 := by cases b <;> simp [side]
      have h1 := Rims.eventually_mem_piece (P.isStraightening b l) (-side b • Complex.reCLM)
        (A := ⋃ i, range (D.upper i)) (a := D.w (P.disc l)) (c := D.w (σ.symm j))
        (fun x hx => (P.mem_upper_iff b l x hx).trans (by simp [hs]))
        (fun x hx h => P.mem_upper_piece b l hx (by simpa using h)) ?_ ?_
      · filter_upwards [h1] with x hx h
        exact hx (by simpa using h)
      · filter_upwards [hj1, hev] with x hx hxR
        rwa [hpu, hpu, hd, σ.apply_symm_apply, hB.mem_upper_iff hxR, (hcl hxR _).2, (hcl hxR _).2]
      · refine (hj2.and_eventually hev).mono fun x ⟨hx, hxR⟩ => ?_
        rwa [hpu, σ.apply_symm_apply, (hcl hxR _).2]

end RimField.TwoFlows

end FurtherProofs.TautFoliation

end
