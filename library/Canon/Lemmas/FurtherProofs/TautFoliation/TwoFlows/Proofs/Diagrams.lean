/-
The diagrams of two flows with the same boxes.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.NearlySymmetric
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.CommonOrbits
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Pair
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.ToRims
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.Graphs
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.LateChange

/-!
# The diagrams of two flows with the same boxes

Two flows with the same boxes share the surface between their graphs, and on it the regions under
the middle discs.  Late changes off these regions make the discs of the saddles transverse, and give
diagrams of both flows which read the boxes.

## Main results

* `RimField.TwoFlows.eq_of_mem_closure`, `RimField.TwoFlows.middleFeet_eq`: the common regions;
* `RimField.TwoFlows.exists_diagrams`: the diagrams.
-/

noncomputable section

open Set Filter Topology
open Canon Canon.MorseDynamics
open FloerAnalysis FloerAnalysis.Diag HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

variable {M : ClosedOrientedManifold 3} {N : ℕ}

namespace FlowBoxes

variable {B : FlowBoxes M.carrier N} {h : B.Settles} {h' : B.reverse.Settles}
  {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
  {C : X × ℝ → M.carrier}

/-- Orbits through the middle discs, one for each box, are a base system. -/
theorem isBaseSystem_of_middle (hC : IsFlowCollar E (toLinearZeroFlow h h') C) {w : Fin N → X}
    (hw : ∀ i, w i ∈ B.middleFeet C i (Metric.ball 0 1)) :
    IsBaseSystem (toLinearZeroFlow h h') C w := by
  have h1 := fun i => mem_comingFrom_of_middle hC (hw i)
  have hz0 : ∀ i, B.point i (0, 1) ∈ (toLinearZeroFlow h h').zeros 0 := fun i =>
    (B.finite_zerosOf 0).mem_toFinset.2 ⟨i, rfl⟩
  have hz3 : ∀ i, B.point i (0, -1) ∈ (toLinearZeroFlow h h').zeros 3 := fun i =>
    (B.finite_zerosOf 3).mem_toFinset.2 ⟨i, rfl⟩
  have hinj : ∀ {s : ℝ}, s ∈ Icc (-1) 1 → ∀ {i j}, B.point i (0, s) = B.point j (0, s) → i = j :=
    fun {s} hs {i j} hij => eq_of_point_mem_unitBall (B := B) (i := j) (j := i)
      (B.mem_box_axis ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      ⟨(0, s), by simpa [level, toPlane] using abs_le.2 hs, hij.symm⟩
  refine ⟨fun m => ⟨_, hz0 m, (h1 m).1⟩, fun m => ⟨_, hz3 m, (h1 m).2⟩, fun p hp => ?_,
    fun p hp => ?_⟩
  · obtain ⟨i, rfl⟩ := (B.finite_zerosOf 0).mem_toFinset.1 hp
    exact ⟨i, (h1 i).1, fun j hj => hinj (by norm_num) (tendsto_nhds_unique (h1 j).1 hj)⟩
  · obtain ⟨i, rfl⟩ := (B.finite_zerosOf 3).mem_toFinset.1 hp
    exact ⟨i, (h1 i).2, fun j hj => hinj (by norm_num) (tendsto_nhds_unique (h1 j).2 hj)⟩

section Pull

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {C C' : X × ℝ → M.carrier} {H : LinearZeroFlow M} {D : PointedDiagram}

/-- A diagram reads the boxes if its lines near the regions under the middle discs are those of the
changed flow. -/
theorem readsBoxes_pull {R : FlowReading H D} (hz : H.zeros = (toLinearZeroFlow h h').zeros)
    (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) (toLinearZeroFlow h h') C)
    (Φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (hR : ∀ z t, R.collar (z, t) = C' (Φ z, t))
    (heq : ∀ i, ∀ z ∈ closure (B.middleFeet C i (Metric.ball 0 1)),
      ∀ᶠ y in 𝓝 z, ∀ t, C' (y, t) = C (y, t)) :
    ReadsBoxes h h' R (IsSmoothDiagram.pullCollar Φ C) where
  zeros_eq := hz
  isFlowCollar := hC.pull Φ
  eventually_eq i z hz := by
    have h1 := Φ.toHomeomorph.preimage_closure (B.middleFeet C i (Metric.ball 0 1))
    filter_upwards [Φ.continuous.continuousAt.eventually (heq i (Φ z) (h1.superset hz))] with y hy
    exact fun t => (hR y t).trans (hy t)

end Pull

end FlowBoxes

namespace TwoFlows

variable (T : TwoFlows M N)

section Common

variable {T} {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {C₁ C₂ : X × ℝ → M.carrier} (hC₁ : IsFlowCollar E T.first C₁)
  (hC₂ : IsFlowCollar E T.second C₂) (h0 : ∀ z, C₁ (z, 0) = C₂ (z, 0))
include hC₁ hC₂ h0

/-- The lines through the middle discs and near them are common. -/
theorem eq_of_mem_closure {i : Fin N} {z : X}
    (hz : z ∈ closure (T.boxes.middleFeet C₁ i (Metric.ball 0 1))) (t : ℝ) :
    C₂ (z, t) = C₁ (z, t) := by
  refine hC₁.eq_of_forall_mem hC₂ T.eqOn_field (h0 z).symm (fun t => ?_) t
  obtain ⟨p, hp, h1⟩ := FlowBoxes.mem_unitBall_of_mem_closure hC₁ hz t
  exact h1 ▸ T.source_subset i (T.boxes.point_mem_source i (FlowBoxes.mem_box_of_level_le_one hp))

/-- The regions under the middle discs are the same for both flows. -/
theorem middleFeet_eq (i : Fin N) :
    (T.boxes.withPartner T.partner).middleFeet C₂ i (Metric.ball 0 1) =
      T.boxes.middleFeet C₁ i (Metric.ball 0 1) := by
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨t, w, hw, h1⟩
    refine ⟨t, w, hw, ?_⟩
    rw [← hC₂.eq_of_forall_mem hC₁ (U := T.common) (fun x hx => (T.eqOn_field hx).symm) (h0 z)
      (fun t => ?_) t] at h1
    · exact h1
    obtain ⟨p, hp, h2⟩ := FlowBoxes.mem_unitBall_of_mem_closure hC₂
      (subset_closure ⟨_, w, hw, h1⟩) t
    exact h2 ▸ T.source_subset i (T.boxes.point_mem_source i
      (FlowBoxes.mem_box_of_level_le_one hp))
  · rintro z hz
    obtain ⟨t, w, hw, h1⟩ := id hz
    exact ⟨t, w, hw, (eq_of_mem_closure hC₁ hC₂ h0 (subset_closure hz) t).trans h1⟩

end Common

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {C₁ C₂ C₁' C₂' : X × ℝ → M.carrier} {H₁ H₂ : LinearZeroFlow M} {P₁ P₂ : Set X}
  (hC₁ : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) T.first C₁)
  (hC₂ : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) T.second C₂)
  (h₁ : IsLateChange T.first C₁ H₁ C₁' P₁) (h₂ : IsLateChange T.second C₂ H₂ C₂' P₂)
include hC₁ hC₂ h₁ h₂

/-- After late changes the two flows are still equal near their graphs. -/
theorem exists_eqOn_of_isLateChange : ∃ U, IsOpen U ∧ H₂.lowGraph ⊆ U ∧ H₂.highGraph ⊆ U ∧
    EqOn H₁.field H₂.field U := by
  obtain ⟨L₁, hL₁, hLC₁, hf₁⟩ := h₁.eqOn
  obtain ⟨L₂, hL₂, hLC₂, hf₂⟩ := h₂.eqOn
  have hl := lowGraph_eq_of_eqOn T.zeros_eq T.isOpen_common T.lowGraph_subset T.eqOn_field
  have hh := highGraph_eq_of_eqOn T.zeros_eq T.isOpen_common T.highGraph_subset T.eqOn_field
  have hU₂ : IsOpen L₂ᶜ := hL₂.isClosed.isOpen_compl
  have h2 : ∀ x ∈ L₂, x ∉ T.second.lowGraph ∧ x ∉ T.second.highGraph := fun x hx =>
    hC₂.mem_range_iff.1 (hLC₂ hx)
  have h1 : ∀ x ∈ L₁, x ∉ T.first.lowGraph ∧ x ∉ T.first.highGraph := fun x hx =>
    hC₁.mem_range_iff.1 (hLC₁ hx)
  have hl₂ := lowGraph_eq_of_eqOn h₂.zeros_eq hU₂ (fun x hx h => (h2 x h).1 hx) hf₂
  have hh₂ := highGraph_eq_of_eqOn h₂.zeros_eq hU₂ (fun x hx h => (h2 x h).2 hx) hf₂
  refine ⟨T.common ∩ L₁ᶜ ∩ L₂ᶜ, (T.isOpen_common.inter hL₁.isClosed.isOpen_compl).inter hU₂,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hl₂] at hx
    exact ⟨⟨T.lowGraph_subset (hl ▸ hx), fun h => (h1 x h).1 (hl ▸ hx)⟩, fun h => (h2 x h).1 hx⟩
  · rw [hh₂] at hx
    exact ⟨⟨T.highGraph_subset (hh ▸ hx), fun h => (h1 x h).2 (hh ▸ hx)⟩, fun h => (h2 x h).2 hx⟩
  · exact (hf₁ hx.1.2).trans ((T.eqOn_field hx.1.1).symm.trans (hf₂ hx.2).symm)

/-- **The diagrams of two flows with the same boxes.**  After late changes that keep the lines near
the regions under the middle discs, the flows have diagrams on one Riemann surface which read the
boxes.  The lines over an open set `W` are the same for both, and the diagrams are isotopic off
finite subsets of `W`. -/
theorem exists_diagrams [ConnectedSpace M.carrier] [IsManifold (𝓡 2) ∞ X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] (h0 : ∀ z, ∀ t ≤ 0, C₁ (z, t) = C₂ (z, t))
    (hP₁ : ∀ i, closure (T.boxes.middleFeet C₁ i (Metric.ball 0 1)) ⊆ P₁)
    (hP₂ : ∀ i, closure (T.boxes.middleFeet C₁ i (Metric.ball 0 1)) ⊆ P₂) :
    ∃ (D D' : PointedDiagram) (R : FlowReading H₂ D) (R' : FlowReading H₁ D')
      (Φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (Φ' : D'.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X)
      (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface) (σ : Fin D.k ≃ Fin N) (σ' : Fin D'.k ≃ Fin N)
      (W : Set D.Surface),
      D.IsDiagramOf (Manifold.Orientation.ofOther M.orientation) ∧
      D'.IsDiagramOf (Manifold.Orientation.ofOther M.orientation) ∧
      FlowBoxes.ReadsBoxes T.settles_partner T.settles_partner_reverse R
        (IsSmoothDiagram.pullCollar Φ C₂) ∧
      FlowBoxes.ReadsBoxes T.settles T.settles_reverse R' (IsSmoothDiagram.pullCollar Φ' C₁) ∧
      (∀ m, D.w m ∈ (T.boxes.withPartner T.partner).middleFeet (IsSmoothDiagram.pullCollar Φ C₂)
        (σ m) (Metric.ball 0 1)) ∧
      (∀ m, D'.w m ∈ T.boxes.middleFeet (IsSmoothDiagram.pullCollar Φ' C₁) (σ' m)
        (Metric.ball 0 1)) ∧
      (∀ p t, R.collar (p, t) = C₂' (Φ p, t)) ∧ (∀ p t, R'.collar (p, t) = C₁' (Φ' p, t)) ∧
      IsOpen W ∧ (∀ p ∈ W, ∀ t, R'.collar (e p, t) = R.collar (p, t)) ∧
      (∀ i, closure ((T.boxes.withPartner T.partner).middleFeet (IsSmoothDiagram.pullCollar Φ C₂) i
        (Metric.ball 0 1)) ⊆ W) ∧
      (∀ p, Φ p ∈ P₁ ∩ P₂ → (∀ t, C₁ (Φ p, t) ∈ T.common) → p ∈ W) ∧
      ∀ Z : Set D.Surface, Z.Finite →
        (∀ p ∈ Z, p ∈ W ∧ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) →
        D.IsIsotopic Z D' (e '' Z) := by
  have h00 : ∀ z, C₁ (z, 0) = C₂ (z, 0) := fun z => h0 z 0 le_rfl
  obtain ⟨U, hU, hl, hh, hf⟩ := T.exists_eqOn_of_isLateChange hC₁ hC₂ h₁ h₂
  have hz : H₁.zeros = H₂.zeros := h₁.zeros_eq.trans (T.zeros_eq.symm.trans h₂.zeros_eq.symm)
  -- the lines that are not changed
  let V : Set X := interior {z | ∀ t, C₁' (z, t) = C₁ (z, t)} ∩
    interior {z | ∀ t, C₂' (z, t) = C₂ (z, t)} ∩ {z | ∀ t, C₁ (z, t) ∈ T.common}
  have hV : IsOpen V := (isOpen_interior.inter isOpen_interior).inter
    (hC₁.isOpen_setOf_forall_mem T.hasBranchesToExtrema_first T.isOpen_common T.lowGraph_subset
      T.highGraph_subset)
  have hVP : ∀ z ∈ P₁ ∩ P₂, (∀ t, C₁ (z, t) ∈ T.common) → z ∈ V := fun z hz ht =>
    ⟨⟨mem_interior_iff_mem_nhds.2 (eventually_nhdsSet_iff_forall.1 h₁.eventually_eq z hz.1),
      mem_interior_iff_mem_nhds.2 (eventually_nhdsSet_iff_forall.1 h₂.eventually_eq z hz.2)⟩, ht⟩
  have hVeq : ∀ z ∈ V, ∀ t, C₁' (z, t) = C₂' (z, t) := fun z hz t => by
    rw [interior_subset hz.1.1 t, interior_subset hz.1.2 t]
    exact (hC₁.eq_of_forall_mem hC₂ T.eqOn_field (h00 z).symm hz.2 t).symm
  have hmid : ∀ i, closure (T.boxes.middleFeet C₁ i (Metric.ball 0 1)) ⊆ V := fun i z hz =>
    hVP z ⟨hP₁ i hz, hP₂ i hz⟩ fun t => by
      obtain ⟨p, hp, h1⟩ := FlowBoxes.mem_unitBall_of_mem_closure hC₁ hz t
      exact h1 ▸ T.source_subset i (T.boxes.point_mem_source i
        (FlowBoxes.mem_box_of_level_le_one hp))
  -- the feet of the axes
  have hw : ∀ i, ∃ z, z ∈ T.boxes.middleFeet C₁ i (Metric.ball 0 1) := fun i => by
    obtain ⟨⟨z, t⟩, hz⟩ : T.boxes.point i (0, 0) ∈ range C₁ := hC₁.range_eq ▸
      FlowBoxes.notMem_graphs_of_middle T.settles T.settles_reverse i (by simp)
    exact ⟨z, t, 0, by simp, hz⟩
  choose w hw using hw
  have hw₂ : ∀ i, w i ∈ (T.boxes.withPartner T.partner).middleFeet C₂ i (Metric.ball 0 1) :=
    fun i => (middleFeet_eq hC₁ hC₂ h00 i).symm ▸ hw i
  have hwV : ∀ i, w i ∈ V := fun i => hmid i (subset_closure (hw i))
  have hbase : IsBaseSystem H₂ C₂' w := (FlowBoxes.isBaseSystem_of_middle hC₂ hw₂).congr h₂.zeros_eq
    fun i => interior_subset (hwV i).1.2
  have hne : (H₂.zeros 1).Nonempty := by
    rw [h₂.zeros_eq]
    obtain ⟨z⟩ := (inferInstance : Nonempty X)
    obtain ⟨p, hp | hp, -⟩ := hC₁.exists_mem_comingFrom z
    · obtain ⟨i, -⟩ := (T.boxes.finite_zerosOf 0).mem_toFinset.1 hp
      obtain ⟨v, hv⟩ := (T.boxes.isTurning i).exists_mem_rimZeros
      exact ⟨_, (T.boxes.finite_zerosOf 1).mem_toFinset.2 (mem_iUnion.2 ⟨i, v, hv, rfl⟩)⟩
    · exact ⟨p, hp⟩
  obtain ⟨D, D', R, R', Φ, e, σ, σ', hD, hD', hR, hR', hΦw, hew, hiso⟩ :=
    h₂.isFlowCollar.exists_isotopic_readings h₁.isFlowCollar
      (fun z t ht => by rw [h₂.eq_below z t ht, h₁.eq_below z t ht, h0 z t ht])
      h₂.hasBranchesToExtrema h₁.hasBranchesToExtrema h₂.hasCrossingBoxes h₁.hasCrossingBoxes hne hz
      hU hl hh hf hbase fun i => hVeq _ (hwV i)
  have hclosure : ∀ i, closure ((T.boxes.withPartner T.partner).middleFeet C₂ i
      (Metric.ball 0 1)) ⊆ V := fun i => middleFeet_eq hC₁ hC₂ h00 i ▸ hmid i
  have hR'' : ∀ p t, R'.collar (p, t) = C₁' ((Transport.realMap e).symm.trans Φ p, t) :=
    fun p t => by
      have h := hR' (e.symm p) t
      rwa [e.apply_symm_apply] at h
  refine ⟨D, D', R, R', Φ, (Transport.realMap e).symm.trans Φ, e, σ.symm, σ'.symm, Φ ⁻¹' V, hD, hD',
    FlowBoxes.readsBoxes_pull h₂.zeros_eq hC₂ Φ hR fun i z hz =>
      mem_interior_iff_mem_nhds.1 (hclosure i hz).1.2,
    FlowBoxes.readsBoxes_pull h₁.zeros_eq hC₁ _ hR'' fun i z hz =>
      mem_interior_iff_mem_nhds.1 (hmid i hz).1.1,
    fun m => ?_, fun m => ?_, hR, hR'', hV.preimage Φ.continuous, fun p hp t => ?_, fun i => ?_,
    fun p hp h => hVP _ hp h,
    fun Z hZ hZW => hiso Z hZ fun p hp => ⟨(hZW p hp).2, hVeq _ (hZW p hp).1⟩⟩
  · obtain ⟨t, v, hv, h⟩ := hw₂ (σ.symm m)
    refine ⟨t, v, hv, ?_⟩
    rw [← h, ← hΦw, σ.apply_symm_apply]
    rfl
  · obtain ⟨t, v, hv, h⟩ := hw (σ'.symm m)
    refine ⟨t, v, hv, ?_⟩
    rw [← h, ← hΦw, ← e.symm_apply_apply (D.w _), hew, σ'.apply_symm_apply]
    rfl
  · rw [hR, hR']
    exact hVeq _ hp t
  · exact (Φ.toHomeomorph.preimage_closure _).superset.trans (preimage_mono (hclosure i))

end TwoFlows

end FurtherProofs.TautFoliation.RimField

end
