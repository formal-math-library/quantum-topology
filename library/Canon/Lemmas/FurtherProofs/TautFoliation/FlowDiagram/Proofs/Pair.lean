/-
Isotopic diagrams of two flows that are equal near their graphs.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Foot
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.SharedSurface
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.UpperIsotopy

/-!
# Isotopic diagrams of two flows

Two flows with the same zeros which are equal near their graphs have a common surface between the
graphs.  The diagrams read off from them on this surface have the same lower circles, and the upper
circles are isotopic off the feet of the common orbits.

## Main results

* `FurtherProofs.TautFoliation.IsFlowCollar.exists_isotopic_readings`
-/

noncomputable section

open Set Filter Function Topology
open Canon (LinearZeroFlow ClosedOrientedManifold)
open FloerAnalysis FloerAnalysis.Diag HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H H' : LinearZeroFlow M}

namespace IsFlowCollar

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [ConnectedSpace X] {C C' : X × ℝ → M.carrier}

/-- The surface of a collar has an orientation which the collar keeps. -/
theorem exists_preserves (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H C) :
    ∃ oX : Manifold.Orientation (𝓡 2) X,
      (oX.prod lineOrientation).Preserves (Manifold.Orientation.ofOther M.orientation) C := by
  have hb : ∀ z, Bijective (Canon.differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C z) := fun z =>
    Canon.bijective_differential (hC.isLocalDiffeomorph z) (by simp)
  obtain ⟨o, -⟩ := Canon.ManifoldOrientation.exists_prod_eq Canon.ManifoldOrientation.real (0 : ℝ)
    (fun s t u => by rw [tangentCoordChange, tangentBundleCore_coordChange_model_space])
    (fun _ => rfl) (M.orientation.comap C (hC.isLocalDiffeomorph.contMDiff.of_le (by simp)) hb)
  exact exists_orientation_preserves_collar (Manifold.Orientation.ofOther o) _ hC.isLocalDiffeomorph

/-- An orientation of the surface that one collar keeps is kept by every collar that is equal to it
below the surface. -/
theorem preserves_of_eq (hC' : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H' C')
    (h : ∀ z, ∀ t ≤ 0, C (z, t) = C' (z, t)) {oX : Manifold.Orientation (𝓡 2) X}
    {o : Manifold.Orientation (𝓡 3) M.carrier} (ho : (oX.prod lineOrientation).Preserves o C) :
    (oX.prod lineOrientation).Preserves o C' := fun z => by
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) isPreconnected_univ (fun x _ => hC'.isLocalDiffeomorph x) (mem_univ (z.1, (-1 : ℝ)))
    ((ho (z.1, -1)).congr_of_eventuallyEq ?_) (mem_univ z)
  filter_upwards [continuous_snd.continuousAt.eventually_lt continuousAt_const
    (show ((z.1, (-1 : ℝ)) : X × ℝ).2 < 0 by norm_num)] with x hx
  exact h x.1 x.2 hx.le

end IsFlowCollar

/-- A base system on common orbits is one of both flows. -/
theorem IsBaseSystem.congr {X : Type*} {C C' : X × ℝ → M.carrier} {N : ℕ} {w : Fin N → X}
    (hw : IsBaseSystem H C w) (hz : H'.zeros = H.zeros) (h : ∀ m t, C' (w m, t) = C (w m, t)) :
    IsBaseSystem H' C' w := by
  have h1 : ∀ m p, w m ∈ comingFrom C' p ↔ w m ∈ comingFrom C p := fun m p => by
    simp only [comingFrom, mem_ofPred_eq, h]
  have h2 : ∀ m p, w m ∈ goingTo C' p ↔ w m ∈ goingTo C p := fun m p => by
    simp only [goingTo, mem_ofPred_eq, h]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [h1, h2, hz]
  exacts [hw.exists_source, hw.exists_sink, hw.existsUnique_source, hw.existsUnique_sink]

/-- **Isotopic diagrams of two flows.**  Let two flows with the same zeros be equal near their
graphs, with collars over one surface which are equal below it.  Then both have diagrams on one
Riemann surface, isotopic off any finite set of feet of common orbits. -/
theorem IsFlowCollar.exists_isotopic_readings [ConnectedSpace M.carrier] {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] {C C' : X × ℝ → M.carrier}
    (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H C)
    (hC' : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H' C') (h0 : ∀ z, ∀ t ≤ 0, C (z, t) = C' (z, t))
    (hH : H.HasBranchesToExtrema) (hH' : H'.HasBranchesToExtrema) (hbox : HasCrossingBoxes H)
    (hbox' : HasCrossingBoxes H') (hne : (H.zeros 1).Nonempty) (hz : H'.zeros = H.zeros)
    {U : Set M.carrier} (hU : IsOpen U) (hl : H.lowGraph ⊆ U) (hh : H.highGraph ⊆ U)
    (hf : EqOn H'.field H.field U) {N : ℕ} {w : Fin N → X} (hw : IsBaseSystem H C w)
    (hwC : ∀ m t, C' (w m, t) = C (w m, t)) :
    ∃ (D D' : PointedDiagram) (R : FlowReading H D) (R' : FlowReading H' D')
      (Φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
      (σ : Fin N ≃ Fin D.k) (σ' : Fin N ≃ Fin D'.k),
      D.IsDiagramOf (Manifold.Orientation.ofOther M.orientation) ∧
      D'.IsDiagramOf (Manifold.Orientation.ofOther M.orientation) ∧
      (∀ z t, R.collar (z, t) = C (Φ z, t)) ∧ (∀ z t, R'.collar (e z, t) = C' (Φ z, t)) ∧
      (∀ m, Φ (D.w (σ m)) = w m) ∧ (∀ m, e (D.w (σ m)) = D'.w (σ' m)) ∧
      ∀ Z : Set D.Surface, Z.Finite → (∀ z ∈ Z, z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) ∧
        ∀ t, C' (Φ z, t) = C (Φ z, t)) → D.IsIsotopic Z D' (e '' Z) := by
  obtain ⟨oX, hoX⟩ := hC.exists_preserves
  have hw' : IsBaseSystem H' C' w := hw.congr hz hwC
  obtain ⟨g, ⟨e⟩, ⟨e'⟩⟩ := hC.exists_numbering hH hw
  -- the circles
  choose a ha har _ using fun i => hC.exists_circle hH (e i).2
  have hup : ∀ {H : LinearZeroFlow M} {C : X × ℝ → M.carrier}, H.HasBranchesToExtrema →
      IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H C → ∀ q ∈ H.zeros 2, ∃ b : Circle → X,
        Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ b ∧ range b = goingTo C q :=
    fun {H C} hH hC q hq => by
      obtain ⟨b, hb, hbr, -⟩ := hC.reverse.exists_circle hH.reverse
        ((H.reverse_zeros (show 1 ≤ 3 by omega)).symm ▸ hq : q ∈ H.reverse.zeros 1)
      exact ⟨b, hb, hbr.trans (comingFrom_timeReversed q)⟩
  choose b hb hbr using fun i => hup hH hC (e' i) (e' i).2
  choose b' hb' hbr' using fun i => hup hH' hC' (e' i) (by rw [hz]; exact (e' i).2)
  have har' : ∀ i, range (a i) = comingFrom C' (e i) := fun i =>
    (har i).trans (Set.ext fun z => tendsto_congr' (by
      filter_upwards [eventually_le_atBot 0] with t ht using h0 z t ht))
  -- the diagrams
  have hsm := hC.isSmoothDiagram hH hbox hoX ha hb e e' har hbr hw
  let ε : Fin (g + N - 1) ≃ H'.zeros 1 := e.trans (Equiv.subtypeEquivRight fun x => by rw [hz])
  let ε' : Fin (g + N - 1) ≃ H'.zeros 2 := e'.trans (Equiv.subtypeEquivRight fun x => by rw [hz])
  have hsm' := hC'.isSmoothDiagram hH' hbox' (hC'.preserves_of_eq h0 hoX) ha hb' ε ε' har' hbr' hw'
  have hd : 0 < g + N - 1 := Fin.pos (e.symm ⟨_, hne.choose_spec⟩)
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, -⟩ :=
    exists_generic_complexStructure hsm.isOfType oX (finite_empty (α := X))
  let D := hsm.toPointedDiagram hoS hΦ hd
  let D' := hsm'.toPointedDiagram hoS hΦ hd
  let R : FlowReading H D := hC.toReading hsm hoS hΦ hd e e' har hbr
  let R' : FlowReading H' D' := hC'.toReading hsm' hoS hΦ hd ε ε' har' hbr'
  refine ⟨D, D', R, R', Φ, Diffeomorph.refl _ _ _, Equiv.refl _, Equiv.refl _,
    hsm.isDiagramOf hoS hΦ hd, hsm'.isDiagramOf hoS hΦ hd, fun _ _ => rfl, fun _ _ => rfl,
    fun m => Φ.apply_symm_apply _, fun _ => rfl, fun Z hZ hZc => ?_⟩
  -- the isotopies
  set A : Set S := range (Φ.symm ∘ w) ∪ Z
  have hA : IsClosed A := ((finite_range _).union hZ).isClosed
  have hoff : ∀ z ∈ A, z ∉ (⋃ i, range (Φ.symm ∘ a i)) ∪ ⋃ i, range (Φ.symm ∘ b i) := by
    rintro _ (⟨m, rfl⟩ | hz)
    exacts [D.w_notMem m, (hZc _ hz).1]
  have h1 : IsSmoothCircleIsotopy A (fun i => Φ.symm ∘ a i) fun i => Φ.symm ∘ a i :=
    ⟨fun i p => Φ.symm (a i p.2), fun i => (D.lower_isSmoothEmbedding i).contMDiff.comp
      contMDiff_snd, rfl, rfl, fun _ _ => ⟨fun i => ⟨D.lower_isSmoothEmbedding i,
        disjoint_left.2 fun z hz hzA => hoff z hzA (.inl (mem_iUnion.2 ⟨i, hz⟩))⟩,
        D.lower_disjoint⟩⟩
  have h2 : IsSmoothCircleIsotopy A (fun i => Φ.symm ∘ b i) fun i => Φ.symm ∘ b' i := by
    refine (hC.pull Φ).isSmoothCircleIsotopy (hC'.pull Φ) hH
      (lowGraph_eq_of_eqOn hz hU hl hf).symm (highGraph_eq_of_eqOn hz hU hh hf).symm
      (fun x => h0 (Φ x) 0 le_rfl) (q := fun i => e' i) (Subtype.val_injective.comp e'.injective)
      (fun i => (e' i).2) (fun i => ?_) D.upper_isSmoothEmbedding R.range_upper
      D'.upper_isSmoothEmbedding R'.range_upper hA
      (fun i => disjoint_left.2 fun z hz hzA => hoff z hzA (.inr (mem_iUnion.2 ⟨i, hz⟩)))
      (fun z hz t => ⟨t, ?_⟩) fun p hp => ?_
    · filter_upwards [hU.mem_nhds (hh (mem_highGraph_of_mem_zeros (e' i).2 le_rfl))] with x hx
      exact (hf hx).symm
    · rcases hz with ⟨m, rfl⟩ | hz
      · simpa only [comp_apply, Prod.map_apply, Φ.apply_symm_apply, id_eq] using hwC m t
      · exact (hZc z hz).2 t
    · obtain ⟨m, hm, -⟩ := D.upper_component p hp
      exact ⟨_, .inl ⟨m, rfl⟩, hm⟩
  have h : ∀ B : Set S, B = Z → D.IsIsotopic Z D' B := fun B hB =>
    ⟨Diffeomorph.refl _ _ _, image_id _, (image_id _).trans hB.symm, hB ▸ h1, hB ▸ h2⟩
  exact h _ (image_id _)

end FurtherProofs.TautFoliation

end
