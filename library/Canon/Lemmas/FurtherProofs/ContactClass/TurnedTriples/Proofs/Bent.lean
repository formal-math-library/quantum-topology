/-
Triples are followed along bends of their side.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.Birth
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.OffBends
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.Model
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.ModelLabels
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.Moved
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.OneSide

/-!
# Triples along bends

A bend of the side of a triple, off the tube of the dual knot, is moved into the region of the
basepoint.  There the triple gets one more handle, and the product of one structure stays zero or
not zero.

## Main results

* `FurtherProofs.ContactClass.IsTurnedTriple.exists_of_isBendOff`: a bend is followed.
-/

open Set Function Metric Topology HeegaardFloer FloerAnalysis FloerAnalysis.Stab Canon
open Canon.BirthModel Bridge.Stable FurtherProofs.NeckTriangles
open FurtherProofs.FloerNaturality SymmetricProductSpace
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {D : MultiDiagram 3} {U V : Set X₀.carrier} {e : D.Surface → X₀.carrier}

/-- A bend off the tube is moved, off the tube, into the region of the basepoint of a triple. -/
theorem IsTurnedTriple.exists_clearBend (h : IsTurnedTriple E D U e)
    (hU : MOV.IsSide (M := (reversed X₀).toClosed) U)
    (hV : HandleCalculus.IsBendOff E.tube.closedTube U V) :
    ∃ (V' : Set X₀.carrier) (ψ : OpenPartialHomeomorph X₀.carrier Space)
      (H : ℝ → X₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X₀.carrier),
      MOV.IsBendChart (M := (reversed X₀).toClosed) E.tube.closedTube U V' ψ ∧
      (∀ x, e x ∈ ψ.source → x ∉ range D.w ∧
        ∀ m, x ∈ connectedComponentIn (circleUnion D)ᶜ (D.w m)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × X₀.carrier => H a.1 a.2) ∧
      (∀ q, H 0 q = q) ∧ (∀ τ, ∀ q ∈ E.tube.closedTube, H τ q = q) ∧ H 1 '' V' = V := by
  obtain ⟨N, hN⟩ := id hU
  have hflat : IsFlatSide U := (isFlatSide_lowSide N).of_isFlowMovable hN
  have : Subsingleton (Fin D.k) := by rw [h.one]; infer_instance
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ _
  let m₀ : Fin D.k := Fin.cast h.one.symm 0
  have hoff : e ⁻¹' E.tube.closedTube = ∅ := eq_empty_of_forall_notMem fun x hx =>
    disjoint_left.1 h.disjoint hx (frontier_subset_closure (h.placed.range_eq.le ⟨x, rfl⟩))
  have hcirc : IsClosed (circleUnion D) :=
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun m =>
      (isCompact_range (D.curve_isSmoothEmbedding i m).contMDiff.continuous).isClosed
  have hC : IsOpen (connectedComponentIn (circleUnion D)ᶜ (D.w m₀)) :=
    hcirc.isOpen_compl.connectedComponentIn
  have hw : D.w m₀ ∈ connectedComponentIn (circleUnion D)ᶜ (D.w m₀) :=
    mem_connectedComponentIn fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact D.w_notMem m₀ i hi
  obtain ⟨a, ha, hat, has⟩ := exists_coordinates hC hw
  have h1 : (1 : ℂ) ∈ (a.coord 0).target := hat ▸ (by norm_num [mem_ball_iff_norm])
  obtain ⟨V', ψ, H, hψ, hψW, hH⟩ := exists_clearBend_off E.tube.isCompact_closedTube.isClosed
    h.placed.isEmbedding h.placed.range_eq hflat.2
    (by rw [hoff, compl_empty]; exact isPreconnected_univ) hV
    (W := connectedComponentIn (circleUnion D)ᶜ (D.w m₀) \ {D.w m₀})
    (hC.sdiff isClosed_singleton) ⟨(a.coord 0).symm 1, has ((a.coord 0).map_target h1), fun h => by
      have h2 := a.coord_point 0
      rw [ha, ← h, (a.coord 0).right_inv h1] at h2
      exact one_ne_zero h2⟩ (by rw [hoff]; exact disjoint_empty _)
  refine ⟨V', ψ, H, hψ, fun x hx => ⟨?_, fun m => ?_⟩, hH⟩
  · rintro ⟨m, rfl⟩
    exact (hψW _ hx).2 (congrArg D.w (Subsingleton.elim _ _))
  · rw [Subsingleton.elim m m₀]
    exact (hψW x hx).1

/-- **Triples are followed along bends off the tube.** -/
theorem IsTurnedTriple.exists_of_isBendOff (h : IsTurnedTriple E D U e)
    (hU : MOV.IsSide (M := (reversed X₀).toClosed) U)
    (hV : HandleCalculus.IsBendOff E.tube.closedTube U V) :
    ∃ (D' : MultiDiagram 3) (e' : D'.Surface → X₀.carrier), IsTurnedTriple E D' V e' ∧
      ∀ s, HasNonzeroProduct D' 0 1 2 (placedGenerators V e' s) ↔
        HasNonzeroProduct D 0 1 2 (placedGenerators U e s) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨V', ψ, H, hψ, hψW, hH, h0, hT, rfl⟩ := h.exists_clearBend hU hV
  have hψ₀ : MOV.IsBendChart (M := (reversed X₀).toClosed) ∅ U V' ψ :=
    ⟨hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2.1, disjoint_empty _⟩
  have hoff : ∀ x ∈ circleUnion D ∪ range D.w, e x ∉ ψ.source := fun x hx hs => hx.elim
    (connectedComponentIn_subset _ _ ((hψW x hs).2 (Fin.cast h.one.symm 0))) (hψW x hs).1
  -- the disc about the centre of the bend
  have h0t : (0 : Space) ∈ ψ.target := hψ.2.1 (mem_closedBall_self (by norm_num))
  obtain ⟨q, hq⟩ : ψ.symm 0 ∈ range e := h.placed.range_eq.ge ((mem_frontier_iff_flat hψ.1
    (fun z hz => (hψ.2.2.1 z hz).1) (ψ.map_target h0t)).2 (by rw [ψ.right_inv h0t]; simp [flat]))
  obtain ⟨a, haq, hat, has⟩ := exists_coordinates
    (ψ.open_source.preimage h.placed.isEmbedding.continuous)
    (s := q) (by rw [mem_preimage, hq]; exact ψ.map_target h0t)
  let L : MultiPlace D := ⟨a, hat, disjoint_left.2 fun x hx hx' => hoff x hx' (has hx)⟩
  have hshr (L : MultiPlace D) : ∃ M : MultiPlace D, IsShrunkCoordinate M.coord L.coord (1 / 2) ∧
      M.coord.point 0 = L.coord.point 0 := by
    obtain ⟨c, hc, hp⟩ := exists_isShrunkCoordinate L.coord L.target (l := 1 / 2) (by norm_num)
      (by norm_num)
    exact ⟨⟨c, hc.target, disjoint_source_of_shrunk hc L.disjoint⟩, hc, hp⟩
  obtain ⟨M, hM, hMp⟩ := hshr L
  obtain ⟨N, hN, hNp⟩ := hshr M
  obtain ⟨C, hC, hCp⟩ := hshr N
  have hNq : N.coord.point 0 = q := hNp.trans (hMp.trans haq)
  obtain ⟨σ, hδ, ⟨Φ, hΦ, hΦ0, hΦ1, hΦd⟩, hadm, hprod⟩ :=
    exists_hasNonzeroProduct_model_iff h.one h.isAdmissible hM hN hC fun m => by
      have hm := (hψW q (hq ▸ ψ.map_target h0t)).2 m
      rw [hNq, ← connectedComponentIn_eq hm]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hm⟩)
  -- the triple at the bend
  have hdis := disjoint_source_of_shrunk hC N.disjoint
  obtain ⟨e', h', hold, hlow, hupp⟩ := h.exists_map_model hU hψ hoff hC.target hdis
    (fun x hx => has ((hM.mem_source x).1 ((hN.mem_source x).1 ((hC.mem_source x).1 hx).1).1).1)
    (by rw [hCp, hNq, hq]) hδ rfl rfl
    (G := fun p => Φ p.1 (torusUpper p.2)) (hΦ.continuous.comp
      (continuous_fst.prodMk (AngleTorus.continuous_mk continuous_const continuous_snd)))
    (fun p hp => hδ.notMem 1 p.2 (Eq.subst (motive := (· ∈ (torusCoordinates.coord 0).source))
      ((Φ p.1).injective (hΦd p.1 _ hp)) hp))
    (fun u => hΦ0 _) (fun u => hΦ1 _) hadm
  obtain ⟨h1, h2⟩ := h'.move hH h0 hT
  have hV' := isSide_of_isBendOff (A := ∅) hU
    ⟨ψ, hψ₀.1, hψ₀.2.2.2.2, hψ₀.2.1, hψ₀.2.2.1, hψ₀.2.2.2.1⟩
  refine ⟨_, _, h1, fun s => ?_⟩
  rw [h2, ← hprod _ _ (h.isClassClosed hU s) (h'.isClassClosed hV' s) fun x p hp => ?_]
  rw [h.placedGenerators_model hU hψ₀ hoff hC.target hdis hδ range_torusLower_inter_range_torusUpper
    h' hold hlow hupp]
  obtain rfl := range_torusLower_inter_range_torusUpper.le hp
  exact ⟨fun ⟨x', hx', he⟩ => (overGenerator_inj _ _ _ he).1 ▸ hx', fun hx => ⟨x, hx, rfl⟩⟩

end FurtherProofs.ContactClass

end
