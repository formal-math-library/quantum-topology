/-
Two stages at a knot lead by moves forwards to a common one.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StagesConnected
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Stages.FamilySteps

/-!
# A common stage above two stages

The sides of a knot are joined by isotopies which keep the knot and by bends off the knot.  Two
such steps from one side lead on to a common side, so any two sides have a common side above
them.  Stages follow these steps forwards, and two stages at one side are joined by moves which
are not stabilisations.  So from two stages at a knot moves forwards lead to one stage.

This is the theorem of Reidemeister and Singer, with the places of the diagrams remembered.

## Main results

* `FurtherProofs.KuperbergFramed.exists_common_side`: the common side.
* `FurtherProofs.KuperbergFramed.exists_common_atKnot`: the common stage.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.MOV.Stage HeegaardFloer.CurveFamily

variable {M : Canon.ClosedOrientedManifold 3} {A B : Stage M} {K : Circle → M.carrier}
  {U V : Set M.carrier}

/-- Two steps upwards from one side of a knot lead on to a common side. -/
theorem exists_common_isSideStep [ConnectedSpace M.carrier]
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {a b c : {U : Set M.carrier // IsKnotSide K U}} (hb : IsSideStep K a b)
    (hc : IsSideStep K a c) :
    ∃ d, Relation.ReflGen (IsSideStep K) b d ∧ Relation.ReflTransGen (IsSideStep K) c d := by
  rcases hb with hb | hb <;> rcases hc with hc | hc
  · exact ⟨b, .refl, .single (.inl (hc.symm.trans hb))⟩
  · obtain ⟨V, hV, hV'⟩ := hc.follow hb
    exact ⟨⟨V, b.2.of_isBendOff hK hV⟩, .single (.inr hV), .single (.inl hV')⟩
  · obtain ⟨V, hV, hV'⟩ := hb.follow hc
    exact ⟨⟨V, c.2.of_isBendOff hK hV⟩, .single (.inl hV'), .single (.inr hV)⟩
  · obtain ⟨V, W, hV, hW₁, hW⟩ := a.2.exists_common hK.isEmbedding.continuous hb hc
    exact ⟨⟨W, b.2.of_isBendOff hK hW₁⟩, .single (.inr hW₁),
      (Relation.ReflTransGen.single (b := ⟨V, c.2.of_isFlowMovableKeeping hV⟩) (.inl hV)).tail
        (.inr hW)⟩

/-- **Any two sides of a knot have a common side above them.** -/
theorem exists_common_side [ConnectedSpace M.carrier]
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    (a b : {U : Set M.carrier // IsKnotSide K U}) :
    ∃ c, Relation.ReflTransGen (IsSideStep K) a c ∧ Relation.ReflTransGen (IsSideStep K) b c :=
  (Relation.equivalence_join_reflTransGen (r := IsSideStep K)
    fun _ _ _ => exists_common_isSideStep hK).eqvGen_iff.1 (Relation.EqvGen.mono
      (fun _ b h => ⟨b, .single h, .refl⟩) _ _ (eqvGen_isSideStep hK a b))

/-- A stage is carried along the flows which keep the knot. -/
theorem exists_carried_atKnot (hK : Topology.IsEmbedding K) (hA : A.IsAtKnot K U)
    (hm : IsFlowMovableKeeping (range K) U V) :
    ∃ B : Stage M, B.IsAtKnot K V ∧ Relation.ReflTransGen (IsCarriedKeeping (range K)) A B := by
  induction hm with
  | refl => exact ⟨A, hA, .refl⟩
  | @tail V₀ V₁ _ hs ih =>
    obtain ⟨B, ⟨hside, y, hB⟩, hj⟩ := ih
    obtain ⟨ψ, Y, hY, hψ, hkeep, rfl⟩ := hs
    have himg := hB.image hψ hK hkeep
    have hopen : IsOpen (ψ 1 '' V₀) :=
      (hψ.timeDiffeo 1).toHomeomorph.isOpenMap _ (hside ▸ B.isOpen_side)
    exact ⟨himg.stage hopen, ⟨rfl, y, himg⟩, hj.tail
      ⟨hψ.timeDiffeo, Diffeomorph.refl 𝓘(ℝ, ℂ) B.diagram.Surface ∞, hψ.contMDiff, hψ.map_zero,
        hkeep, ⟨isOrientationPreservingOn_refl B.diagram, rfl, rfl, image_id _⟩,
        congrArg (ψ 1 '' ·) hside, rfl⟩⟩

/-- Two stages at the low side of a node which carries the knot are joined by moves forwards. -/
theorem reflTransGen_lowSide (N : Canon.SplittingNode M)
    (hK : N.flow.toLinearZeroFlow.CarriesKnot K) (hA : A.IsAtKnot K N.middle.lowSide)
    (hB : B.IsAtKnot K N.middle.lowSide) :
    Relation.ReflTransGen (IsForwardStep (range K)) A B := by
  obtain ⟨hAs, z, hA⟩ := hA
  obtain ⟨hBs, z', hB⟩ := hB
  obtain ⟨φ, hφ, hφe⟩ := exists_diffeomorph_of_isPlaced N hA.toIsPlaced hB.toIsPlaced
  obtain ⟨hw, hz⟩ := hA.image_eq hK.injective hB hφe φ.surjective
  have hd : A.diagram.d = B.diagram.d := d_eq_of_equiv φ.toHomeomorph hw
  obtain ⟨hlj, huj⟩ :=
    systemsJoined_of_isKnotPlaced_lowSide hasJoinedSystems N hK hA hB φ hφe hd
  have himg : ∀ γ : Circle → A.diagram.Surface, B.map '' range (φ ∘ γ) = A.map '' range γ := by
    intro γ
    rw [← range_comp, ← range_comp]
    exact congrArg range (funext fun u => hφe (γ u))
  have g : B.IsSystemPair (fun i => φ ∘ A.diagram.lower (Fin.cast hd.symm i))
      fun i => φ ∘ A.diagram.upper (Fin.cast hd.symm i) :=
    { card_eq := rfl
      lower := hw ▸ (((isSystemPair_self A).lower.map φ).reindex (finCongr hd.symm))
      upper := hw ▸ (((isSystemPair_self A).upper.map φ).reindex (finCongr hd.symm))
      crosses := fun i j => crosses_comp φ
        (fun i => (A.diagram.lower_isSmoothEmbedding i).contMDiff)
        (fun i => (A.diagram.upper_isSmoothEmbedding i).contMDiff) A.diagram.transverse _ _
      lower_bounds := fun i => by
        rw [himg, hBs, ← hAs]
        exact A.boundsIn_lower _
      upper_bounds := fun i => by
        rw [himg, hBs, ← hAs]
        exact A.boundsIn_upper _ }
  have hc : IsCarriedKeeping (range K) A g.stage :=
    ⟨fun _ => Diffeomorph.refl (𝓡 3) M.carrier ∞, φ, contMDiff_snd, fun _ => rfl,
      fun _ => image_id _,
      ⟨hφ, ((finCongr hd.symm).surjective.range_comp fun i => range (φ ∘ A.diagram.lower i)).symm,
        ((finCongr hd.symm).surjective.range_comp fun i => range (φ ∘ A.diagram.upper i)).symm,
        hw⟩, (image_id _).trans (hAs.trans hBs.symm), funext hφe⟩
  exact (Relation.ReflTransGen.single (.inl hc)).trans (Relation.ReflTransGen.mono
    (fun _ _ h => .inr (.inl h)) _ _ (reflTransGen_of_systemsJoined (hBs ▸ isSide_lowSide N) g
      (isSystemPair_self B) (hlj.mono subset_union_left) (huj.mono subset_union_left)))

/-- Two stages at one side of the knot are joined by moves forwards. -/
theorem reflTransGen_atKnot (hK : Topology.IsEmbedding K) (hU : IsKnotSide K U)
    (hA : A.IsAtKnot K U) (hB : B.IsAtKnot K U) :
    Relation.ReflTransGen (IsForwardStep (range K)) A B := by
  obtain ⟨N, hc, hN⟩ := hU
  obtain ⟨A', hA', hj⟩ := exists_carried_atKnot hK hA hN.symm
  obtain ⟨B', hB', hj'⟩ := exists_carried_atKnot hK hB hN.symm
  exact (Relation.ReflTransGen.mono (fun _ _ => .inl) _ _ hj).trans
    ((reflTransGen_lowSide N hc hA' hB').trans (Relation.ReflTransGen.mono
      (fun _ _ h => .inl (isCarriedKeeping_symm h)) _ _ (Relation.reflTransGen_swap.2 hj')))

/-- From a stage moves forwards lead to one at the bent side. -/
theorem exists_bent_atKnot [ConnectedSpace M.carrier]
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) (hU : IsKnotSide K U)
    (hb : IsBendOff (range K) U V) (hA : A.IsAtKnot K U) :
    ∃ B : Stage M, B.IsAtKnot K V ∧ Relation.ReflTransGen (IsForwardStep (range K)) A B := by
  obtain ⟨rfl, y, hA⟩ := hA
  obtain ⟨V', ψ, hψ, hl, hu, hm, x, l, hx, hxR⟩ := exists_clearBend hK.isEmbedding hU hb hA
  have hwy : Disjoint ψ.source (A.map '' (range A.diagram.w ∪ y)) := by
    rw [← hA.inter_eq]
    exact hψ.2.2.2.2.mono_right inter_subset_left
  have hw : Disjoint ψ.source (A.map '' range A.diagram.w) :=
    hwy.mono_right (image_mono subset_union_left)
  have hU' := hU.of_isBendOff hK (isBendOff_iff_exists_isBendChart.2 ⟨ψ, hψ⟩)
  obtain ⟨N, -, hN⟩ := hU
  obtain ⟨Q, e', q, φ, hq, hk, hQ, hst, hmap, hQw, hfix, hoval⟩ :=
    exists_stabilisation hN.isFlowMovable hψ hA.toIsPlaced hl hu (z := ∅) (by rwa [union_empty])
  have hplaced := hA.of_isBendChart hK.isEmbedding.continuous hψ hk hQ hQw fun x hx =>
    (hfix x fun hs => absurd hs hx).2
  rw [image_empty] at hst
  have hs : IsBendStep A (hplaced.stage hU'.isOpen) :=
    ⟨ψ, q, φ, ⟨hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2.1, disjoint_empty _⟩, hq, hl, hu,
      by rwa [range_comp], ⟨l, hA.isEmbedding.injective (hx.trans hq.symm) ▸ hxR⟩, hst,
      hmap, hQw, hfix, hoval⟩
  obtain ⟨B, hB, hj⟩ := exists_carried_atKnot hK.isEmbedding
    (A := hplaced.stage hU'.isOpen) ⟨rfl, _, hplaced⟩ hm
  exact ⟨B, hB, (Relation.ReflTransGen.single (.inr (.inr hs))).trans
    (Relation.ReflTransGen.mono (fun _ _ => .inl) _ _ hj)⟩

/-- From a stage moves forwards lead to one at every side above. -/
theorem exists_atKnot_of_reflTransGen [ConnectedSpace M.carrier]
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {a b : {U : Set M.carrier // IsKnotSide K U}}
    (h : Relation.ReflTransGen (IsSideStep K) a b) (hA : A.IsAtKnot K a.1) :
    ∃ B : Stage M, B.IsAtKnot K b.1 ∧ Relation.ReflTransGen (IsForwardStep (range K)) A B := by
  induction h with
  | refl => exact ⟨A, hA, .refl⟩
  | @tail c d _ hs ih =>
    obtain ⟨C, hC, hj⟩ := ih
    rcases hs with hm | hb
    · obtain ⟨B, hB, hj'⟩ := exists_carried_atKnot hK.isEmbedding hC hm
      exact ⟨B, hB, hj.trans (Relation.ReflTransGen.mono (fun _ _ => .inl) _ _ hj')⟩
    · obtain ⟨B, hB, hj'⟩ := exists_bent_atKnot hK c.2 hb hC
      exact ⟨B, hB, hj.trans hj'⟩

/-- **From two stages at a knot moves forwards lead to one stage.** -/
theorem exists_common_atKnot [ConnectedSpace M.carrier]
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) (hU : IsKnotSide K U)
    (hV : IsKnotSide K V) (hA : A.IsAtKnot K U) (hB : B.IsAtKnot K V) :
    ∃ E, Relation.ReflTransGen (IsForwardStep (range K)) A E ∧
      Relation.ReflTransGen (IsForwardStep (range K)) B E := by
  obtain ⟨W, h, h'⟩ := exists_common_side hK ⟨U, hU⟩ ⟨V, hV⟩
  obtain ⟨A', hA', hj⟩ := exists_atKnot_of_reflTransGen hK h hA
  obtain ⟨B', hB', hj'⟩ := exists_atKnot_of_reflTransGen hK h' hB
  exact ⟨B', hj.trans (reflTransGen_atKnot hK.isEmbedding W.2 hA' hB'), hj'⟩

end FurtherProofs.KuperbergFramed

end
