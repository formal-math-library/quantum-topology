/-
The model of a triple with one more handle, placed at a bent side.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlaced
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendStabilises
import Canon.Lemmas.FloerAnalysis.Stab.ModelStabilisation
import Canon.Lemmas.FloerAnalysis.Stab.Proofs.Uniqueness
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.BendCharts
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.BentSides
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Parts

/-!
# Triples at a bend

A triple placed at a side gives one at every bend of the side off its circles: the surface of the
bend is the connected sum with a torus, the two ovals of the bend are the coordinate circles of the
torus, and the new circle of the third family is isotopic to the upper one.

## Main results

* `FurtherProofs.ContactClass.IsTurnedTriple.exists_map_model`.
-/

open Set Filter Function Metric Topology HeegaardFloer FloerAnalysis FloerAnalysis.Stab Canon
open Canon.BirthModel FloerAnalysis.BendLevel FurtherProofs.NeckTriangles
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {D : MultiDiagram 3} {U V : Set X₀.carrier} {e : D.Surface → X₀.carrier}
  {ψ : OpenPartialHomeomorph X₀.carrier Space} {c : BoundaryCoordinates D.Surface 1}
  {δ : Fin 3 → Circle → AngleTorus}

/-- **Triples at a bend.** -/
theorem IsTurnedTriple.exists_map_model (h : IsTurnedTriple E D U e)
    (hU : MOV.IsSide (M := (reversed X₀).toClosed) U)
    (hψ : MOV.IsBendChart (M := (reversed X₀).toClosed) E.tube.closedTube U V ψ)
    (hoff : ∀ x ∈ circleUnion D ∪ range D.w, e x ∉ ψ.source)
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
    (hcψ : ∀ x ∈ (c.coord 0).source, e x ∈ ψ.source) (hpt : e (c.point 0) = ψ.symm 0)
    (hδ : IsTorusSystem δ) (h0 : δ 0 = torusLower) (h1 : δ 1 = torusUpper)
    {G : ℝ × Circle → AngleTorus} (hG : Continuous G)
    (hGd : ∀ p, G p ∉ (torusCoordinates.coord 0).source) (hG0 : ∀ u, G (0, u) = torusUpper u)
    (hG1 : ∀ u, G (1, u) = δ 2 u) (hadm : (modelMultiDiagram D c hc hdis hδ).IsAdmissible) :
    ∃ e' : ModelSurface c → X₀.carrier, IsTurnedTriple E (modelMultiDiagram D c hc hdis hδ) V e' ∧
      (∀ x, e x ∉ ψ.source → e' (oldMap c x) = e x) ∧
      e' '' (newMap c '' range (δ 0)) = ψ.symm '' range (ovalLoop 1 1) ∧
      e' '' (newMap c '' range (δ 1)) = ψ.symm '' range (ovalLoop (-1) 2) := by
  have : ConnectedSpace (reversed X₀).toClosed.carrier := X₀.connectedSpace
  have hψ₀ : MOV.IsBendChart (M := (reversed X₀).toClosed) ∅ U V ψ :=
    ⟨hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2.1, disjoint_empty _⟩
  have hcirc : ∀ i m, Disjoint ψ.source (range (e ∘ D.curve i m)) := fun i m => by
    refine disjoint_left.2 ?_
    rintro _ hx ⟨u, rfl⟩
    exact hoff _ (Or.inl (mem_iUnion₂.2 ⟨i, m, mem_range_self u⟩)) hx
  obtain ⟨N, hN⟩ := id hU
  obtain ⟨P, e₁, q, g, hq, hk, hP, -, hg, hPw, hfix, i₁, i₂, hi₁, hi₂⟩ :=
    MOV.exists_stabilisation (M := (reversed X₀).toClosed) hN hψ₀ h.placed (hcirc 0) (hcirc 1)
      (z := ∅) (by
        refine disjoint_left.2 ?_
        rintro _ hx ⟨x, hx', rfl⟩
        exact hoff x (Or.inr (hx'.resolve_right (notMem_empty x))) hx)
  obtain rfl : q = c.point 0 := h.placed.isEmbedding.injective (hq.trans hpt.symm)
  -- the surface of the bend is the model
  obtain ⟨f, hf, hold⟩ := exists_isStabilisationMap_modelDiagram (D.pair 0 1 (by decide)) c hc
    (disjoint_pair hdis (by decide))
  have hclosed : IsClosed (e ⁻¹' ψ.sourceᶜ) :=
    ψ.open_source.isClosed_compl.preimage h.placed.isEmbedding.continuous
  obtain ⟨Φ, hΦ, hΦl, hΦu, hΦf⟩ : ∃ Φ : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c,
      IsOrientationPreservingOn Φ univ ∧
      range (fun i => range (Φ ∘ P.lower i)) =
        range (range ∘ modelCircles (D.pair 0 1 (by decide)) c (D.curve 0) torusLower) ∧
      range (fun i => range (Φ ∘ P.upper i)) =
        range (range ∘ modelCircles (D.pair 0 1 (by decide)) c (D.curve 1) torusUpper) ∧
      ∀ x, e x ∉ ψ.source → Φ (g x) = f x := by
    obtain ⟨Φ, h1, h2, h3, h4⟩ := hg.exists_diffeomorph (z := e ⁻¹' ψ.sourceᶜ) hclosed
      (fun hp => hp (hcψ _ (c.point_mem 0))) hf
    exact ⟨Φ, h1, h2, h3, fun x hx => h4 x (Or.inr hx)⟩
  have hold' : ∀ x, e x ∉ ψ.source → e₁ (Φ.symm (oldMap c x)) = e x := fun x hx => by
    rw [← hold fun hs => hx (hcψ x hs), ← hΦf x hx, Φ.symm_apply_apply]
    exact (hfix x fun hs => absurd hs hx).2
  have hsub : ∀ {σ : ℝ} {i : Fin 3}, σ ^ 2 = 1 → range (ovalLoop σ i) ⊆ ψ.target := by
    rintro σ i hσ _ ⟨u, rfl⟩
    exact hψ.2.1 (mem_closedBall_zero_iff.2 ((norm_ovalDisc_le hσ i (u : ℂ)).trans (by norm_num)))
  -- the new circles are the ovals
  have hnew : ∀ {γ : Fin D.d → Circle → D.Surface} {ε : Circle → AngleTorus}
      {γ' : Fin P.d → Circle → P.Surface} {i : Fin P.d} {o : Set Space}, o ⊆ ψ.target →
      (∀ m u, e (γ m u) ∉ ψ.source) → range (e₁ ∘ γ' i) = ψ.symm '' o →
      range (fun i => range (Φ ∘ γ' i)) =
        range (range ∘ modelCircles (D.pair 0 1 (by decide)) c γ ε) →
      (e₁ ∘ Φ.symm) '' (newMap c '' range ε) = ψ.symm '' o := by
    intro γ ε γ' i o ho hγ hi heq
    obtain ⟨k, hk⟩ := heq.le (mem_range_self i)
    have hk' : range (modelCircles (D.pair 0 1 (by decide)) c γ ε k) = range (Φ ∘ γ' i) := hk
    have himg : (e₁ ∘ Φ.symm) '' range (modelCircles (D.pair 0 1 (by decide)) c γ ε k) =
        ψ.symm '' o := by
      rw [hk', ← hi, ← range_comp]
      exact congrArg range (funext fun u => congrArg e₁ (Φ.symm_apply_apply _))
    revert himg
    refine Fin.lastCases (fun himg => ?_) (fun m himg => ?_) k
    · rwa [modelCircles, Fin.snoc_last, range_comp] at himg
    · rw [modelCircles, Fin.snoc_castSucc] at himg
      obtain ⟨z, hz, hzu⟩ := himg.le (mem_image_of_mem _ (mem_range_self 1))
      refine absurd (ψ.map_target (ho hz)) ?_
      rw [hzu]
      exact fun hs => hγ m 1 (by rwa [← hold' _ (hγ m 1)])
  have hoff' : ∀ i m u, e (D.curve i m u) ∉ ψ.source := fun i m u hs =>
    disjoint_left.1 (hcirc i m) hs ⟨u, rfl⟩
  have hlow := hnew (hsub (one_pow 2)) (hoff' 0) hi₁ hΦl
  have hupp := hnew (hsub (by norm_num)) (hoff' 1) hi₂ hΦu
  rw [← h0] at hlow
  rw [← h1] at hupp
  have hV : Disjoint E.tube.closedTube (closure V) := disjoint_left.2 fun y hy hyV => by
    have hys : y ∉ ψ.source := fun hs => disjoint_left.1 hψ.2.2.2.2 hs hy
    exact disjoint_left.1 h.disjoint hy (mem_closure_iff_frequently.2 ((frequently_congr
      (hψ.eventually_mem_iff fun hs => absurd hs hys)).1 (mem_closure_iff_frequently.1 hyV)))
  have hrange : ∀ i, range (e₁ ∘ Φ.symm ∘ (modelMultiDiagram D c hc hdis hδ).curve i
      (Fin.last D.d)) = (e₁ ∘ Φ.symm) '' (newMap c '' range (δ i)) := fun i => by
    rw [(curve_modelMultiDiagram hc hdis hδ i).2, ← range_comp, ← range_comp]
    rfl
  have hcurve : ∀ i m u, e₁ (Φ.symm ((modelMultiDiagram D c hc hdis hδ).curve i
      (Fin.castSucc m) u)) = e (D.curve i m u) := fun i m u => by
    rw [(curve_modelMultiDiagram hc hdis hδ i).1]
    exact hold' _ (hoff' i m u)
  have hemb : IsEmbedding (e₁ ∘ Φ.symm) := hP.isEmbedding.comp Φ.symm.toHomeomorph.isEmbedding
  have hcont : ∀ i m, Continuous
      (e₁ ∘ Φ.symm ∘ (modelMultiDiagram D c hc hdis hδ).curve i m) := fun i m =>
    hemb.continuous.comp
      ((modelMultiDiagram D c hc hdis hδ).curve_isSmoothEmbedding i m).contMDiff.continuous
  have hplaced : MOV.IsPlaced (M := (reversed X₀).toClosed)
      ((modelMultiDiagram D c hc hdis hδ).pair 0 1 (by decide)) ∅ V (e₁ ∘ Φ.symm) := by
    refine hP.change (D' := (modelMultiDiagram D c hc hdis hδ).pair 0 1 (by decide)) Φ hΦ
      (Fin.lastCases ?_ fun m => ?_) (Fin.lastCases ?_ fun m => ?_)
    · exact MOV.exists_disc_of_range_eq
        (hP.isEmbedding.comp (P.lower_isSmoothEmbedding i₁).isEmbedding) (hcont 0 _)
        ((hrange 0).trans (hlow.trans hi₁.symm)).le (hP.lower_null i₁)
    · obtain ⟨F, hF, hFb⟩ := MOV.exists_disc_lower hψ₀ _ (hcirc 0 m) (h.placed.lower_null m)
      exact ⟨F, hF, fun ζ u hu => (hFb ζ u hu).trans (hcurve 0 m u).symm⟩
    · exact MOV.exists_disc_of_range_eq
        (hP.isEmbedding.comp (P.upper_isSmoothEmbedding i₂).isEmbedding) (hcont 1 _)
        ((hrange 1).trans (hupp.trans hi₂.symm)).le (hP.upper_null i₂)
    · obtain ⟨F, hF, hFb⟩ := MOV.exists_disc_upper hψ₀ _ (hcirc 1 m) (h.placed.upper_null m)
      exact ⟨F, hF, fun ζ u hu => (hFb ζ u hu).trans (hcurve 1 m u).symm⟩
  obtain ⟨φ, hφ, hφs, hφi⟩ := exists_isBendChart_toBase hψ
  refine ⟨e₁ ∘ Φ.symm, ⟨h.one, hadm, hV, hplaced, isPlaced_toBase hplaced hV
    (Fin.lastCases ?_ fun m => ?_)⟩, hold', hlow, hupp⟩
  · have hmem : ∀ x, e₁ (Φ.symm x) ∈ frontier V := fun x => hP.range_eq.le (mem_range_self _)
    have hto : ∀ x, ContinuousAt E.toBase (e₁ (Φ.symm x)) := fun x =>
      (E.isLocalDiffeomorphAt_toBase (notMem_range_of_notMem_closedTube fun hy =>
        disjoint_left.1 hV hy (frontier_subset_closure (hmem x)))).contMDiffAt.continuousAt
    have hsrc : ∀ p, G p ∈ (newMap c).source := fun p => by
      rw [newMap_source c hc]
      exact notMem_small_disc torusCoordinates (hGd p)
    have hcG : Continuous fun p => E.toBase (e₁ (Φ.symm (newMap c (G p)))) :=
      continuous_iff_continuousAt.2 fun p => (hto _).comp (x := p)
        (hemb.continuous.comp ((newMap c).continuousOn.comp_continuous hG hsrc)).continuousAt
    have hstart : ∃ F : C(closedBall (0 : ℂ) 1, X.carrier), range F ⊆ (E.toBase '' V)ᶜ ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
          F ζ = E.toBase (e₁ (Φ.symm (newMap c (G (0, u))))) := by
      obtain ⟨F, hF, hFb⟩ := MOV.exists_disc_oval_upper hφ
      have htgt : ∀ u, ovalLoop (-1) 2 u ∈ φ.target := fun u => hφ.2.1 (mem_closedBall_zero_iff.2
        ((norm_ovalDisc_le (by norm_num) 2 (u : ℂ)).trans (by norm_num)))
      refine MOV.exists_disc_of_range_eq (f := φ.symm ∘ ovalLoop (-1) 2)
        ((φ.continuousOn_symm.comp_continuous (contMDiff_ovalLoop (-1) 2).continuous
          htgt).isClosedEmbedding fun u v huv => ?_).isEmbedding
        (hcG.comp (continuous_const.prodMk continuous_id)) ?_ ⟨F, fun x hx => (hF hx).1, hFb⟩
      · exact injective_ovalLoop (by norm_num) (by decide) (φ.symm.injOn (htgt u) (htgt v) huv)
      · rintro _ ⟨u, rfl⟩
        obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hupp.le (mem_image_of_mem _ (mem_image_of_mem _
          (mem_range_self u)))
        refine ⟨v, (hφi _).trans (congrArg E.toBase (hv.trans ?_))⟩
        rw [h1, ← hG0]
        rfl
    have hout : ∀ x, E.toBase (e₁ (Φ.symm x)) ∈ (E.toBase '' V)ᶜ := by
      rintro x ⟨y, hy, hyx⟩
      rw [E.toBase.injective hyx] at hy
      have hVs : MOV.IsSide (M := (reversed X₀).toClosed) V := isSide_of_isBendOff hU
        ⟨ψ, hψ.1, hψ.2.2.2.2, hψ.2.1, hψ.2.2.1, hψ.2.2.2.1⟩
      exact (IsOpen.inter_frontier_eq (BP.isOpen_of_isSide hVs)).le ⟨hy, hmem x⟩
    obtain ⟨F, hF, hFb⟩ := MOV.exists_disc_of_homotopy hcG (fun _ _ _ => hout _) hstart
    refine ⟨F, hF, fun ζ u hu => (hFb ζ u hu).trans ?_⟩
    rw [(curve_modelMultiDiagram hc hdis hδ 2).2]
    exact congrArg (fun x => E.toBase (e₁ (Φ.symm (newMap c x)))) (hG1 u)
  · obtain ⟨F, hF, hFb⟩ := MOV.exists_disc_upper hφ (E.toBase ∘ e ∘ D.curve 2 m) (by
      rw [hφs, range_comp, disjoint_image_iff E.toBase.injective]
      exact hcirc 2 m) (h.placed_base.upper_null m)
    exact ⟨F, fun x hx => (hF hx).1, fun ζ u hu => (hFb ζ u hu).trans
      (congrArg E.toBase (hcurve 2 m u).symm)⟩

end FurtherProofs.ContactClass

end
