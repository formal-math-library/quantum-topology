/-
The maps of the moves of a link diagram are unique up to homotopy, third moves included.
-/
import Canon.FoamCategories.Ball.Proofs.ApartExchange
import Canon.FoamCategories.Ball.Proofs.Insertions.HasCyclicInsertions
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.RimSteps
import Canon.FoamCategories.Ball.Proofs.MixedTriples
import Canon.FoamCategories.Ball.Proofs.MorseGenerators
import Canon.FoamCategories.Ball.Proofs.RoundMoves.RoundMoveDrawings
import Canon.FoamCategories.Ball.Proofs.TangleAlgebra.Algebra
import Canon.FoamCategories.Ball.Proofs.TopInputs
import Canon.FoamCategories.Ball.Proofs.Transport.Enlarged
import Canon.Lemmas.FurtherTheory.FoamCategories.ReidemeisterUnique
import Canon.Lemmas.FurtherProofs.StagedLoops.StandingMoves

/-!
# Uniqueness of the maps of moves of link diagrams

Let the first diagram of a move be that of a link.  If its part in the disc has no crossings, or is
that of a third move, tangle maps over the disc from it to itself are told by the power of their
root value: after a motion of the plane that rounds the disc, the arcs of the link over it descend
or make a cyclic triangle, so the link is rigid there.  One map of the move followed by an inverse
of another is such a tangle map.  So any two maps of the move are homotopic.

## Main results

* `FurtherTheory.isHomotopic_of_isTangleMap_self`: tangle maps of a link diagram to itself.
* `FurtherTheory.isHomotopic_of_drawnLink`: **the maps of a move of a link diagram are homotopic.**
-/

noncomputable section

open CategoryTheory Set FoamCat FloerLinks
open scoped Manifold ContDiff

namespace FurtherTheory

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {U : Set (ℝ × ℝ)} {m a k : ℕ}

/-- A link agrees with itself. -/
private theorem agreesOn_self (L : Canon.Link) (Ω : Set (ℝ × ℝ)) : L.AgreesOn L Ω := by
  refine ⟨fun _ _ => Iff.rfl, fun i s _ j t h => ⟨1, one_pos, ?_⟩⟩
  obtain ⟨rfl, n, rfl⟩ := L.eq_imp _ _ _ _ h
  have hper : (fun u => L.curve j (u + n)) = L.curve j :=
    funext fun u => by simpa using (L.periodic j).int_mul n u
  rw [one_smul, ← deriv_comp_add_const, hper]

/-- Tangle maps of degree zero from a link diagram to itself over a disc that the placement takes
into a round one are homotopic if they have the power of degree zero. -/
theorem isHomotopic_of_isTangleMap_round (hN : 2 ≤ N) {X : DrawnLink} {c : ℝ × ℝ} {r₀ r₁ : ℝ}
    (hs : IsMoveShape X.diagram U m a k) (hk : k = 0 ∨ a = 3 ∧ k = 3) (h₀ : 0 ≤ r₀) (h : r₀ < r₁)
    (hsub : ∀ x ∈ U, X.chart x ∈ Canon.roundDisc c r₀)
    (hcross : ∀ i p, Placement.IsCrossPoint X.diagram i p → p ∉ U →
      X.chart p ∉ Canon.roundDisc c r₁)
    (hvert : ∀ e, X.diagram.tail e ∉ U → X.chart (X.diagram.tail e) ∉ Canon.roundDisc c r₁)
    (hstub : ∀ e, ∀ q ∈ segment ℝ (X.diagram.tail e) (X.diagram.head e),
      X.chart q ∈ Canon.roundDisc c r₁ →
        (segment ℝ (X.diagram.tail e) (X.diagram.head e) ∩ U).Nonempty)
    (hconn : ∀ r ∈ Ioo r₀ r₁, ∀ e, IsPreconnected
      (segment ℝ (X.diagram.tail e) (X.diagram.head e) ∩ {q | X.chart q ∈ Canon.roundDisc c r}))
    {H H' : GradedChainMap N X.diagram X.diagram 0} (hH : TangleMaps.IsTangleMap U m H)
    (hH' : TangleMaps.IsTangleMap U m H') (hp : LocalMaps.IsPowerNormal 0 H)
    (hp' : LocalMaps.IsPowerNormal 0 H') : FoamKom.IsHomotopic H H' := by
  have hpos : 0 < N := zero_lt_two.trans_le hN
  have htri := ThirdMove.exists_triangleModel_of_localMaps (ThirdMove.hasLocalMaps_side N).1
  have hC : LocalMaps.HasComparisons N := TraceMatching.hasComparisons N
  have hQ : LocalMaps.HasComparisonPowers N := LocalMaps.hasComparisonPowers hN
  have hT : LocalMaps.HasTangleAlgebra N := LocalMaps.hasTangleAlgebra N
  have hL : LocalMaps.HasLocalComparisons N := LocalMaps.hasLocalComparisons hN
  have hTr : LocalMaps.HasTransport N := LocalMaps.hasTransport hN hC hT hL
  have hST : LocalMaps.HasSelfTransport N := LocalMaps.hasSelfTransport hN hC hT hL
  have hIC : TangleMaps.HasInterchange N := LocalMaps.hasInterchange LocalMaps.hasApartExchange
  have hMP : LocalMaps.HasMovePowers N := LocalMaps.hasMovePowers hN
  have hmix : LocalMaps.HasMixedTripleEquivs N := LocalMaps.hasMixedTripleEquivs
    (MovePlacement.hasMoveMaps_of_models (MovePlacement.hasMoveModels_of_triangle hpos htri))
    hMP hC hL LocalMaps.hasAdaptedDrawings hT (LocalMaps.hasMissedRigidity hpos) hTr
  obtain ⟨hU, -, hne, -, -, hfit, -⟩ := id hH.1
  have gX := (MovieUnique.placed X).drawing.generic
  obtain ⟨r, hr, hrim⟩ := gX.exists_cleanRadius c h₀ h
  have hr0 : 0 < r := h₀.trans_lt hr.1
  have hbig : ∀ {x : ℝ × ℝ}, x ∈ Canon.roundDisc c r₀ → x ∈ Canon.roundDisc c r := fun hx =>
    le_trans hx (pow_le_pow_left₀ h₀ hr.1.le 2)
  have hsmall : ∀ {x : ℝ × ℝ}, x ∈ Canon.roundDisc c r → x ∈ Canon.roundDisc c r₁ := fun hx =>
    le_trans hx (pow_le_pow_left₀ hr0.le hr.2.le 2)
  -- the arcs over the disc descend or make a cyclic triangle, so the link is rigid there
  have hrigid : LocalMaps.IsRigidSlice N (MovieUnique.placed X) c r := by
    rcases EventValues.exists_descendingArcs_or_cyclicArcs X.draws hU hne hfit hs hk gX hr0
      (image_subset_iff.2 fun x hx => hbig (hsub x hx))
      (fun i p hp hpU hin => hcross i p hp hpU (hsmall hin))
      (fun e he hin => hvert e he (hsmall hin)) hrim with ⟨l, ⟨A⟩⟩ | ⟨l, ⟨A⟩⟩
    · exact TopInputs.isRigidSlice_of_descendingArcs hpos htri hL hT hST hIC hTr hMP hmix A
    · exact LocalMaps.isRigidSlice_of_cyclicArcs hC hL LocalMaps.hasAdaptedDrawings hT
        (LocalMaps.hasMissedRigidity hpos) hST hIC (LocalMaps.hasRenumberEquivs N)
        LocalMaps.hasApartDrawings (TopInputs.hasMoveEquivs hpos htri hL hT hTr hMP hmix)
        LocalMaps.hasInsertions LocalMaps.hasStraightenings LocalMaps.hasNestedDrawings
        (LocalMaps.hasCrossinglessRigidity hpos) LocalMaps.hasCyclicInsertions A
  -- the diagram is redrawn outside the disc
  have hcr := LocalMaps.crossesRim_of_hasCleanRim hr0 hrim
  obtain ⟨A, B, o, ρ, m₁, hρ, hUo, hAB, hA, -, himg, -, hagU, hXA, -, hch, -⟩ :=
    RoundMoves.exists_straightenedPair (X := X) (Y := X) hH.1 (fun _ _ => rfl) (fun x hx => by
      rw [← X.chart.preimage_interior, mem_preimage,
        MorseFlat.mem_interior_iff_discFun hcr.radius_pos.ne']
      have h : (_ - c.1) ^ 2 + (_ - c.2) ^ 2 ≤ r₀ ^ 2 := hsub x hx
      simp only [MorseFlat.discFun]
      nlinarith [pow_lt_pow_left₀ hr.1 h₀ two_ne_zero])
    ⟨fun e he h => hvert e he (hsmall h), fun i p hp hpU h => hcross i p hp hpU (hsmall h)⟩
    (fun e ⟨q, hq, hqV⟩ => hstub e q hq (hsmall hqV)) (hconn r hr) gX gX hcr hcr
    (agreesOn_self _ _)
  have hag₁ : AgreeOutside A.diagram A.diagram U m₁ := hagU.trans hagU.symm
  have hag₂ : AgreeOutside A.diagram A.diagram (Canon.roundDisc o ρ) m₁ := hAB.trans hAB.symm
  have key : ∀ {H : GradedChainMap N X.diagram X.diagram 0}, TangleMaps.IsTangleMap U m H →
      LocalMaps.IsPowerNormal 0 H →
      ∃ (f : GradedChainMap N A.diagram A.diagram ((1 - (N : ℤ)) * 0))
        (α β : (LocalMaps.ofDrawnLink X).kom N ⟶ A.kom N),
        TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m₁ f ∧ LocalMaps.IsPowerNormal 0 f ∧
          LocalMaps.IsComparison (LocalMaps.ofDrawnLink X) A α ∧
          LocalMaps.IsComparison (LocalMaps.ofDrawnLink X) A β ∧
          FoamKom.homMk (X := ⟨X.diagram⟩) (Y := ⟨X.diagram⟩) H ≫ β = α ≫ FoamKom.homMk f := by
    rintro H ⟨hag, tf, hlf, htf⟩ hHp
    obtain ⟨f, hf⟩ := htf A.diagram A.diagram m₁ hag₁ hXA hXA
    obtain ⟨hfp, α, β, hα, hβ, e⟩ := LocalMaps.exists_comparisons_of_redrawn hC hQ
      (LocalMaps.hasOuterPassing N) hag hag₁ hXA hXA hch hch (fun _ _ => rfl) (fun _ _ => rfl) htf
      hlf hHp hf
    obtain ⟨f', hf', hfp', e'⟩ := LocalMaps.exists_recast (mul_zero (1 - (N : ℤ))).symm rfl
      (hT.enlarge (fun z hz => interior_subset (hUo hz)) le_rfl hag₂
        (.of_sameInside hag₁ hXA hXA htf hf)) hfp
    exact ⟨f', α, β, hf', hfp', hα, hβ, by rw [e', e]⟩
  obtain ⟨f, α, β, hf, ⟨p, hp₂, hfn, -⟩, hα, hβ, e⟩ := key hH hp
  obtain ⟨f', α', β', hf', ⟨p', hp₂', hfn', -⟩, hα', hβ', e'⟩ := key hH' hp'
  obtain rfl : p = p' := by omega
  obtain rfl := hC.unique gX hα hα'
  obtain rfl := hC.unique gX hβ hβ'
  have hff : FoamKom.homMk (X := A.kom N) (Y := A.kom N) f = FoamKom.homMk f' :=
    FoamKom.homMk_eq_iff.2 (hrigid A o ρ m₁ ⟨hρ, hag₂, hA, hA, himg, himg, fun i => i.elim,
      fun i => i.elim⟩ p f f' hf hf' hfn hfn')
  obtain ⟨γ, hγ⟩ := hC.exists_comparison gX A (LocalMaps.ofDrawnLink X)
  have hβγ : β ≫ γ = 𝟙 _ := hC.unique gX (hβ.trans hγ) (.refl _)
  refine FoamKom.homMk_eq_iff.1 (?_ : FoamKom.homMk (X := (LocalMaps.ofDrawnLink X).kom N)
    (Y := (LocalMaps.ofDrawnLink X).kom N) H = FoamKom.homMk H')
  have e₁ : FoamKom.homMk (X := (LocalMaps.ofDrawnLink X).kom N)
      (Y := (LocalMaps.ofDrawnLink X).kom N) H ≫ β = FoamKom.homMk H' ≫ β := by
    refine Eq.trans e (Eq.trans ?_ e'.symm)
    exact congrArg _ hff
  simpa only [Category.assoc, hβγ, Category.comp_id] using congrArg (· ≫ γ) e₁

/-- **Tangle maps of a link diagram to itself** over a disc with no crossings, or with those of a
third move, are homotopic if they have the power of degree zero. -/
theorem isHomotopic_of_isTangleMap_self (hN : 2 ≤ N) {X : DrawnLink}
    (hs : IsMoveShape X.diagram U m a k) (hk : k = 0 ∨ a = 3 ∧ k = 3)
    {H H' : GradedChainMap N X.diagram X.diagram 0} (hH : TangleMaps.IsTangleMap U m H)
    (hH' : TangleMaps.IsTangleMap U m H') (hp : LocalMaps.IsPowerNormal 0 H)
    (hp' : LocalMaps.IsPowerNormal 0 H') : FoamKom.IsHomotopic H H' := by
  obtain ⟨hU, hUc, hne, -, -, hfit, -⟩ := id hH.1
  obtain ⟨c, r₀, r₁, Θ, hr₀, hlt, hΘ, hKR, hcross, hvert, hstub, -, hconn⟩ :=
    EventValues.exists_rounding_motion hU hUc hne hfit (I := ∅) fun i hi => hi.elim
  obtain ⟨G, g, -, -, hg, hgΘ, -, hproj, hz⟩ := EventValues.exists_spaceMotion hΘ
  have hd := EventValues.draws_moved X.draws hΘ hg hgΘ hproj hz 1
  have hchart : ∀ x, (X.chart.trans (g 1)) x = Θ 1 (X.chart x) := fun x => hgΘ 1 (X.chart x)
  refine isHomotopic_of_isTangleMap_round (X := ⟨X.diagram, X.uncoloured, X.apart,
    X.numComponents, _, _, hd⟩) (c := c) (r₀ := r₀) (r₁ := r₁) hN hs hk hr₀ hlt ?_ ?_ ?_ ?_ ?_ hH
    hH' hp hp'
  · exact fun x hx => (hchart x).symm ▸ hKR _ (mem_image_of_mem _ hx)
  · exact fun i p hp hpU => (hchart p).symm ▸ hcross i p hp hpU
  · exact fun e he => (hchart _).symm ▸ hvert e he
  · exact fun e q hq hin => hstub e q hq (hchart q ▸ hin)
  · intro r hr e
    have := hconn r hr e
    simpa only [hchart] using this

/-- **The maps of a move of a link diagram are homotopic**, whichever move it is.  In the disc the
strands of the second diagram reach the rim only in their ends. -/
theorem isHomotopic_of_drawnLink (hN : 2 ≤ N) {X : DrawnLink} {D : GlFoam.DrawnDiagram}
    {f f' : GradedChainMap N X.diagram D 0} (hf : IsReidemeisterMap U f)
    (hf' : IsReidemeisterMap U f') (hrim : TouchesRimAtEnds D U) : FoamKom.IsHomotopic f f' := by
  by_cases hne : X.diagram.numCrossings = D.numCrossings
  swap
  · exact isHomotopic_of_isReidemeisterMap hN hne hf hf'
  obtain ⟨m, a, k, k', g, tf, tg, hA, hkind, hs, hs', hfl, -, -, ht, -⟩ := hf.exists_pieces
  obtain ⟨n, b, l, l', g', tf', tg', hA', hkind', hn, hn', hfl', hgl', hinv, ht', -⟩ :=
    hf'.exists_pieces
  have e₁ := hs.1
  have e₂ := hs'.1
  have e₃ := hn.1
  have e₄ := hn'.1
  have hk : a = 3 ∧ k = 3 := by
    rcases hkind with h | h | h | h | h <;> omega
  obtain rfl : m = n := by
    rcases hkind' with h | h | h | h | h <;> omega
  have hD := hA.2.2.2.2.1
  have hT : LocalMaps.HasTangleAlgebra N := LocalMaps.hasTangleAlgebra N
  have hg' : TangleMaps.IsTangleMap U m g' := ⟨hA'.symm, tg', hgl', fun E E' m' hE hs hs' =>
    let ⟨_, G, _, hG, _⟩ := ht' E' E m' hE.symm hs' hs
    ⟨G, hG⟩⟩
  have hfT : TangleMaps.IsTangleMap U m f := ⟨hA, tf, hfl, fun E E' m' hE hs hs' =>
    let ⟨F, _, hF, _⟩ := ht E E' m' hE hs hs'
    ⟨F, hF⟩⟩
  have hfT' : TangleMaps.IsTangleMap U m f' := ⟨hA', tf', hfl', fun E E' m' hE hs hs' =>
    let ⟨F, _, hF, _⟩ := ht' E E' m' hE hs hs'
    ⟨F, hF⟩⟩
  have hp := LocalMaps.isPowerNormal_of_isReidemeisterMap hN hf
  have hp' := LocalMaps.isPowerNormal_of_isReidemeisterMap hN hf'
  have hq := hp'.inverse X.uncoloured hinv
  have hcomp : FoamKom.IsHomotopic (FoamKom.compose f g') (FoamKom.compose f' g') :=
    isHomotopic_of_isTangleMap_self hN hs (.inr hk) (hT.compose hrim hfT hg')
      (hT.compose hrim hfT' hg') (hp.compose hD X.uncoloured (.inl rfl) hq)
      (hp'.compose hD X.uncoloured (.inl rfl) hq)
  let A : FoamKom N := ⟨X.diagram⟩
  let B : FoamKom N := ⟨D⟩
  obtain ⟨-, e⟩ := FoamKom.homMk_comp_of_isHomotopyInverse (X := A) (Y := B) hinv
  have hc : (FoamKom.homMk f : A ⟶ B) ≫ (FoamKom.homMk g' : B ⟶ A) =
      (FoamKom.homMk f' : A ⟶ B) ≫ (FoamKom.homMk g' : B ⟶ A) := by
    rw [← FoamKom.homMk_compose, ← FoamKom.homMk_compose]
    exact FoamKom.homMk_eq_iff.2 hcomp
  refine FoamKom.homMk_eq_iff.1 (?_ : (FoamKom.homMk f : A ⟶ B) = FoamKom.homMk f')
  simpa only [Category.assoc, e, Category.comp_id] using
    congrArg (· ≫ (FoamKom.homMk f' : A ⟶ B)) hc

end FurtherTheory

end
