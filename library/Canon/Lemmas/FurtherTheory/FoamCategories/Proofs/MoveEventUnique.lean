/-
Two maps of one Reidemeister move between drawn links are homotopic.
-/
import Canon.FoamCategories.Ball.Proofs.ApartExchange
import Canon.FoamCategories.Ball.Proofs.Insertions.HasCyclicInsertions
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.RimSteps
import Canon.FoamCategories.Ball.Proofs.MixedTriples
import Canon.FoamCategories.Ball.Proofs.MorseGenerators
import Canon.FoamCategories.Ball.Proofs.OuterPassing
import Canon.FoamCategories.Ball.Proofs.RoundMoves.RoundMoveDrawings
import Canon.FoamCategories.Ball.Proofs.Rounding
import Canon.FoamCategories.Ball.Proofs.TangleAlgebra.Algebra
import Canon.FoamCategories.Ball.Proofs.TopInputs
import Canon.FoamCategories.Ball.Proofs.Transport.Enlarged
import Canon.Lemmas.FurtherProofs.StagedLoops.StandingMoves

/-!
# Uniqueness of the maps of moves between drawn links

Let a cobordism between drawn links be a Reidemeister move over a disc.  After a motion of the
plane that rounds the disc, every tangle map over it with the power of degree zero is the one local
morphism of a column about it.  So the maps of the move are homotopic, when there are at least two
pigments, for third moves too, and so are all these tangle maps.

## Main results

* `FurtherTheory.isHomotopic_of_isTangleMap`: **tangle maps over the disc of a move with the power
  of degree zero are homotopic to the map of the move.**
* `FurtherTheory.isHomotopic_of_isTracedBy`: **the maps of one move are homotopic.**
-/

noncomputable section

open CategoryTheory Set FoamCat FloerLinks
open scoped Manifold ContDiff

namespace FurtherTheory

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

open Canon.LinkCobordism in
/-- A tangle map over the disc of a round move with the power of degree zero is homotopic to the
map of the move. -/
theorem isHomotopic_of_isRoundMove (hN : 2 ≤ N) {X Y : DrawnLink}
    {E : Knot.LinkCobordism X.link Y.link} {U : Set (ℝ × ℝ)}
    {F H : GradedChainMap N X.diagram Y.diagram 0} {c : ℝ × ℝ} {r₀ r₁ : ℝ}
    (h : EventValues.IsRoundMove X Y E U F c r₀ r₁) {m : ℕ} (hH : TangleMaps.IsTangleMap U m H)
    (hHp : LocalMaps.IsPowerNormal 0 H) : FoamKom.IsHomotopic F H := by
  have hpos : 0 < N := zero_lt_two.trans_le hN
  have htri := ThirdMove.exists_triangleModel_of_localMaps (ThirdMove.hasLocalMaps_side N).1
  have hC : LocalMaps.HasComparisons N := TraceMatching.hasComparisons N
  have hQ : LocalMaps.HasComparisonPowers N := LocalMaps.hasComparisonPowers hN
  have hT : LocalMaps.HasTangleAlgebra N := LocalMaps.hasTangleAlgebra N
  have hL : LocalMaps.HasLocalComparisons N := LocalMaps.hasLocalComparisons hN
  have hTr : LocalMaps.HasTransport N := LocalMaps.hasTransport hN hC hT hL
  have hOP : LocalMaps.HasOuterPassing N := LocalMaps.hasOuterPassing N
  have hRD : LocalMaps.HasRoundMoveDrawings N := LocalMaps.hasRoundMoveDrawings N
  obtain ⟨-, hRR⟩ := TopInputs.hasRoundMoveInputs hpos htri hL hT
    (LocalMaps.hasSelfTransport hN hC hT hL) (LocalMaps.hasInterchange LocalMaps.hasApartExchange)
    hTr (LocalMaps.hasMovePowers hN) (LocalMaps.hasMixedTripleEquivs
      (MovePlacement.hasMoveMaps_of_models (MovePlacement.hasMoveModels_of_triangle hpos htri))
      (LocalMaps.hasMovePowers hN) hC hL LocalMaps.hasAdaptedDrawings hT
      (LocalMaps.hasMissedRigidity hpos) hTr)
    LocalMaps.hasCyclicInsertions hOP (LocalMaps.hasRoundMovePowers hN) hRD hQ
  obtain ⟨hX, hY⟩ := EventValues.isSliceAt_ends zero_lt_one E.toSlab.isPart_self
  have hgen : (MovieUnique.placed X).link.IsGeneric := (MovieUnique.placed X).drawing.generic
  obtain ⟨r, hr, hrim⟩ := hgen.exists_cleanRadius c h.radius_nonneg h.radius_lt
  have hr₀ := h.radius_nonneg
  have hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∉ Canon.roundDisc c r₀ →
      ((x, t) ∈ E.toSlab.carrier ↔ x ∈ (MovieUnique.placed X).link.image) := by
    intro t ht x hx
    have hm := h.rest t ht x fun hin => hx (h.subset hin)
    refine Iff.trans ⟨fun hz => hm.1 hz.1, fun hz => ⟨hm.2 hz, ht.1, ht.2⟩⟩ ?_
    exact (Set.ext_iff.1 (Knot.Link.image_toPeriodOne X.link) x).symm
  have hcol : E.toSlab.IsColumn c r 0 1 := isColumn_of_resting (hr₀.trans_lt hr.1) zero_lt_one
    subset_rfl (isClosed_le (by fun_prop) continuous_const : IsClosed (Canon.roundDisc c r₀))
    (fun x hx => lt_of_le_of_lt (show (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ r₀ ^ 2 from hx)
      (pow_lt_pow_left₀ hr.1 hr₀ two_ne_zero))
    hrest hgen (hX.isGenericOver_of_drawing (MovieUnique.placed X).drawing)
    (hY.isGenericOver_of_drawing (MovieUnique.placed Y).drawing) hrim
  obtain ⟨K⟩ := hcol.exists_columnCut hX hY (MovieUnique.placed X).drawing
    (MovieUnique.placed Y).drawing
  -- every such map is a local morphism of the column
  have hloc : ∀ {H : GradedChainMap N X.diagram Y.diagram 0} {m : ℕ},
      TangleMaps.IsTangleMap U m H → LocalMaps.IsPowerNormal 0 H →
      LocalMaps.loc N K 0 (EventValues.pullMap hC H) := by
    intro H m hH hHp
    obtain ⟨A, B, o, ρ, m, hs, f, α, β, hf, hp, hα, hβ, e⟩ := LocalMaps.exists_pair_of_isTangleMap
      hC hQ hT hOP hRD h hH hHp E.toSlab K hr hcol E.toSlab.isPart_self
    refine LocalMaps.loc_of_pair hTr hcol hX hY hs hf hp
      ((LocalMaps.isComparison_comparisonIso hC (MovieUnique.placed X).drawing.generic _ _).trans
        hα)
      ((LocalMaps.isComparison_comparisonIso hC (MovieUnique.placed Y).drawing.generic _ _).trans
        hβ) ?_
    simp only [EventValues.pullMap, LocalMaps.read, Category.assoc]
    erw [Iso.inv_hom_id_assoc, e]
    rfl
  obtain ⟨n, hF⟩ := TangleMaps.IsTangleMap.exists_of_isReidemeisterMap h.isMap
  have e := LocalMaps.eq_of_isRigidColumn hC hcol hX hY
    (hRR X Y E U F c r₀ r₁ h E.toSlab K hr hcol E.toSlab.isPart_self)
    (hloc hF (LocalMaps.isPowerNormal_of_isReidemeisterMap hN h.isMap)) (hloc hH hHp)
  simp only [EventValues.pullMap, Iso.cancel_iso_hom_left, Iso.cancel_iso_inv_right] at e
  exact FoamKom.homMk_eq_iff.1 e

/-- **Tangle maps over the disc of a move with the power of degree zero are homotopic to the map
of the move.**  The cobordism is the trace of links that rest outside the disc and have regular
projections at all times but one. -/
theorem isHomotopic_of_isTangleMap (hN : 2 ≤ N) {X Y : DrawnLink}
    {E : Knot.LinkCobordism X.link Y.link} {U : Set (ℝ × ℝ)}
    {F H : GradedChainMap N X.diagram Y.diagram 0} (hF : IsReidemeisterMap U F) {n : ℕ}
    (hH : TangleMaps.IsTangleMap U n H) (hHp : LocalMaps.IsPowerNormal 0 H)
    {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
    {t₀ : ℝ} (htr : IsTracedBy X Y E Φ) (heq : EqOn X.chart Y.chart (interior U)ᶜ)
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t₀ → ∃ P : Diagram.PlaneDiagram X.numComponents,
      P.IsProjectionOf (Φ t)) : FoamKom.IsHomotopic F H := by
  obtain ⟨m, na, nk, nk', _, _, _, hag, -, hshape, -⟩ := hF.exists_pieces
  obtain ⟨c, r₀, r₁, Θ, hr₀, hlt, hΘ, hKR, hcross, hvert, hstub, hleave, hconn⟩ :=
    EventValues.exists_rounding_motion hag.1 hag.2.1 hag.2.2.1 hag.2.2.2.2.2.1 (I := univ)
      fun i _ => EventValues.exists_outside X.draws hshape i
  obtain ⟨G, g, -, -, hg, hgΘ, -, hproj, hz⟩ := EventValues.exists_spaceMotion hΘ
  have hdX := EventValues.draws_moved X.draws hΘ hg hgΘ hproj hz 1
  have hdY := EventValues.draws_moved Y.draws hΘ hg hgΘ hproj hz 1
  obtain ⟨E', hE'⟩ := E.exists_spaceMap (G 1) (L₀' := X.link.mapDiffeo (G 1))
    (L₁' := Y.link.mapDiffeo (G 1)) (fun _ _ => rfl) (fun _ _ => rfl)
  have hmem : ∀ x t, (x, t) ∈ E'.carrier ↔ ((G 1).symm x, t) ∈ E.carrier := fun x t => by
    rw [hE']
    exact ⟨fun ⟨p, hp, e⟩ => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (G 1 p.1, p.2) = (x, t) from e)
        rwa [Diffeomorph.symm_apply_apply],
      fun hp => ⟨_, hp, Prod.ext (Diffeomorph.apply_symm_apply _ _) rfl⟩⟩
  let X' : DrawnLink := ⟨X.diagram, X.uncoloured, X.apart, X.numComponents, _, _, hdX⟩
  let Y' : DrawnLink := ⟨Y.diagram, Y.uncoloured, Y.apart, Y.numComponents, _, _, hdY⟩
  obtain ⟨s₀, s₁, hs₀, hs, hs₁, hclean⟩ := Canon.Link.exists_cleanRadii
    (MovieUnique.placed X').drawing.generic (MovieUnique.placed Y').drawing.generic c hr₀ hlt
  have hmono : ∀ {x : ℝ × ℝ} {u v : ℝ}, 0 ≤ u → u ≤ v →
      x ∈ Canon.roundDisc c u → x ∈ Canon.roundDisc c v :=
    fun hu huv hx => le_trans hx (pow_le_pow_left₀ hu huv 2)
  have h01 : 0 ≤ s₁ := hr₀.trans (hs₀.trans hs).le
  exact isHomotopic_of_isRoundMove (X := X') (Y := Y') hN
    (EventValues.isRoundMove_moved hF htr heq hrest hreg (hr₀.trans hs₀.le) hs hΘ
      (fun x hx => hmono hr₀ hs₀.le (hKR x hx))
      (fun i p hp hpU hin => hcross i p hp hpU (hmono h01 hs₁.le hin))
      (fun e he hin => hvert e he (hmono h01 hs₁.le hin))
      (fun e q hq hin => hstub e q hq (hmono h01 hs₁.le hin))
      (fun i => (hleave i (mem_univ i)).imp fun θ hθ hin => hθ (hmono h01 hs₁.le hin))
      (fun r hr => hconn r ⟨hs₀.trans hr.1, hr.2.trans hs₁⟩) hgΘ hproj hz
      (hdX := hdX) (hdY := hdY) rfl rfl rfl rfl hclean hmem) hH hHp

/-- **The maps of one move between drawn links are homotopic.**  The cobordism is the trace of
links that rest outside the disc of the move and have regular projections at all times but one. -/
theorem isHomotopic_of_isTracedBy (hN : 2 ≤ N) {X Y : DrawnLink}
    {E : Knot.LinkCobordism X.link Y.link} {U : Set (ℝ × ℝ)}
    {F F' : GradedChainMap N X.diagram Y.diagram 0} (hF : IsReidemeisterMap U F)
    (hF' : IsReidemeisterMap U F')
    {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
    {t₀ : ℝ} (htr : IsTracedBy X Y E Φ) (heq : EqOn X.chart Y.chart (interior U)ᶜ)
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t₀ → ∃ P : Diagram.PlaneDiagram X.numComponents,
      P.IsProjectionOf (Φ t)) : FoamKom.IsHomotopic F F' :=
  have ⟨_, h⟩ := TangleMaps.IsTangleMap.exists_of_isReidemeisterMap hF'
  isHomotopic_of_isTangleMap hN hF h (LocalMaps.isPowerNormal_of_isReidemeisterMap hN hF') htr heq
    hrest hreg

end FurtherTheory

end
