/-
Windows have maps of power zero in two or more colours.
-/
import Canon.FoamCategories.Ball.Proofs.MovieMaps
import Canon.Lemmas.FloerLinks.Sweep.Proofs.CarriedWindows

/-!
# Maps of windows

In two or more colours the inputs of the map of a window are proved, so every stage of a window
between drawings has a tangle map of power zero over the disc of the diagrams that is the map of
every movie of the track, and it is the only one up to homotopy.

## Main results

* `FurtherProofs.LasagnaBraid.exists_windowMap`: **windows have maps**.
* `FurtherProofs.LasagnaBraid.isHomotopic_of_windowStage`: **they have one up to homotopy**.
-/

noncomputable section

open GlFoam FoamCat Knot CategoryTheory
open FloerLinks FloerLinks.Sweep
open scoped Manifold

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}

/-- The inputs of the generators and the rigidity of windows and of the values of their steps. -/
private theorem windowInputs (hN : 2 ≤ N) :
    LocalMaps.HasTransport N ∧ LocalMaps.HasWindowRigidity N ∧ LocalMaps.HasMoveGenerators N ∧
      (LocalMaps.HasRoundMovePairs N ∧ LocalMaps.HasRoundMoveRigidity N) ∧
      ∀ ⦃X Y : Canon.DrawnDiagram⦄ (G G' : Canon.LinkCobordism X.link Y.link), G.IsFine →
        G'.IsFine → Canon.LinkCobordism.WindowStep G G' → ∀ φ φ',
          (EventValues.mapTheory N).HasValue G 0 X 1 Y φ →
          (EventValues.mapTheory N).HasValue G' 0 X 1 Y φ' → φ = φ' := by
  have hpos : 0 < N := zero_lt_two.trans_le hN
  have htri := ThirdMove.exists_triangleModel_of_localMaps (ThirdMove.hasLocalMaps_side N).1
  have hC : LocalMaps.HasComparisons N := TraceMatching.hasComparisons N
  have hT : LocalMaps.HasTangleAlgebra N := LocalMaps.hasTangleAlgebra N
  have hL : LocalMaps.HasLocalComparisons N := LocalMaps.hasLocalComparisons hN
  have hTr : LocalMaps.HasTransport N := LocalMaps.hasTransport hN hC hT hL
  have hST : LocalMaps.HasSelfTransport N := LocalMaps.hasSelfTransport hN hC hT hL
  have hMP : LocalMaps.HasMovePowers N := LocalMaps.hasMovePowers hN
  have hmix : LocalMaps.HasMixedTripleEquivs N := LocalMaps.hasMixedTripleEquivs
    (MovePlacement.hasMoveMaps_of_models (MovePlacement.hasMoveModels_of_triangle hpos htri))
    hMP hC hL LocalMaps.hasAdaptedDrawings hT (LocalMaps.hasMissedRigidity hpos) hTr
  have hIC : TangleMaps.HasInterchange N := LocalMaps.hasInterchange LocalMaps.hasApartExchange
  have hOP : LocalMaps.HasOuterPassing N := LocalMaps.hasOuterPassing N
  have hAI : LocalMaps.HasApartInterchange N :=
    LocalMaps.hasApartInterchange LocalMaps.hasApartExchange
  have hQ : LocalMaps.HasComparisonPowers N := LocalMaps.hasComparisonPowers hN
  obtain ⟨hVG, hVR, -⟩ := TopInputs.hasWindowInputs hpos htri hL hT hST hIC hTr hMP hmix hOP
    hAI LocalMaps.hasApartTwinDrawings
  exact ⟨hTr, hVR, hVG, TopInputs.hasRoundMoveInputs hpos htri hL hT hST hIC hTr hMP hmix
      LocalMaps.hasCyclicInsertions hOP (LocalMaps.hasRoundMovePowers hN)
      (LocalMaps.hasRoundMoveDrawings N) hQ,
    TopInputs.eq_of_windowStep hpos htri hL hT hST hIC hTr hMP hmix hOP
      (LocalMaps.hasMorseGenerators hN) hAI LocalMaps.hasApartTwinDrawings hQ
      (LocalMaps.hasSidedGenerators hN)⟩

variable
  {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {a : SameLink.Drawing L} {b : SameLink.Drawing L'} {f : Link.Isotopy L L'}
  {S : LinkCobordism L L'} {c o : ℝ × ℝ} {r ρ : ℝ} {m : ℕ}

set_option maxHeartbeats 1000000 in
-- all inputs of the map of a window are put in
/-- **Windows have maps**: a tangle map of power zero that is the map of the movie of every
track. -/
theorem exists_windowMap (hN : 2 ≤ N) (hw : IsWindowStage a b f S c r o ρ m) :
    ∃ F : GradedChainMap N a.diagram b.diagram 0,
      TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m F ∧ LocalMaps.IsPowerNormal 0 F ∧
        ∀ S' : LinkCobordism L L', S'.IsTrackOf f →
          IsMovieMap N k a.toDrawnLink b.toDrawnLink S' (F.homologyMap k) := by
  have hpos : 0 < N := zero_lt_two.trans_le hN
  obtain ⟨hTr, hVR, hVG, ⟨hRP, hRR⟩, hwindow⟩ := windowInputs hN
  have hC : LocalMaps.HasComparisons N := TraceMatching.hasComparisons N
  have hT : LocalMaps.HasTangleAlgebra N := LocalMaps.hasTangleAlgebra N
  have hL : LocalMaps.HasLocalComparisons N := LocalMaps.hasLocalComparisons hN
  have hA : LocalMaps.HasAdaptedDrawings := LocalMaps.hasAdaptedDrawings
  have hR : LocalMaps.HasMissedRigidity N := LocalMaps.hasMissedRigidity hpos
  have hMR : LocalMaps.HasMorseRigidity N := LocalMaps.hasMorseRigidity hA hpos
  have hd := LocalMaps.isLawfulData hC hL hA LocalMaps.hasCarriers hR
  have hc := LocalMaps.isLocalClosed hC hL hA hT LocalMaps.hasCarriers hR
  have he := LocalMaps.hasEventMaps hC hTr (LocalMaps.hasMorseGenerators hN) hMR hVG hVR
  have hev : MovieUnique.HasEventValues k (EventValues.mapTheory N) (LocalMaps.read hC) :=
    EventValues.hasEventValues hd he hc hL (LocalMaps.hasMoveLocal hC hTr hRP hRR)
      (EventValues.hasRounding N k) (EventValues.hasStableMap_flat hd hL
        (LocalMaps.hasMorseLocal hC hTr hMR) (EventValues.hasMorseDecomposition hN))
  obtain ⟨F, hF, hp, hS⟩ :=
    hw.exists_map hd he hc hC hVR hwindow hev (TwoColours.hasOneMovieMap (k := k) hN)
  revert F hF hp hS
  generalize hdeg : (1 - (N : ℤ)) * 0 = d
  obtain rfl : d = 0 := by rw [← hdeg, mul_zero]
  exact fun F hF hp hS => ⟨F, hF, hp, hS⟩

set_option maxHeartbeats 1000000 in
-- the diagrams of the drawings and of their read links are compared
/-- **Windows have one map up to homotopy**: tangle maps of power zero over the disc are
homotopic. -/
theorem isHomotopic_of_windowStage (hN : 2 ≤ N) (hw : IsWindowStage a b f S c r o ρ m)
    {F G : GradedChainMap N a.diagram b.diagram 0}
    (hF : TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m F) (hFp : LocalMaps.IsPowerNormal 0 F)
    (hG : TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m G) (hGp : LocalMaps.IsPowerNormal 0 G) :
    FoamKom.IsHomotopic F G := by
  obtain ⟨hTr, hVR, -⟩ := windowInputs hN
  have hC : LocalMaps.HasComparisons N := TraceMatching.hasComparisons N
  obtain ⟨Φ, htr⟩ := hw.traced
  obtain ⟨hX, hY⟩ := EventValues.isSliceAt_ends zero_lt_one S.toSlab.isPart_self
    (X := a.toDrawnLink) (Y := b.toDrawnLink)
  obtain ⟨K⟩ := hw.column.exists_columnCut hX hY (MovieUnique.placed a.toDrawnLink).drawing
    (MovieUnique.placed b.toDrawnLink).drawing
  have hrest := fun τ hτ x hx => StageWindows.mem_toSlab_iff_of_resting (X := a.toDrawnLink)
    (Y := b.toDrawnLink) (S := S) hw.rest (τ := τ) hτ x hx
  have hreg : ∀ p ∈ S.toSlab.carrier, p.2 ∈ Set.Icc (0 : ℝ) 1 → ¬ S.toSlab.IsCriticalPoint p :=
    fun p hp hpt => EventValues.not_isCriticalPoint_of_isPart (X := a.toDrawnLink)
      (Y := b.toDrawnLink) htr zero_lt_one S.toSlab.isPart_self hp hpt
  have hrigid : LocalMaps.IsRigidColumn N K 0 := hVR hw.column
    (StageWindows.isIsotopyWindow_of_isColumn hw.column hreg hw.start hw.final)
    (.inr ⟨rfl, rfl, hrest⟩) hX hY K
  have hsec := StageWindows.sectionsAdapted_of_resting hw.column hrest K
    (A := LocalMaps.ofDrawnLink a.toDrawnLink) (B := LocalMaps.ofDrawnLink b.toDrawnLink) hw.radius_pos hw.agree
    hw.rim_start hw.rim_final hw.chart_start hw.chart_final hw.eqOn
  -- read in the placed drawings both are the local morphism of the column
  suffices key : ∀ F G : GradedChainMap N a.diagram b.diagram ((1 - (N : ℤ)) * 0),
      TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m F → LocalMaps.IsPowerNormal 0 F →
      TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m G → LocalMaps.IsPowerNormal 0 G →
      FoamKom.IsHomotopic F G by
    revert key
    generalize hdeg : (1 - (N : ℤ)) * 0 = d
    obtain rfl : d = 0 := by rw [← hdeg, mul_zero]
    exact fun key => key F G hF hFp hG hGp
  intro F G hF hFp hG hGp
  have hloc : ∀ H : GradedChainMap N a.diagram b.diagram ((1 - (N : ℤ)) * 0),
      TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m H → LocalMaps.IsPowerNormal 0 H →
      LocalMaps.loc N K 0 (EventValues.pullMap hC (X := a.toDrawnLink) (Y := b.toDrawnLink) H) :=
    fun H hH hHp => by
      refine LocalMaps.loc_of_pair hTr hw.column hX hY hsec hH hHp
        (LocalMaps.isComparison_comparisonIso hC
          (MovieUnique.placed a.toDrawnLink).drawing.generic _ _)
        (LocalMaps.isComparison_comparisonIso hC
          (MovieUnique.placed b.toDrawnLink).drawing.generic _ _) ?_
      simp only [EventValues.pullMap, LocalMaps.read, Category.assoc]
      erw [Iso.inv_hom_id, Category.comp_id]
      rfl
  have e := LocalMaps.eq_of_isRigidColumn hC hw.column hX hY hrigid (hloc F hF hFp) (hloc G hG hGp)
  refine (FoamKom.homMk_eq_iff (X := ⟨a.diagram⟩) (Y := ⟨b.diagram⟩)).1 ?_
  simpa only [EventValues.pullMap, Iso.cancel_iso_hom_left, Iso.cancel_iso_inv_right] using e

end FurtherProofs.LasagnaBraid

end
