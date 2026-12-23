/-
The windows of a sweep as carried isotopies.
-/
import Canon.FoamCategories.Ball.Proofs.StageWindows
import Canon.Lemmas.FloerLinks.Sweep.Proofs.WindowChain
import Canon.Lemmas.FloerLinks.Sweep.WindowSteps

/-!
# Windows and pair blocks as carried isotopies

An isotopy over one round disc between drawings that agree outside it has the map of a tangle map
of power zero on every track.  So it is a carried step when no mark lies in the disc, and a pair
made, moved by a carried step and removed is one that hands the mark on.

## Main definitions

* `FloerLinks.Sweep.IsWindowStage`: an isotopy over one disc between adapted drawings.

## Main results

* `FloerLinks.Sweep.IsWindowStage.exists_map`: it has the map of a tangle map.
* `FloerLinks.Sweep.IsWindowStage.isCarriedIsotopy`: **windows are carried steps**.
* `FloerLinks.Sweep.isCarriedIsotopy_pairBlock`: **pair blocks are carried steps**.
-/

noncomputable section

open GlFoam FoamCat Knot Set
open FloerLinks.LocalMaps
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}
  {L L' L'' L₃ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The isotopy has a track that moves points only over the round disc `c r`, between descending
tangles there, and the drawings agree outside its preimage `o ρ`, with `m` crossings there. -/
structure IsWindowStage (a : SameLink.Drawing L) (b : SameLink.Drawing L') (f : Link.Isotopy L L')
    (S : LinkCobordism L L') (c : ℝ × ℝ) (r : ℝ) (o : ℝ × ℝ) (ρ : ℝ) (m : ℕ) : Prop where
  /-- The cobordism is a track of the isotopy. -/
  track : S.IsTrackOf f
  /-- It is traced by a family of links. -/
  traced : ∃ Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
    IsTracedBy a.toDrawnLink b.toDrawnLink S Φ
  /-- It is a column over the disc. -/
  column : S.toSlab.IsColumn c r 0 1
  /-- It rests outside the open disc. -/
  rest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Canon.openRoundDisc c r →
    ((x, τ) ∈ S.carrier ↔ x ∈ L.carrier)
  /-- The tangle at the start descends. -/
  start : S.toSlab.IsDescendingOver 0 c r 0
  /-- The tangle at the end descends. -/
  final : S.toSlab.IsDescendingOver 1 c r 0
  /-- The disc of the diagrams is one. -/
  radius_pos : 0 < ρ
  /-- The diagrams agree outside it. -/
  agree : AgreeOutside a.diagram b.diagram (Canon.roundDisc o ρ) m
  /-- The first diagram reaches the rim at ends only. -/
  rim_start : TouchesRimAtEnds a.diagram (Canon.roundDisc o ρ)
  /-- The second diagram reaches the rim at ends only. -/
  rim_final : TouchesRimAtEnds b.diagram (Canon.roundDisc o ρ)
  /-- The first chart takes disc to disc. -/
  chart_start : a.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r
  /-- The second chart does so too. -/
  chart_final : b.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r
  /-- The charts agree outside. -/
  eqOn : EqOn a.chart b.chart (interior (Canon.roundDisc o ρ))ᶜ

variable (hd : ColumnRule.IsLawfulData (LocalMaps.obj N) (LocalMaps.loc N) (LocalMaps.rel N))
  (he : ColumnRule.HasEventMaps (LocalMaps.obj N) (LocalMaps.loc N))
  (hc : ColumnRule.IsLocalClosed (LocalMaps.obj N) (LocalMaps.loc N) (LocalMaps.locS N)
    (LocalMaps.rel N))
  (hC : LocalMaps.HasComparisons N) (hW : LocalMaps.HasWindowRigidity N)
  (hwindow : ∀ ⦃X Y : Canon.DrawnDiagram⦄ (G G' : Canon.LinkCobordism X.link Y.link), G.IsFine →
    G'.IsFine → Canon.LinkCobordism.WindowStep G G' → ∀ φ φ',
      (EventValues.mapTheory N).HasValue G 0 X 1 Y φ →
      (EventValues.mapTheory N).HasValue G' 0 X 1 Y φ' → φ = φ')
  (hev : MovieUnique.HasEventValues k (EventValues.mapTheory N) (LocalMaps.read hC))
  (hM : Ball.HasOneMovieMap N k)

variable {a : SameLink.Drawing L} {b : SameLink.Drawing L'} {e : SameLink.Drawing L''}
  {e' : SameLink.Drawing L₃} {f : Link.Isotopy L L'} {g : Link.Isotopy L' L''}
  {h : Link.Isotopy L'' L₃} {S : LinkCobordism L L'} {T : LinkCobordism L'' L₃}
  {c c' o o' : ℝ × ℝ} {r r' ρ ρ' : ℝ} {j j' : ℕ} {α P : Type*}

include hd he hc hC hW hwindow hev hM in
/-- **A window has the map of a tangle map of power zero on every track.** -/
theorem IsWindowStage.exists_map (hw : IsWindowStage a b f S c r o ρ j) :
    ∃ F : GradedChainMap N a.diagram b.diagram ((1 - (N : ℤ)) * 0),
      TangleMaps.IsTangleMap (Canon.roundDisc o ρ) j F ∧ IsPowerNormal 0 F ∧
        ∀ S' : LinkCobordism L L', S'.IsTrackOf f →
          IsMovieMap N k a.toDrawnLink b.toDrawnLink S' (F.homologyMap k) := by
  obtain ⟨Φ, htr⟩ := hw.traced
  obtain ⟨F, hF, hp, hall⟩ := StageWindows.exists_tangleMap (X := a.toDrawnLink)
    (Y := b.toDrawnLink) (k := k) hd he hc hC hW hwindow hev htr hw.column hw.rest hw.start
    hw.final hw.radius_pos hw.agree hw.rim_start hw.rim_final hw.chart_start hw.chart_final hw.eqOn
  refine ⟨F, hF, hp, fun S' hS' => ?_⟩
  obtain ⟨φ, hφ, -⟩ := hM a.toDrawnLink b.toDrawnLink S
  rw [hall φ hφ] at hφ
  exact Ball.isMovieMap_of_isotopicB hφ
    (Ball.isotopicB_of_isIsotopic (Lasagna.GlTwo.isIsotopic_self f) hw.track hS').symm

variable {m : α → Fin a.diagram.numCrossings} {mb : α → Fin b.diagram.numCrossings}
  {π : P → a.diagram.Piece} {πb : P → b.diagram.Piece}

include hd he hc hC hW hwindow hev hM in
/-- **A window is a carried step** if each mark is outside, or alone inside at both ends, and
each tracked piece is joined by passages to a piece outside. -/
theorem IsWindowStage.isCarriedIsotopy (hw : IsWindowStage a b f S c r o ρ j)
    (hm : ∀ x, (m x : ℕ) = mb x ∧
      ((m x : ℕ) < j ∨ a.diagram.numCrossings = j + 1 ∧ b.diagram.numCrossings = j + 1))
    (hπ : ∀ p, ∃ q q', Relation.EqvGen (IsPassage m) (π p) q ∧
      IsOuterPair a.diagram b.diagram (Canon.roundDisc o ρ) q q' ∧
      Relation.EqvGen (IsPassage mb) q' (πb p)) :
    IsCarriedIsotopy N k a b m mb π πb f := by
  obtain ⟨F, hF, hp, hall⟩ := hw.exists_map hd he hc hC hW hwindow hev hM
  exact .of_map (mul_zero _) (isCarried_of_isTangleMap hF hm hπ) hp hall

variable {me : α → Fin e.diagram.numCrossings} {m' : α → Fin e'.diagram.numCrossings}
  {p q : Fin b.diagram.numCrossings} {p' q' : Fin e.diagram.numCrossings}
  {πe : P → e.diagram.Piece} {π' : P → e'.diagram.Piece}

include hd he hc hC hW hwindow hev hM in
/-- **A pair block is a carried step**: a window makes the crossings `p` and `q` where there was
none, a step carries them and the marks, a window removes `p'` and the mark `x₀` leaving none,
and `q'` takes over the mark. -/
theorem isCarriedIsotopy_pairBlock (hw : IsWindowStage a b f S c r o ρ j)
    (ha : a.diagram.numCrossings = j) (hpq : p ≠ q)
    (hb : ∀ x : Fin b.diagram.numCrossings, j ≤ (x : ℕ) ↔ x = p ∨ x = q)
    (hm : ∀ x, (m x : ℕ) = mb x)
    (hg : IsCarriedIsotopy N k b e (Sum.elim mb ![p, q]) (Sum.elim me ![p', q']) πb πe g)
    (hw' : IsWindowStage e e' h T c' r' o' ρ' j') (he' : e'.diagram.numCrossings = j') {x₀ : α}
    (hpc : me x₀ ≠ p') (hin : ∀ x : Fin e.diagram.numCrossings, j' ≤ (x : ℕ) ↔ x = me x₀ ∨ x = p')
    (hm' : ∀ x, x ≠ x₀ → (me x : ℕ) = m' x) (hq : (q' : ℕ) = m' x₀)
    (hπ : ∀ i, IsOuterPair a.diagram b.diagram (Canon.roundDisc o ρ) (π i) (πb i))
    (hπ' : ∀ i, IsOuterPair e.diagram e'.diagram (Canon.roundDisc o' ρ') (πe i) (π' i)) :
    IsCarriedIsotopy N k a e' m m' π π' ((f.trans g).trans h) := by
  obtain ⟨F, hF, hFp, hFS⟩ := hw.exists_map hd he hc hC hW hwindow hev hM
  obtain ⟨H, hH, hHp, hHS⟩ := hw'.exists_map hd he hc hC hW hwindow hev hM
  obtain ⟨G, hGc, hGp, hGS⟩ := hg
  obtain ⟨hp₁, hS₁⟩ := compose_isMovieMap hFp hGp hFS hGS
  obtain ⟨hp₂, hS₂⟩ := compose_isMovieMap hp₁ hHp hS₁ hHS
  exact .of_map (by simp)
    (isCarried_pairBlock hF ha hpq hb hm hGc hH he' hpc hin hm' hq hπ hπ') hp₂ hS₂

end FloerLinks.Sweep
