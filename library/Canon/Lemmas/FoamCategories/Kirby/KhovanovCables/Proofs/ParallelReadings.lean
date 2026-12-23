/-
Readings of the words of towers that name parallels.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CommonPlaces
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.OldPlaces
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ReadingCircles
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TowerComparison

/-!
# Readings of towers of parallels

The words of the towers of a cable and of a cable with a turn read as drawn links that consist of
parallels in a tube.  So under a comparison with the labelled states the spots of the towers name
these parallels, and also the old ones among them.

## Main definitions

* `FoamCat.ReadsParallels`: readings that name the parallels.

## Main results

* `FoamCat.ReadsParallels.namesParallels`: the spots of the tower name the old parallels.
-/

open Diagram Diagram.Layered Filter KhRTwo Set
open Canon (LinkDiagram)
open Canon.LinkHomology (Chains MarkedPoint)
open scoped Manifold Topology

noncomputable section

namespace FoamCat

/-- The corners of a piece at the slots of the crossing that it is. -/
theorem up_spot_slotCorner (n x l : ℕ) : ∀ e : Fin 4,
    (Corner.spot (n, x) (some (slotCorner e))).up l = .inr (wordEndPlace (n + l) (cornerEnd x e))
  | 0 => rfl
  | 1 => rfl
  | 2 => congrArg (fun n => Sum.inr (n, x + 1)) (Nat.add_right_comm n 1 l)
  | 3 => congrArg (fun n => Sum.inr (n, x)) (Nat.add_right_comm n 1 l)

section Spots

variable {k : Type} [CommRing k] {K : TangleKom k 0} {D : LinkDiagram} {w : List PlanarPiece}
  {R : WordReading w D} {φ : ∀ i, EmptyChains K i →ₗ[k] Chains k D} {s : Spot K}

/-- The spot at the piece that a crossing is. -/
theorem WordReading.IsUnder.isSpotAt_piece {c : Fin D.numCrossings}
    (h : R.IsUnder φ s (.inl (R.piece c))) : IsSpotAt φ s (.inl c) := by
  rcases s with s | A
  · exact h c rfl
  · exact h

/-- The spot at a place on the edge or free circle of a marked point. -/
theorem WordReading.IsUnder.isSpotAt_point {x : ℕ × ℕ} (h : R.IsUnder φ s (.inr x))
    (hx : IsPlace 0 w x) {q : MarkedPoint D.toUnorientedDiagram} (hq : R.LiesOn x q) :
    IsSpotAt φ s (.inr q) := by
  rcases s with s | A
  · exact h
  · exact h hx q hq

end Spots

variable {k : Type} [CommRing k] {K : TangleKom k 0} {Z : Canon.DrawnDiagram}
  {r : ℕ} {T : FramedTangle r [] []} {D : PlaneDiagram r} {δ : ℝ} (S : StrandParameters T D δ)
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r} (τ : Knot.Tube L) (P : ℕ × ℕ) (m : Fin r → ℕ)
  (y : Fin r → ℕ → ℝ)

/-- **The reading of the word of a tower names the parallels** at the places `y i n` of a tube, by
the crossings of its layers and the points at its levels, but for `P`. -/
structure ReadsParallels (X : List TowerStage) {w : List PlanarPiece}
    (R : WordReading w Z.diagram) : Prop where
  tower : IsCableTower T m X
  word : w = stagesWord X
  crossing : ∀ (j : ℕ) (i i' : Fin r) (up up' : Bool) (a b : ℕ) (θ θ' : ℝ)
    (c : Fin Z.diagram.numCrossings), a < m i → b < m i' →
    IsTubeCrossing S τ Z j i i' up up' (y i a) (y i' b) θ θ' c →
      R.piece c = stageOffset X (2 * j + 1) + (m i - 1 - laneIndex (m i) up a) * m i' +
          laneIndex (m i') up' b ∧
        SlotsOver Z c (R.slot c) (fun t => planePoint (τ i (θ + upSign up * t, (y i a : ℂ))))
          fun t => planePoint (τ i' (θ' + upSign up' * t, (y i' b : ℂ)))
  point : ∀ (j s : ℕ) (i : Fin r) (up : Bool) (n : ℕ), n < m i →
    (levelWord [] T.layers j)[s]? = some (some i, up) → (j, s) ≠ P → ∀ q,
      IsOver Z q (planePoint (τ i (S.place (j, s), (y i n : ℂ)))) →
        R.LiesOn (stageOffset X (2 * j), (((levelWord [] T.layers j).take s).map fun x =>
          cableBase m x.1).sum + laneIndex (m i) up n) q

variable {S τ P m y} {X : List TowerStage} {w : List PlanarPiece} {R : WordReading w Z.diagram}
  {φ : ∀ i, EmptyChains K i →ₗ[k] Chains k Z.diagram} {σ : ℕ × WordSpot → Spot K}

/-- **The spots of a tower name the old parallels** under a comparison of its complex with the drawn
link, if the old parallel number `n` of `i` is now the number `g i n`. -/
theorem ReadsParallels.namesParallels {m₀ : Fin r → ℕ} {y₀ : Fin r → ℕ → ℝ}
    (h : ReadsParallels S τ P m y X R)
    (hφ : ∀ p : StagePlace X, R.IsUnder φ (σ p.1) (p.1.2.up (stageOffset X p.1.1))) {a : ℕ}
    {g : Fin r → ℕ → ℕ} (hg : ∀ i up n, n < m₀ i → g i n < m i ∧
      oldPlace a (some i, up) (m₀ i) (m i) (laneIndex (m₀ i) up n) = laneIndex (m i) up (g i n))
    (hy : ∀ i n, n < m₀ i → y i (g i n) = y₀ i n) :
    NamesParallels S τ P m₀ y₀ φ fun c => σ (c.place a (segmentBase T.layers m)) := by
  have hX := h.tower
  obtain rfl := h.word
  refine ⟨fun {j pw qw i i' up up' o} hl U V {θ θ' c} ht => ?_, fun {j s i up} hx U hP q hq => ?_⟩
  · rw [← hy i _ (laneIndex_lt up U.2), ← hy i' _ (laneIndex_lt up' V.2)] at ht ⊢
    obtain ⟨hU, eU⟩ := hg i up _ (laneIndex_lt up U.2)
    obtain ⟨hV, eV⟩ := hg i' up' _ (laneIndex_lt up' V.2)
    rw [laneIndex_laneIndex up U.2] at eU
    rw [laneIndex_laneIndex up' V.2] at eV
    obtain ⟨hp, hs⟩ := h.crossing j i i' up up' _ _ θ θ' c hU hV ht
    obtain ⟨⟨s, hs', hlt⟩, hw⟩ :=
      hX.getElem?_crossing hl (laneIndex_lt up hU) (laneIndex_lt up' hV)
    have hc : oldCrossing a (cableBase m₀) (segmentBase T.layers m) j pw (some i, up)
        (some i', up') U V = _ := (oldCrossing_segmentBase hl (cableBase m₀) U V).trans (by
      simp only [cableBase, eU, eV]
      rfl)
    set U₁ := laneIndex (m i) up (g i (laneIndex (m₀ i) up U))
    set V₁ := laneIndex (m i') up' (g i' (laneIndex (m₀ i') up' V))
    have hp : R.piece c = (m i - 1 - U₁) * m i' + V₁ + stageOffset X (2 * j + 1) := by omega
    obtain ⟨o', hcr, -, hcorner⟩ := R.piece_eq c
    rw [hp] at hcr
    have hleft : R.left c = cabledWidth (cableBase m) pw + (U₁ + V₁) := congrArg Prod.fst
      (Sum.inr_injective (Sum.inr_injective (Option.some_injective _ (hcr.symm.trans hw))))
    refine ⟨WordReading.IsUnder.isSpotAt_piece (R := R) ?_, R.slot c, hs, fun e =>
      WordReading.IsUnder.isSpotAt_point (R := R) ?_ ?_ (hcorner e)⟩
    · change R.IsUnder φ (σ (2 * j + 1, Corner.spot (oldCrossing _ _ _ _ _ _ _ _ _) none)) _
      rw [hp, hc]
      exact hφ ⟨(2 * j + 1, .inl _), s, hs', hlt⟩
    · change R.IsUnder φ (σ (2 * j + 1, Corner.spot (oldCrossing _ _ _ _ _ _ _ _ _)
        (some (slotCorner e)))) _
      rw [hp, hc, hleft]
      have hin : (Corner.spot ((m i - 1 - U₁) * m i' + V₁, cabledWidth (cableBase m) pw + (U₁ + V₁))
        (some (slotCorner e))).IsIn s.word.length := Corner.isIn_spot hlt _
      have h' := hφ ⟨(2 * j + 1, _), s, hs', hin⟩
      exact (congrArg (R.IsUnder φ _) (up_spot_slotCorner _ _ _ e)).mp h'
    · have h' := (hX.fits.getElem? hcr).1
      refine (isPlace_wordEndPlace hX.fits (hp ▸ hcr)).2 ?_
      rw [hp]
      simp only [PlanarPiece.place, PlanarPiece.ins, PlanarPiece.after] at h' ⊢
      fin_cases e <;> simp [cornerEnd] <;> omega
  · rw [← hy i _ (laneIndex_lt up U.2)] at hq
    obtain ⟨hU, eU⟩ := hg i up _ (laneIndex_lt up U.2)
    rw [laneIndex_laneIndex up U.2] at eU
    have hj := le_length_of_getElem?_levelWord hx
    obtain ⟨⟨s', hs'⟩, hlev⟩ := hX.level j hj
    have h₁ := h.point j s i up _ hU hx hP q hq
    have h₂ := hφ ⟨(2 * j, .inr (0, (((levelWord [] T.layers j).take s).map fun x =>
      cableBase m x.1).sum + laneIndex (m i) up (g i (laneIndex (m₀ i) up U)))), s', hs',
      Nat.zero_le _⟩
    have hp : OldSpot.place (T := T) (b := cableBase m₀) a (segmentBase T.layers m)
        (.point j s _ hx U) = (2 * j, .inr (0, (((levelWord [] T.layers j).take s).map fun x =>
      cableBase m x.1).sum + laneIndex (m i) up (g i (laneIndex (m₀ i) up U)))) := by
      change (2 * j, Sum.inr (0, rowPlace _ _ _ _ _ _)) = _
      rw [(multiplicities_straight T (base := cableBase m₀) rfl m hj).1, rowPlace_map _ _ _ hx]
      exact congrArg (fun x => (2 * j, Sum.inr (0, _ + x))) eU
    refine WordReading.IsUnder.isSpotAt_point (R := R)
      ((congrArg (fun p => R.IsUnder φ (σ p) _) hp).mpr h₂) ?_ (by simpa using h₁)
    have e : stagesWord X = stagesWord (X.take (2 * j)) ++ stagesWord (X.drop (2 * j)) := by
      rw [stagesWord, stagesWord, stagesWord, ← List.flatMap_append, List.take_append_drop]
    rw [IsPlace, e]
    refine ⟨by simp [stageOffset], ?_⟩
    simp only [Prod.map_fst, Prod.map_snd, Nat.zero_add, id, stageOffset, List.take_left]
    rw [hlev, List.map_take]
    exact sum_take_add_lt (by simpa [hx, cableBase] using laneIndex_lt up hU)

end FoamCat

end
