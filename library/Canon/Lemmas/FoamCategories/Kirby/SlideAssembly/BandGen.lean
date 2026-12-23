/-
Annuli of a component off the band carried through the top cuts.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandStations
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StraightItems
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.TopCut
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WayTransport

/-!
# Annuli off the band

An annulus of a component that is neither the slid one nor the one slid over is born or dies
station by station along its way.  Through the refinements of the top cuts and straight cuts of
the diagram its moves in the band sum are carried by those in the diagram, the shifts at the
level staying with `i`.

## Main results

* `FoamCat.BandFrame.exists_isCarried_birth`, `FoamCat.BandFrame.exists_isCarried_death`:
  **annuli off the band are carried**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

namespace BandFrame

variable {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ e, J = some e → M.point e = (j₀, posZ))

/-- The shifts below the band of the cables of the band sum. -/
abbrev topLower (τ : Fin r → ℤ) (l : ℕ) : ℤ :=
  (F.pushedMarking M hi hJ).levelShift (fun e => -τ e)
    (blockBottom (pushOffStrands i J side flip) T.layers l)

/-- The shifts above the band of the cables of the band sum. -/
abbrev topUpper (τ : Fin r → ℤ) (l : ℕ) : ℤ :=
  (F.pushedMarking M hi hJ).levelShift (fun e => -τ e)
    (blockBottom (pushOffStrands i J side flip) T.layers l + 2)

/-- **The refinement of a straight cable of the band sum**, as in a top cut. -/
def IsTopRefinement {m : Fin r → ℕ} {a₀ n W : ℕ} {h : M.IsBandSite m i a₀ (min posZ posW)}
    {hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W} {k : Type} [Field k]
    {τ : Fin r → ℤ}
    (θA : h.bandArrow hw k (F.topLower M hi hJ τ) (F.topUpper M hi hJ τ) (n + W) W 0 ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i n)) : Prop :=
  ∃ (mid : List (TangleLayer r)) (Ml Mu : List (List ℕ))
    (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
        (cableBase (Function.update m i (n + W)))
      (cableBase (Function.update m i n))
      (grownMultiplicity T'.layers (Function.update m i n) []) 0
      ((F.pushedMarking M hi hJ).levelShift fun e => -τ e)
      (chainMultiplicity path (grownMultiplicity T'.layers (Function.update m i n) []))
      (chainTotal (pushOffStrands i J side flip) T.layers path
          (grownMultiplicity T'.layers (Function.update m i n) []))
      (F.topLower M hi hJ τ) (F.topUpper M hi hJ τ) Ml Mu),
    mid.length = 2 ∧
    IsRefinement u.length (stateStage T.layers (cableBase (Function.update m i (n + W)))
        hs.lowerBundles (F.topLower M hi hJ τ) 0) []
      (hs.items ((0, 0, (M.levelBand i (min posZ posW) (n + W) W W).map (PlanarPiece.move
        (M.siteOffset (Function.update m i (n + W)) i (min posZ posW)))) : TowerStage)) θA

/-- Refinements of equal items are equal maps of equal towers. -/
theorem isRefinement_eqToHom {k : Type} [CommRing k] {n b : ℕ} {s s' : TowerStage}
    {R R' : List RefinedItem} {S S' P P' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} {hP : towerAfter n P = b} {hP' : towerAfter n P' = b}
    {θ : towerArrow k n S hS ⟶ towerArrow k n P hP}
    {θ' : towerArrow k n S' hS' ⟶ towerArrow k n P' hP'}
    (h : IsRefinement n s [] R θ) (h' : IsRefinement n s' [] R' θ') (es : s = s') (eR : R = R') :
    ∃ (eS : S = S') (eP : P = P'),
      θ ≫ eqToHom (towerArrow_congr eP hP hP') =
        eqToHom (towerArrow_congr eS hS hS') ≫ θ' := by
  subst es eR
  obtain rfl : S = S' := h.shape.1.trans h'.shape.1.symm
  obtain rfl : P = P' := h.shape.2.trans h'.shape.2.symm
  exact ⟨rfl, rfl, by simp [h.unique h']⟩

omit F M hi hJ in
/-- The pairs along a whole circuit are two more of the colour. -/
theorem grownMultiplicity_circuit {U : FramedTangle r u v} {c : Fin r} {q : List (ℕ × ℕ)}
    (hq : IsCircuit U.layers c q) {m m₂ : Fin r → ℕ} (hm₂ : m₂ = Function.update m c (m c + 2)) :
    grownMultiplicity U.layers m q = segmentBase U.layers m₂ := by
  subst hm₂
  funext s
  rcases hσ : segmentAt U.layers s with _ | σ
  · have hs : s ∉ q := fun hs => by
      obtain ⟨σ, hσ', -⟩ := hq.1.2.2.1 s hs
      simp [hσ] at hσ'
    simp [grownMultiplicity, segmentBase, hσ, hs]
  · rw [grownMultiplicity_eq hσ]
    by_cases hc : σ.strand.1 = some c
    · simp [segmentBase, hσ, hc, hq.2 s σ hσ hc, cableBase]
    · have hs : s ∉ q := fun hs => by
        obtain ⟨σ', hσ', e⟩ := hq.1.2.2.1 s hs
        exact hc (Option.some.inj (hσ.symm.trans hσ') ▸ e)
      rcases h₁ : σ.strand.1 with _ | e
      · simp [segmentBase, hσ, h₁, hs, cableBase]
      · simp [segmentBase, hσ, h₁, hs, cableBase,
          show e ≠ c from fun e' => hc (by rw [h₁, e'])]

/-- A movie between equal towers is a composite of moves of arrows. -/
theorem exists_arrowMoves {k : Type} [Field k] {n b : ℕ} {pos : ℕ → ℕ} {S : ℕ → List TowerStage}
    (hS : ∀ t, towerAfter n (S t) = b) {X Y : List TowerStage} {hX : towerAfter n X = b}
    {hY : towerAfter n Y = b} {L : ℕ} {h₀ : towerAfter n (S 0) = b} {hL : towerAfter n (S L) = b}
    {f' : towerObj k n (S 0) h₀ ⟶ towerObj k n (S L) hL}
    {p₀ : towerObj k n X hX = towerObj k n (S 0) h₀}
    {p₁ : towerObj k n (S L) hL = towerObj k n Y hY} (h : IsMoveSequence pos S L h₀ hL f')
    (e₀ : X = S 0) (e₁ : S L = Y) {G : towerArrow k n X hX ⟶ towerArrow k n Y hY}
    (hG : G = (eqToHom p₀ ≫ f' ≫ eqToHom p₁ : towerObj k n X hX ⟶ towerObj k n Y hY)) :
    ∃ g : ∀ t, towerArrow k n (S t) (hS t) ⟶ towerArrow k n (S (t + 1)) (hS (t + 1)),
      (∀ t < L, IsStageMove (pos t) (S t) (S (t + 1)) (hS t) (hS (t + 1)) (g t)) ∧
        G = eqToHom (towerArrow_congr e₀ hX (hS 0)) ≫
          seqComp (X := fun t => towerArrow k n (S t) (hS t)) g L ≫
            eqToHom (towerArrow_congr e₁ (hS L) hY) := by
  obtain ⟨g, hg, rfl⟩ := IsMoveSequence.exists_seqComp hS h
  refine ⟨g, hg, ?_⟩
  subst e₀ e₁
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
    seqComp_towerObj (hS := hS) g] at hG
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact hG

section Straight

variable {c : Fin r}
  {mT m' : Fin r → ℕ} {a : ℕ} (haT : a ≤ mT c) {k : Type} [Field k] {n₁ n₂ ns : ℕ}
  {K : IsOffSite u T.layers (cableBase mT) j₀ (min posZ posW) n₁ n₂
    (grownMultiplicity T.layers mT ((M.path c).take ns))
    (turnbackWords u T.layers (cableBase mT) (grownMultiplicity T.layers mT ((M.path c).take ns))
      a)}
  {hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) (offBand m' J M i (min posZ posW))}
  {τ : Fin r → ℤ} {gS : ℤ} {Jc : List (ℕ × ℕ)}
  {m : Fin r → ℕ} {a₀ l W : ℕ} {h : M.IsBandSite m i a₀ (min posZ posW)}
  {hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W}
  {θA : h.bandArrow hw k (F.topLower M hi hJ τ) (F.topUpper M hi hJ τ) (l + W) W 0 ⟶
    (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i l)}

include haT in
/-- **A straight station is the refinement of a top cut**, up to names. -/
theorem exists_straightStation
    (H : IsOffSite u T.layers (cableBase (Function.update m i (l + W))) j₀
      (min posZ posW) n₁ n₂ (segmentBase T.layers (Function.update m i (l + W))) fun _ => [])
    (hX : grownMultiplicity T.layers mT ((M.path c).take ns) =
      segmentBase T.layers (Function.update m i (l + W)))
    (hX' : grownMultiplicity T'.layers m' Jc = segmentBase T'.layers (Function.update m i l))
    (hpar : ∀ y, Odd (cableBase mT y) ↔ Odd (cableBase (Function.update m i (l + W)) y))
    {δ : ℤ} (hδ : δ = 0)
    (hband : offBand m' J M i (min posZ posW) = M.levelBand i (min posZ posW) (l + W) W W)
    (hA : F.IsTopRefinement M hi hJ θA)
    {P : List TowerStage} {hP : towerAfter u.length P = v.length}
    {θ : K.offArrow k false (F.stationShift M hi hJ τ c false δ) 0
      (F.stationGap M hi hJ τ false) hβ ⟶ towerArrow k u.length P hP}
    (hθ : F.IsOffCut M K hβ Jc (F.stationFine M hi hJ τ c δ) θ) :
    ∃ (eband : H.offArrow k false (F.stationShift M hi hJ τ c false 0) 0
          (F.stationGap M hi hJ τ false) hβ =
        h.bandArrow hw k (F.topLower M hi hJ τ) (F.topUpper M hi hJ τ) (l + W) W 0)
      (eX : towerArrow k u.length P hP =
        (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i l)),
      ∀ {R R' : List TowerStage} {hR : towerAfter u.length R = v.length}
        {hR' : towerAfter u.length R' = v.length} (eR : R = R')
        {C : towerArrow k u.length R hR ⟶ K.offArrow k false (F.stationShift M hi hJ τ c false δ)
          gS (F.stationGap M hi hJ τ false) (IsOffSite.planar_nil (n₁ + n₂))}
        {C' : towerArrow k u.length R' hR' ⟶ H.offArrow k false
          (F.stationShift M hi hJ τ c false 0) gS (F.stationGap M hi hJ τ false)
          (IsOffSite.planar_nil (n₁ + n₂))},
        IsWindowIso (2 * j₀) 1 3 C → IsWindowIso (2 * j₀) 1 3 C' →
        IsOffSite.IsCarried θ (eqToHom eband ≫ θA) C C' (eqToHom eX)
            (eqToHom (towerArrow_congr eR hR hR')) ∧
          IsOffSite.IsCarried (eqToHom eband ≫ θA) θ C' C (eqToHom eX.symm)
            (eqToHom (towerArrow_congr eR.symm hR' hR)) := by
  subst hδ
  have hj : (M.point i).1 = j₀ := by rw [hi]
  have hlt := K.lt
  have hpos := K.pos
  -- the two names of the state
  have eS : stateTower T.layers (cableBase mT)
      (grownMultiplicity T.layers mT ((M.path c).take ns))
      (configPieces u T.layers (cableBase mT) (grownMultiplicity T.layers mT ((M.path c).take ns))
        (turnbackWords u T.layers (cableBase mT)
          (grownMultiplicity T.layers mT ((M.path c).take ns)) a))
      (F.stationShift M hi hJ τ c false 0) =
      stateTower T.layers (cableBase (Function.update m i (l + W)))
        (segmentBase T.layers (Function.update m i (l + W)))
        (configPieces u T.layers (cableBase (Function.update m i (l + W)))
          (segmentBase T.layers (Function.update m i (l + W))) fun _ => [])
        (F.stationShift M hi hJ τ c false 0) := by
    have e : F.stationShift M hi hJ τ c false 0 =
        M.levelShift fun e => -(F.stationTuple M hi hJ τ false) e := by
      simp [stationShift]
    rw [← M.grownTower_eq_config haT, e, ← M.colourTower_eq_config _ _ i,
      TangleMarking.colourTower_eq, hX]
    exact (levelTower_straight T rfl rfl hpar _ 0 a _)
  have hmid : offSiteMid u T.layers (cableBase (Function.update m i (l + W)))
      (segmentBase T.layers (Function.update m i (l + W))) j₀ false =
      offSiteMid u T.layers (cableBase mT) (grownMultiplicity T.layers mT ((M.path c).take ns)) j₀
        false := by
    rw [hX]
    simp [offSiteMid, aboveMultiplicities, List.getElem?_eq_getElem hlt]
  have esh : offSiteShift u T.layers (cableBase (Function.update m i (l + W)))
      (segmentBase T.layers (Function.update m i (l + W))) j₀ (min posZ posW) false =
      M.siteOffset (Function.update m i (l + W)) i (min posZ posW) := by
    obtain ⟨-, ea⟩ := M.multiplicities_siteLevel (m := Function.update m i (l + W)) (i := i)
      (hj.symm ▸ hpos) (hj.symm ▸ hlt)
    rw [hj] at ea
    simp only [offSiteShift, offSiteMid, cond_false, ea]
    simp [TangleMarking.siteOffset, TangleMarking.siteLevel, List.map_take, hj]
  obtain ⟨eq₁, eg₁⟩ := F.stationShift_eq_zero M hi hJ (τ := τ) (c := c) false
  have eqf : F.stationFine M hi hJ τ c 0 =
      (F.pushedMarking M hi hJ).levelShift fun e => -τ e := by simp [stationFine]
  obtain ⟨mid, Ml, Mu, hs, hmid₂, hr⟩ := hθ
  obtain ⟨mid', Ml', Mu', hs', hmid', hr'⟩ := hA
  obtain rfl : mid' = mid :=
    (List.append_inj' ((List.append_inj' (hs'.layers.symm.trans hs.layers) rfl).1)
      (hmid'.trans hmid₂.symm)).2
  have hμ : grownMultiplicity T'.layers (Function.update m i l) [] =
      grownMultiplicity T'.layers m' Jc := by
    rw [hX']
    funext s
    simp [grownMultiplicity]
  obtain ⟨hs₁, hr₁⟩ : ∃ hs₁ : IsPushedState (pushOffStrands i J side flip) T T' mid' j₀
      (cableBase (Function.update m i (l + W))) (cableBase (Function.update m i l))
      (grownMultiplicity T'.layers m' Jc) 0 (F.stationFine M hi hJ τ c 0)
      (chainMultiplicity path (grownMultiplicity T'.layers m' Jc))
      (chainTotal (pushOffStrands i J side flip) T.layers path
        (grownMultiplicity T'.layers m' Jc))
      (F.topLower M hi hJ τ) (F.topUpper M hi hJ τ) Ml' Mu',
      IsRefinement u.length (stateStage T.layers (cableBase (Function.update m i (l + W)))
        hs₁.lowerBundles (F.topLower M hi hJ τ) 0) []
      (hs₁.items ((0, 0, (M.levelBand i (min posZ posW) (l + W) W W).map (PlanarPiece.move
        (M.siteOffset (Function.update m i (l + W)) i (min posZ posW)))) : TowerStage)) θA := by
    rw [eqf, ← hμ]
    exact ⟨hs', hr'⟩
  obtain ⟨-, -, e₀, eI⟩ := hs.items_congr hX' hs₁ hpar
    (fun s σ hσ x hx => by simp [laneMultiplicity, hσ, hx])
    (fun y hy => by simp [lowerShift, topLower, hy, eqf])
    (fun y hy _ => by simp [upperShift, topUpper, hy, eqf])
    ((0, 0, (M.levelBand i (min posZ posW) (l + W) W W).map (PlanarPiece.move
      (M.siteOffset (Function.update m i (l + W)) i (min posZ posW)))) : TowerStage)
  have eγ : offSiteShift u T.layers (cableBase mT)
      (grownMultiplicity T.layers mT ((M.path c).take ns)) j₀ (min posZ posW) false =
      M.siteOffset (Function.update m i (l + W)) i (min posZ posW) := by
    rw [← esh, offSiteShift, offSiteShift, hmid]
  obtain ⟨eT, eP, eθ⟩ := isRefinement_eqToHom hr hr₁ e₀
    ((congrArg hs.items (by rw [eγ, hband])).trans eI)
  have eoff : K.offArrow k false (F.stationShift M hi hJ τ c false 0) 0
      (F.stationGap M hi hJ τ false) hβ =
      H.offArrow k false (F.stationShift M hi hJ τ c false 0) 0
        (F.stationGap M hi hJ τ false) hβ :=
    towerArrow_congr (by simp only [offSiteTower, eS, offSiteShift, hmid]) _ _
  refine ⟨eoff.symm.trans (towerArrow_congr eT _ _), towerArrow_congr eP _ _,
    fun {R R' hR hR'} eR {C C'} hC hC' => ⟨?_, ?_⟩⟩
  · refine IsOffSite.isCarried_of_eq eS hmid eoff ?_ eR hC hC'
    rw [eθ]
    simp
  · refine IsOffSite.isCarried_of_eq eS.symm hmid.symm eoff.symm ?_ eR.symm hC' hC
    have eθA : θA = eqToHom (towerArrow_congr eT.symm _ _) ≫ θ ≫
        eqToHom (towerArrow_congr eP _ _) := by
      rw [eθ]
      simp
    simp [eθA]

end Straight

section Drivers

variable {c : Fin r} (hci : c ≠ i) (hcJ : some c ≠ J) (hc₀ : (M.point c).1 ≠ j₀)
  {m m₂ : Fin r → ℕ} {a₀ a₂ l W n₁ n₂ b : ℕ} 
  (hm₂ : ∀ N, Function.update m₂ i N = Function.update (Function.update m i N) c
    (Function.update m i N c + 2))
  (hb : b ≤ m c)
  {h : M.IsBandSite m i a₀ (min posZ posW)}
  {hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W}
  {h₂ : M.IsBandSite m₂ i a₂ (min posZ posW)}
  {hw₂ : (M.siteLevel m₂ i)[M.besidePlace i (min posZ posW)]? = some W} {k : Type} [Field k]
  {H : IsOffSite u T.layers (cableBase (Function.update m i (l + W))) j₀
    (min posZ posW) n₁ n₂ (segmentBase T.layers (Function.update m i (l + W))) fun _ => []}
  {H₂ : IsOffSite u T.layers (cableBase (Function.update m₂ i (l + W))) j₀
    (min posZ posW) n₁ n₂ (segmentBase T.layers (Function.update m₂ i (l + W))) fun _ => []}
  (hn : n₁ + n₂ = l + W + W)
  (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂)
    (offBand (Function.update m i l) J M i (min posZ posW)))
  {τ τT : Fin r → ℤ}
  (hτ : ∀ x, x ≠ j₀ → M.levelShift (fun e => -τT e) x = M.levelShift (fun e => -τ e) x)
  {θA : h.bandArrow hw k (F.topLower M hi hJ τ) (F.topUpper M hi hJ τ) (l + W) W 0 ⟶
    (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i l)}
  (hA : F.IsTopRefinement M hi hJ θA)
  {θA₂ : h₂.bandArrow hw₂ k (F.topLower M hi hJ τ) (F.topUpper M hi hJ τ) (l + W) W 0 ⟶
    (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m₂ i l)}
  (hA₂ : F.IsTopRefinement M hi hJ θA₂)
  {gS : ℤ} (hgS : M.levelShift (fun e => -τ e) j₀ + gS = M.levelShift (fun e => -τT e) j₀)

omit hJ in
include F hi hci hcJ hm₂ hb h H hn hw in
/-- **The setting of an annulus off the band**: colours, the band and the two tuples. -/
theorem offAnnulus_setting :
    (∀ y : TangleStrand r, cableBase (Function.update m i (l + W)) y.1 =
      cabledWidth (cableBase (Function.update m i l)) (pushOffStrands i J side flip y)) ∧
    b ≤ Function.update m i l c ∧ b ≤ Function.update m i (l + W) c ∧
    offBand (Function.update m i l) J M i (min posZ posW) =
      M.levelBand i (min posZ posW) (l + W) W W ∧
    IsCapsCups (n₁ + n₂) (offBand (Function.update m i l) J M i (min posZ posW)) ∧
    (∀ x, IsOffSite u T.layers (cableBase (Function.update m i (l + W))) j₀ (min posZ posW) n₁ n₂
      (grownMultiplicity T.layers (Function.update m i (l + W)) ((M.path c).take x))
      (turnbackWords u T.layers (cableBase (Function.update m i (l + W)))
        (grownMultiplicity T.layers (Function.update m i (l + W)) ((M.path c).take x)) b)) ∧
    (∀ N, Function.update m₂ i N = Function.update (Function.update m i N) c
      (Function.update m i N c + 2)) ∧
    ∀ y, Odd (cableBase (Function.update m i (l + W)) y) ↔
      Odd (cableBase (Function.update m₂ i (l + W)) y) := by
  have eW := F.width_eq M hi hw
  have hcol := F.cabledWidth_update m l
  rw [eW] at hcol
  have eb : offBand (Function.update m i l) J M i (min posZ posW) =
      M.levelBand i (min posZ posW) (l + W) W W := by
    have : cableBase (Function.update m i l) J = W := by
      rw [← eW]
      rcases J with _ | e
      · rfl
      · simp [cableBase, show e ≠ i from fun g => F.slid_ne (by rw [g])]
    simp [offBand, this]
  refine ⟨hcol, by simpa [hci] using hb, by simpa [hci] using hb, eb, ?_, fun x => ?_, hm₂,
    fun y => ?_⟩
  · rw [eb, TangleMarking.levelBand, if_pos ⟨Nat.le_add_left W l, le_rfl⟩]
    refine isCapsCups_bandWord ?_
    rw [TangleMarking.bandStart]
    split_ifs <;> omega
  · obtain ⟨y₁, y₂, hy₁, hy₂, g₁, g₂, -⟩ :=
      h.exists_bundles (N := l + W) hci (F.beside_name_ne M hi hcJ) hw
    rw [hi] at hy₁ hy₂
    have Hs := M.isOffSite_straight (Function.update m i (l + W)) H.pos H.lt hy₁ hy₂
    obtain rfl := Option.some.inj (H.width_left.symm.trans Hs.width_left)
    obtain rfl := Option.some.inj (H.width_right.symm.trans Hs.width_right)
    have name : ∀ s ∈ (M.path c).take x, ∀ σ, segmentAt T.layers s = some σ →
        σ.strand.1 = some c := fun s hs σ hσ => by
      obtain ⟨σ', hσ', e⟩ := (M.isCircuit c).1.2.2.1 s (List.mem_of_mem_take hs)
      rwa [Option.some.inj (hσ.symm.trans hσ')]
    exact TangleMarking.isOffSite_grown (carriesPairs_of_name (by simpa [hci] using hb) name)
      H.pos H.lt
      hy₁ hy₂ fun s hs σ hσ => by
        rw [name s hs σ hσ]
        exact ⟨Ne.symm g₁, Ne.symm g₂⟩
  · rw [hm₂]
    rcases y with _ | e
    · simp [cableBase]
    · by_cases he : e = c
      · subst he
        simp [cableBase, Nat.odd_add]
      · simp [cableBase, he]

include hci hcJ hc₀ hm₂ hb hn hτ hA hA₂ hgS h hw h₂ hw₂ H H₂ in
/-- **An annulus born off the band is carried** by that of the diagram. -/
theorem exists_isCarried_birth
    {G : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i l) ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m₂ i l)}
    (hG : IsBirthMovie (F.pushedMarking M hi hJ) τ τ (Function.update m i l)
      (Function.update m₂ i l) c b ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _)
      ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _) G)
    {f : M.colourArrow k τT (Function.update m i (l + W)) ⟶
      M.colourArrow k τT (Function.update m₂ i (l + W))}
    (hf : IsBirthMovie M τT τT (Function.update m i (l + W)) (Function.update m₂ i (l + W)) c b
      (M.towerAfter_colourTower _ _) (M.towerAfter_colourTower _ _) f) :
    ∃ (C : M.colourArrow k τT (Function.update m i (l + W)) ⟶ H.offArrow k false
        (F.stationShift M hi hJ τ c false 0) gS (F.stationGap M hi hJ τ false)
        (IsOffSite.planar_nil (n₁ + n₂)))
      (C₂ : M.colourArrow k τT (Function.update m₂ i (l + W)) ⟶ H₂.offArrow k false
        (F.stationShift M hi hJ τ c false 0) gS (F.stationGap M hi hJ τ false)
        (IsOffSite.planar_nil (n₁ + n₂))),
      IsWindowIso (2 * j₀) 1 3 C ∧ IsWindowIso (2 * j₀) 1 3 C₂ ∧
      ∀ (eb : H.offArrow k false (F.stationShift M hi hJ τ c false 0) 0
            (F.stationGap M hi hJ τ false) hβ =
          h.bandArrow hw k (F.topLower M hi hJ τ) (F.topUpper M hi hJ τ) (l + W) W 0)
        (eb₂ : H₂.offArrow k false (F.stationShift M hi hJ τ c false 0) 0
            (F.stationGap M hi hJ τ false) hβ =
          h₂.bandArrow hw₂ k (F.topLower M hi hJ τ) (F.topUpper M hi hJ τ) (l + W) W 0),
        IsOffSite.IsCarried (eqToHom eb ≫ θA) (eqToHom eb₂ ≫ θA₂) C C₂ G f := by
  obtain ⟨hcol, hb', hbT, eband, hcaps, hK, eupd, hpar⟩ :=
    F.offAnnulus_setting M hi hci hcJ hm₂ hb (h := h) (hw := hw) (H := H) hn
  obtain ⟨st₀, stL, -, hE, hB⟩ := F.stations_spec M hi hJ hci hcJ hc₀
  obtain ⟨-, -, -, _, _, _, _, _, ⟨hseq, -⟩, eG⟩ := hG
  obtain ⟨-, -, -, _, _, _, _, _, ⟨hseq', -⟩, ef⟩ := hf
  have h2 := M.one_lt_length_path c
  have h2' := (F.pushedMarking M hi hJ).one_lt_length_path c
  have e₀ : (F.pushedMarking M hi hJ).colourTower τ (Function.update m i l) =
      (F.pushedMarking M hi hJ).birthTower τ τ (Function.update m i l) (Function.update m₂ i l)
        c b 0 := by simp [TangleMarking.birthTower]
  have eL : (F.pushedMarking M hi hJ).birthTower τ τ (Function.update m i l)
      (Function.update m₂ i l) c b ((F.pushedMarking M hi hJ).path c).length =
      (F.pushedMarking M hi hJ).colourTower τ (Function.update m₂ i l) := by
    simp [TangleMarking.birthTower, show ((F.pushedMarking M hi hJ).path c).length ≠ 0 by omega]
  have e₀' : M.colourTower τT (Function.update m i (l + W)) = M.birthTower τT τT
      (Function.update m i (l + W)) (Function.update m₂ i (l + W)) c b 0 := by
    simp [TangleMarking.birthTower]
  have eL' : M.birthTower τT τT (Function.update m i (l + W)) (Function.update m₂ i (l + W)) c b
      (M.path c).length = M.colourTower τT (Function.update m₂ i (l + W)) := by
    simp [TangleMarking.birthTower, show (M.path c).length ≠ 0 by omega]
  obtain ⟨Gp, hGp, rfl⟩ := exists_arrowMoves
    ((F.pushedMarking M hi hJ).towerAfter_birthTower τ τ _ _ c b) hseq e₀ eL eG
  obtain ⟨fp, hfp, rfl⟩ := exists_arrowMoves
    (M.towerAfter_birthTower τT τT _ _ c b) hseq' e₀' eL' ef
  have eS : ∀ p δ, p ≤ ((F.pushedMarking M hi hJ).path c).length →
      birthShift ((F.pushedMarking M hi hJ).path c).length p = δ → _ := fun p δ hp e =>
    ((F.pushedMarking M hi hJ).birthTower_eq (t := τ) (a := b) (eupd l) hp).trans
      (congrArg (fun z : ℤ => levelTower u T'.layers (cableBase (Function.update m i l))
        (grownMultiplicity T'.layers (Function.update m i l)
          (((F.pushedMarking M hi hJ).path c).take p)) b (F.stationFine M hi hJ τ c z)) e)
  have eR : ∀ x, x ≤ (M.path c).length → _ := fun x hx =>
    (M.birthTower_eq (t := τT) (a := b) (eupd (l + W)) hx).trans
      (M.grownTower_eq_config hbT x _)
  have s₀ : birthShift (M.path c).length 0 = 0 := by simp [birthShift]
  have sL : birthShift (M.path c).length (M.path c).length = 0 := by simp [birthShift]
  obtain ⟨C₀, hC₀⟩ := F.exists_firstCut M hi hJ hτ hgS H (c := c) (k := k)
  obtain ⟨C₁, hC₁⟩ := F.exists_firstCut M hi hJ hτ hgS H₂ (c := c) (k := k)
  refine ⟨C₀, C₁, hC₀, hC₁, fun eb eb₂ => ?_⟩
  have station : ∀ x p, x ≤ (M.path c).length →
      p = lanePieceStart M i J side flip j₀ d path c x → ∀ above,
      IsOffState T T' i J side flip j₀ d path c above ((M.path c).take x)
        (((F.pushedMarking M hi hJ).path c).take p) →
      ∀ (θ : (hK x).offArrow k above
          (F.stationShift M hi hJ τ c above (birthShift (M.path c).length x)) 0
          (F.stationGap M hi hJ τ above) hβ ⟶ towerArrow k u.length _
            ((F.pushedMarking M hi hJ).towerAfter_birthTower τ τ (Function.update m i l)
              (Function.update m₂ i l) c b p))
        (C : towerArrow k u.length _ (M.towerAfter_birthTower τT τT (Function.update m i (l + W))
            (Function.update m₂ i (l + W)) c b x) ⟶ (hK x).offArrow k above
          (F.stationShift M hi hJ τ c above (birthShift (M.path c).length x)) gS
          (F.stationGap M hi hJ τ above) (IsOffSite.planar_nil (n₁ + n₂))),
      F.IsOffCut M (hK x) hβ (((F.pushedMarking M hi hJ).path c).take p)
        (F.stationFine M hi hJ τ c (birthShift (M.path c).length x)) θ →
      IsWindowIso (2 * j₀) 1 3 C →
      IsOffSite.IsCarried (eqToHom eb ≫ θA) θ C₀ C
        (eqToHom (towerArrow_congr e₀
          ((F.pushedMarking M hi hJ).towerAfter_colourTower τ (Function.update m i l))
          ((F.pushedMarking M hi hJ).towerAfter_birthTower τ τ _ _ c b 0)) ≫
          seqComp (X := fun y => towerArrow k u.length _
            ((F.pushedMarking M hi hJ).towerAfter_birthTower τ τ (Function.update m i l)
              (Function.update m₂ i l) c b y)) Gp p)
        (eqToHom (towerArrow_congr e₀' (M.towerAfter_colourTower τT (Function.update m i (l + W)))
          (M.towerAfter_birthTower τT τT _ _ c b 0)) ≫
          seqComp (X := fun y => towerArrow k u.length _
            (M.towerAfter_birthTower τT τT (Function.update m i (l + W))
              (Function.update m₂ i (l + W)) c b y)) fp x) := by
    intro x
    induction x with
    | zero =>
      intro p _ hp above hst θ C hθ hC
      obtain rfl : p = 0 := hp.trans st₀
      have hst₀ := (F.isOffState_take M hi hJ hci hc₀ H.pos H.lt (Nat.zero_le _) (above := false)
        fun _ g => absurd g (lt_irrefl 0)).1
      rw [st₀] at hst₀
      obtain ⟨θ₁, C', hθ₁, hC'⟩ := F.exists_offStation M hi hJ hci hcJ hc₀ hcol hb' hK hβ hτ hgS
        false hst₀ _ (eS 0 _ (Nat.zero_le _) (by simp [birthShift]))
        ((F.pushedMarking M hi hJ).towerAfter_birthTower τ τ _ _ c b 0)
        (eR 0 (Nat.zero_le _)) (M.towerAfter_birthTower τT τT _ _ c b 0) (k := k)
      obtain ⟨eb', eX, hc⟩ := F.exists_straightStation M hi hJ hbT H
        (by funext s; simp [grownMultiplicity]) (by funext s; simp [grownMultiplicity])
        (fun _ => Iff.rfl) s₀ eband hA hθ₁
      have g₂ := F.isCarried_turnMoves M hi hJ hci hcJ hc₀ hcol hK hβ hcaps hst₀ hst
        (fun _ _ _ => Iff.rfl)
        (P := fun _ => (F.pushedMarking M hi hJ).birthTower τ τ (Function.update m i l)
          (Function.update m₂ i l) c b 0)
        (hP := fun _ => (F.pushedMarking M hi hJ).towerAfter_birthTower τ τ _ _ c b 0)
        (G := fun _ => 𝟙 _) (lev := fun _ => 0) (len := 0)
        (fun y hy => absurd hy (Nat.not_lt_zero _)) (eR 0 (Nat.zero_le _)) hθ₁ hθ hC' hC
      exact ((hc e₀'.symm hC' hC₀).2.comp g₂).congr (by simp [seqComp]) (by simp [seqComp])
    | succ x ih =>
      intro p hx hp above hst θ C hθ hC
      have hxl : x < (M.path c).length := by omega
      have := F.chain_pos M hci hxl
      have := lanePieceStart_succ M hci (i := i) (J := J) (side := side) (flip := flip)
        (j₀ := j₀) (d := d) (path := path) hxl
      obtain ⟨q, hq⟩ : ∃ q, q = lanePieceStart M i J side flip j₀ d path c x := ⟨_, rfl⟩
      obtain ⟨l₁, hl₁⟩ : ∃ l₁, q + l₁ = pieceEnd M i J side flip j₀ d path c x :=
        ⟨_, Nat.add_sub_of_le (by omega)⟩
      obtain ⟨l₂, rfl⟩ : ∃ l₂, p = q + l₁ + l₂ := ⟨p - (q + l₁), by omega⟩
      obtain ⟨⟨eB, -⟩, eE⟩ := F.birthShift_stations M hi hJ hci hcJ hc₀ hxl.le
      have hle := (hB _ hx).1
      rw [← hq] at eB
      rw [← hl₁] at eE
      obtain ⟨f₂, hf₂⟩ := M.exists_freeBirth (k := k) (eupd (l + W)) hbT
        (t := F.stationTuple M hi hJ τ (decide (j₀ ≤ (M.path c)[x].1))) hxl rfl rfl
        (hK x) (hK (x + 1))
      have hfree := M.isFreeLift_birthStep (t := τT) hbT (by rw [eupd, Function.update_self]) rfl
        (fun e he => ⟨rfl, by rw [eupd, Function.update_of_ne he]⟩) hxl (f := fp x)
        (by simpa [junctionPosition, M.stepLevel_eq_getD] using hfp x hxl)
      rw [M.stepLevel_eq hxl] at hfree
      obtain ⟨θ₁, C₁', hs₁, hθ₁, hC₁', g⟩ := F.exists_birthPass M hi hJ hci hcJ hc₀ hcol hb' hK
        hβ hcaps hτ hgS hxl hq hl₁ hp (birthShift_step _ x)
        (fun y hy => by
          simpa [junctionPosition, List.getD_eq_getElem?_getD] using hGp y (by omega))
        (eS q _ (by omega) eB) (eS (q + l₁) _ (by omega) (eE hxl).1)
        (eR x hxl.le) (eR _ hx) hfree hf₂ hst hθ hC
      refine ((ih q hxl.le hq _ hs₁ θ₁ C₁' hθ₁ hC₁').comp g).congr ?_ ?_
      · rw [seqComp_add Gp (q + l₁) l₂, seqComp_add Gp q l₁]
        simp only [Category.assoc]
      · exact Category.assoc _ _ _
  obtain ⟨hsL, -⟩ := F.isOffState_take M hi hJ hci hc₀ H.pos H.lt le_rfl (above := false)
    fun g => absurd g (lt_irrefl _)
  rw [stL] at hsL
  obtain ⟨θ₂, C₂', hθ₂, hC₂'⟩ := F.exists_offStation M hi hJ hci hcJ hc₀ hcol hb' hK hβ hτ hgS
    false hsL _ (eS _ _ le_rfl (by simp [birthShift]))
    ((F.pushedMarking M hi hJ).towerAfter_birthTower τ τ _ _ c b _)
    (eR _ le_rfl) (M.towerAfter_birthTower τT τT _ _ c b _) (k := k)
  obtain ⟨eb', eX, hc⟩ := F.exists_straightStation M hi hJ hbT H₂
    (by rw [List.take_length, grownMultiplicity_circuit (M.isCircuit c) (eupd _)])
    (by rw [List.take_length,
      grownMultiplicity_circuit ((F.pushedMarking M hi hJ).isCircuit c) (eupd _)])
    hpar sL eband hA₂ hθ₂
  exact ((station _ _ le_rfl stL.symm false hsL θ₂ C₂' hθ₂ hC₂').comp
    (hc eL' hC₂' hC₁).1).congr (Category.assoc _ _ _) (Category.assoc _ _ _)

include hci hcJ hc₀ hm₂ hb hn hτ hA hA₂ hgS h hw h₂ hw₂ H H₂ in
/-- **An annulus dying off the band is carried** by that of the diagram. -/
theorem exists_isCarried_death
    {G : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m₂ i l) ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i l)}
    (hG : IsDeathMovie (F.pushedMarking M hi hJ) τ τ (Function.update m₂ i l)
      (Function.update m i l) c b ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _)
      ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _) G)
    {f : M.colourArrow k τT (Function.update m₂ i (l + W)) ⟶
      M.colourArrow k τT (Function.update m i (l + W))}
    (hf : IsDeathMovie M τT τT (Function.update m₂ i (l + W)) (Function.update m i (l + W)) c b
      (M.towerAfter_colourTower _ _) (M.towerAfter_colourTower _ _) f) :
    ∃ (C : M.colourArrow k τT (Function.update m i (l + W)) ⟶ H.offArrow k false
        (F.stationShift M hi hJ τ c false 0) gS (F.stationGap M hi hJ τ false)
        (IsOffSite.planar_nil (n₁ + n₂)))
      (C₂ : M.colourArrow k τT (Function.update m₂ i (l + W)) ⟶ H₂.offArrow k false
        (F.stationShift M hi hJ τ c false 0) gS (F.stationGap M hi hJ τ false)
        (IsOffSite.planar_nil (n₁ + n₂))),
      IsWindowIso (2 * j₀) 1 3 C ∧ IsWindowIso (2 * j₀) 1 3 C₂ ∧
      ∀ (eb : H.offArrow k false (F.stationShift M hi hJ τ c false 0) 0
            (F.stationGap M hi hJ τ false) hβ =
          h.bandArrow hw k (F.topLower M hi hJ τ) (F.topUpper M hi hJ τ) (l + W) W 0)
        (eb₂ : H₂.offArrow k false (F.stationShift M hi hJ τ c false 0) 0
            (F.stationGap M hi hJ τ false) hβ =
          h₂.bandArrow hw₂ k (F.topLower M hi hJ τ) (F.topUpper M hi hJ τ) (l + W) W 0),
        IsOffSite.IsCarried (eqToHom eb₂ ≫ θA₂) (eqToHom eb ≫ θA) C₂ C G f := by
  obtain ⟨hcol, hb', hbT, eband, hcaps, hK, eupd, hpar⟩ :=
    F.offAnnulus_setting M hi hci hcJ hm₂ hb (h := h) (hw := hw) (H := H) hn
  obtain ⟨st₀, stL, -, hE, hB⟩ := F.stations_spec M hi hJ hci hcJ hc₀
  obtain ⟨-, -, -, _, _, _, _, _, ⟨hseq, -⟩, eG⟩ := hG
  obtain ⟨-, -, -, _, _, _, _, _, ⟨hseq', -⟩, ef⟩ := hf
  have h2 := M.one_lt_length_path c
  have h2' := (F.pushedMarking M hi hJ).one_lt_length_path c
  have e₀ : (F.pushedMarking M hi hJ).colourTower τ (Function.update m₂ i l) =
      (F.pushedMarking M hi hJ).deathTower τ τ (Function.update m₂ i l) (Function.update m i l)
        c b 0 := by simp [TangleMarking.deathTower]
  have eL : (F.pushedMarking M hi hJ).deathTower τ τ (Function.update m₂ i l)
      (Function.update m i l) c b ((F.pushedMarking M hi hJ).path c).length =
      (F.pushedMarking M hi hJ).colourTower τ (Function.update m i l) := by
    simp [TangleMarking.deathTower, show ((F.pushedMarking M hi hJ).path c).length ≠ 0 by omega]
  have e₀' : M.colourTower τT (Function.update m₂ i (l + W)) = M.deathTower τT τT
      (Function.update m₂ i (l + W)) (Function.update m i (l + W)) c b 0 := by
    simp [TangleMarking.deathTower]
  have eL' : M.deathTower τT τT (Function.update m₂ i (l + W)) (Function.update m i (l + W)) c b
      (M.path c).length = M.colourTower τT (Function.update m i (l + W)) := by
    simp [TangleMarking.deathTower, show (M.path c).length ≠ 0 by omega]
  obtain ⟨Gp, hGp, rfl⟩ := exists_arrowMoves
    ((F.pushedMarking M hi hJ).towerAfter_deathTower τ τ _ _ c b) hseq e₀ eL eG
  obtain ⟨fp, hfp, rfl⟩ := exists_arrowMoves
    (M.towerAfter_deathTower τT τT _ _ c b) hseq' e₀' eL' ef
  have eS : ∀ p n δ, p + n = ((F.pushedMarking M hi hJ).path c).length →
      deathShift ((F.pushedMarking M hi hJ).path c).length n = δ →
      (F.pushedMarking M hi hJ).deathTower τ τ (Function.update m₂ i l) (Function.update m i l)
        c b p = levelTower u T'.layers (cableBase (Function.update m i l))
          (grownMultiplicity T'.layers (Function.update m i l)
            (((F.pushedMarking M hi hJ).path c).take n)) b
          (F.stationFine M hi hJ τ c δ) := fun p n δ hp e => by
    obtain rfl : n = ((F.pushedMarking M hi hJ).path c).length - p := by omega
    rw [← e]
    exact (F.pushedMarking M hi hJ).deathTower_eq (eupd l) (by omega)
  have eR : ∀ p n δ, p + n = (M.path c).length → deathShift (M.path c).length n = δ →
      M.deathTower τT τT (Function.update m₂ i (l + W)) (Function.update m i (l + W)) c b p =
      stateTower T.layers (cableBase (Function.update m i (l + W)))
        (grownMultiplicity T.layers (Function.update m i (l + W)) ((M.path c).take n))
        (configPieces u T.layers (cableBase (Function.update m i (l + W)))
          (grownMultiplicity T.layers (Function.update m i (l + W)) ((M.path c).take n))
          (turnbackWords u T.layers (cableBase (Function.update m i (l + W)))
            (grownMultiplicity T.layers (Function.update m i (l + W)) ((M.path c).take n)) b))
        (M.levelShift fun e => -τT e + if e = c then δ else 0) := fun p n δ hp e => by
    obtain rfl : n = (M.path c).length - p := by omega
    rw [← e, M.deathTower_eq (eupd (l + W)) (show p ≤ (M.path c).length by omega),
      M.grownTower_eq_config hbT]
  have s₀ : deathShift (M.path c).length 0 = 0 := by simp [deathShift]
  have sL : deathShift (M.path c).length (M.path c).length = 0 := by simp [deathShift]
  obtain ⟨C₀, hC₀⟩ := F.exists_firstCut M hi hJ hτ hgS H (c := c) (k := k)
  obtain ⟨C₁, hC₁⟩ := F.exists_firstCut M hi hJ hτ hgS H₂ (c := c) (k := k)
  refine ⟨C₀, C₁, hC₀, hC₁, fun eb eb₂ => ?_⟩
  have station : ∀ y x p, y + x = (M.path c).length →
      p + lanePieceStart M i J side flip j₀ d path c x =
        ((F.pushedMarking M hi hJ).path c).length → ∀ above,
      IsOffState T T' i J side flip j₀ d path c above ((M.path c).take x)
        (((F.pushedMarking M hi hJ).path c).take
          (lanePieceStart M i J side flip j₀ d path c x)) →
      ∀ (θ : (hK x).offArrow k above
          (F.stationShift M hi hJ τ c above (deathShift (M.path c).length x)) 0
          (F.stationGap M hi hJ τ above) hβ ⟶ towerArrow k u.length _
            ((F.pushedMarking M hi hJ).towerAfter_deathTower τ τ (Function.update m₂ i l)
              (Function.update m i l) c b p))
        (C : towerArrow k u.length _ (M.towerAfter_deathTower τT τT (Function.update m₂ i (l + W))
            (Function.update m i (l + W)) c b y) ⟶ (hK x).offArrow k above
          (F.stationShift M hi hJ τ c above (deathShift (M.path c).length x)) gS
          (F.stationGap M hi hJ τ above) (IsOffSite.planar_nil (n₁ + n₂))),
      F.IsOffCut M (hK x) hβ (((F.pushedMarking M hi hJ).path c).take
          (lanePieceStart M i J side flip j₀ d path c x))
        (F.stationFine M hi hJ τ c (deathShift (M.path c).length x)) θ →
      IsWindowIso (2 * j₀) 1 3 C →
      IsOffSite.IsCarried (eqToHom eb₂ ≫ θA₂) θ C₁ C
        (eqToHom (towerArrow_congr e₀
          ((F.pushedMarking M hi hJ).towerAfter_colourTower τ (Function.update m₂ i l))
          ((F.pushedMarking M hi hJ).towerAfter_deathTower τ τ _ _ c b 0)) ≫
          seqComp (X := fun y => towerArrow k u.length _
            ((F.pushedMarking M hi hJ).towerAfter_deathTower τ τ (Function.update m₂ i l)
              (Function.update m i l) c b y)) Gp p)
        (eqToHom (towerArrow_congr e₀' (M.towerAfter_colourTower τT (Function.update m₂ i (l + W)))
          (M.towerAfter_deathTower τT τT _ _ c b 0)) ≫
          seqComp (X := fun y => towerArrow k u.length _
            (M.towerAfter_deathTower τT τT (Function.update m₂ i (l + W))
              (Function.update m i (l + W)) c b y)) fp y) := by
    intro y
    induction y with
    | zero =>
      intro x p hyx hp above hst θ C hθ hC
      obtain rfl : x = (M.path c).length := by omega
      rw [stL] at hp
      obtain rfl : p = 0 := by omega
      have hsL := (F.isOffState_take M hi hJ hci hc₀ H.pos H.lt le_rfl (above := false)
        fun g => absurd g (lt_irrefl _)).1
      obtain ⟨θ₁, C', hθ₁, hC'⟩ := F.exists_offStation M hi hJ hci hcJ hc₀ hcol hb' hK hβ hτ hgS
        false hsL _ (eS 0 _ _ (by omega) (by simp [stL, deathShift]))
        ((F.pushedMarking M hi hJ).towerAfter_deathTower τ τ _ _ c b 0)
        (eR 0 _ _ (Nat.zero_add _) rfl) (M.towerAfter_deathTower τT τT _ _ c b 0) (k := k)
      obtain ⟨eb', eX, hc⟩ := F.exists_straightStation M hi hJ hbT H₂
        (by rw [List.take_length, grownMultiplicity_circuit (M.isCircuit c) (eupd _)])
        (by rw [stL, List.take_length,
          grownMultiplicity_circuit ((F.pushedMarking M hi hJ).isCircuit c) (eupd _)])
        hpar sL eband hA₂ hθ₁
      have g₂ := F.isCarried_turnMoves M hi hJ hci hcJ hc₀ hcol hK hβ hcaps hsL hst
        (fun _ _ _ => Iff.rfl)
        (P := fun _ => (F.pushedMarking M hi hJ).deathTower τ τ (Function.update m₂ i l)
          (Function.update m i l) c b 0)
        (hP := fun _ => (F.pushedMarking M hi hJ).towerAfter_deathTower τ τ _ _ c b 0)
        (G := fun _ => 𝟙 _) (lev := fun _ => 0) (len := 0)
        (fun y hy => absurd hy (Nat.not_lt_zero _)) (eR 0 _ _ (Nat.zero_add _) rfl) hθ₁ hθ hC' hC
      exact ((hc e₀'.symm hC' hC₁).2.comp g₂).congr (by simp [seqComp]) (by simp [seqComp])
    | succ y ih =>
      intro x p hyx hp above hst θ C hθ hC
      have hxl : x < (M.path c).length := by omega
      have := F.chain_pos M hci hxl
      have := lanePieceStart_succ M hci (i := i) (J := J) (side := side) (flip := flip)
        (j₀ := j₀) (d := d) (path := path) hxl
      have := (hB (x + 1) hxl).1
      obtain ⟨q, hq⟩ : ∃ q, q + lanePieceStart M i J side flip j₀ d path c (x + 1) =
          ((F.pushedMarking M hi hJ).path c).length := ⟨_, Nat.sub_add_cancel (by omega)⟩
      obtain ⟨l₁, hl₁⟩ : ∃ l₁, q + l₁ + pieceEnd M i J side flip j₀ d path c x =
          ((F.pushedMarking M hi hJ).path c).length := ⟨lanePieceStart M i J side flip j₀ d path c
            (x + 1) - pieceEnd M i J side flip j₀ d path c x, by omega⟩
      obtain ⟨l₂, rfl⟩ : ∃ l₂, p = q + l₁ + l₂ := ⟨p - (q + l₁), by omega⟩
      obtain ⟨⟨-, eB⟩, eE⟩ := F.birthShift_stations M hi hJ hci hcJ hc₀ hxl.le
      obtain ⟨⟨-, eB'⟩, -⟩ := F.birthShift_stations M hi hJ hci hcJ hc₀ (x := x + 1) hxl
      obtain ⟨above₁, hside⟩ : ∃ above₁ : Bool, ∀ g : x + 1 < (M.path c).length,
          above₁ = decide (j₀ ≤ (M.path c)[x + 1].1) :=
        ⟨decide (j₀ ≤ ((M.path c).getD (x + 1) (0, 0)).1), fun g => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem g, Option.getD_some]⟩
      have hs₁ := (F.isOffState_take M hi hJ hci hc₀ H.pos H.lt (x := x + 1) hxl
        fun g _ => hside g).1
      obtain ⟨f₂, hf₂⟩ := M.exists_freeDeath (k := k) (eupd (l + W)) hbT
        (t := F.stationTuple M hi hJ τ (decide (j₀ ≤ (M.path c)[x].1))) hxl rfl rfl
        (hK x) (hK (x + 1))
      have hy : y < (M.path c).length := by omega
      have ey : (M.path c).length - 1 - y = x := by omega
      have hfree := M.isFreeLift_deathStep (t := τT) hbT (by rw [eupd, Function.update_self]) rfl
        (fun e he => ⟨rfl, by rw [eupd, Function.update_of_ne he]⟩) hy (f := fp y)
        (by simpa [junctionPosition, M.stepLevel_eq_getD] using hfp y hy)
      simp only [ey, M.stepLevel_eq hxl] at hfree
      obtain ⟨θ₁, C₁', hθ₁, hC₁', g⟩ := F.exists_deathPass M hi hJ hci hcJ hc₀ hcol hb' hK
        hβ hcaps hτ hgS hxl hq hl₁ hp (deathShift_step _ x)
        (fun y hy => by
          simpa [junctionPosition, List.getD_eq_getElem?_getD] using hGp y (by omega))
        (eS q _ _ hq eB') (eS (q + l₁) _ _ hl₁ (eE hxl).2) (eS _ _ _ hp eB)
        (eR (y + 1) x _ hyx rfl) (eR y (x + 1) _ (by omega) rfl) hfree hf₂ hs₁ hst hθ hC
      refine ((ih (x + 1) q (by omega) hq _ hs₁ θ₁ C₁' hθ₁ hC₁').comp g).congr ?_ ?_
      · rw [seqComp_add Gp (q + l₁) l₂, seqComp_add Gp q l₁]
        simp only [Category.assoc]
      · exact Category.assoc _ _ _
  obtain ⟨hs₀, -⟩ := F.isOffState_take M hi hJ hci hc₀ H.pos H.lt (Nat.zero_le _) (above := false)
    fun _ g => absurd g (lt_irrefl 0)
  obtain ⟨θ₂, C₂', hθ₂, hC₂'⟩ := F.exists_offStation M hi hJ hci hcJ hc₀ hcol hb' hK hβ hτ hgS
    false hs₀ _ (eS _ _ _ (by rw [st₀]; rfl) (by simp [st₀, deathShift]))
    ((F.pushedMarking M hi hJ).towerAfter_deathTower τ τ _ _ c b
      ((F.pushedMarking M hi hJ).path c).length)
    (eR _ 0 _ rfl rfl) (M.towerAfter_deathTower τT τT _ _ c b _) (k := k)
  obtain ⟨eb', eX, hc⟩ := F.exists_straightStation M hi hJ hbT H
    (by funext s; simp [grownMultiplicity]) (by funext s; simp [st₀, grownMultiplicity])
    (fun _ => Iff.rfl) s₀ eband hA hθ₂
  exact ((station _ 0 _ rfl (by rw [st₀]; rfl) false hs₀ θ₂ C₂' hθ₂ hC₂').comp
    (hc eL' hC₂' hC₀).1).congr (Category.assoc _ _ _) (Category.assoc _ _ _)

end Drivers

end BandFrame

end FoamCat

end
