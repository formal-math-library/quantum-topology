/-
Deaths of a component off the band, marked at its level, carried through the top cuts.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandGenMarked
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.MarkedSpine

/-!
# Deaths marked at the band

An annulus of a component off the band whose mark is at the level of the band dies piece by piece
along its way.  The spine of the death runs along the way of the marking turned back over the
bridge at the mark; a piece on the side of the first one is seen from the pushed marking, through
the changes of states between the two.

## Main results

* `FoamCat.BandFrame.exists_isCarried_markedDeath`: **deaths at a mark at the band are carried**.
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

section Piece

variable {c : Fin r} (hci : c ≠ i) (hcJ : some c ≠ J) (hc₁ : (M.point c).1 = j₀)
  {mT m' : Fin r → ℕ} {a : ℕ}
  (hcol : ∀ y : TangleStrand r,
    cableBase mT y.1 = cabledWidth (cableBase m') (pushOffStrands i J side flip y))
  (ha : a ≤ m' c) {k : Type} [Field k] {n₁ n₂ : ℕ}
  (hK : ∀ n, IsOffSite u T.layers (cableBase mT) j₀ (min posZ posW) n₁ n₂
    (grownMultiplicity T.layers mT ((M.path c).take n))
    (turnbackWords u T.layers (cableBase mT) (grownMultiplicity T.layers mT ((M.path c).take n)) a))
  (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) (offBand m' J M i (min posZ posW)))
  {τ τT : Fin r → ℤ}
  (hτ : ∀ l, l ≠ j₀ → M.levelShift (fun e => -τT e) l = M.levelShift (fun e => -τ e) l)
  {gS : ℤ} (hgS : M.levelShift (fun e => -τ e) j₀ + gS = M.levelShift (fun e => -τT e) j₀)

include hci hcJ hc₁ hcol ha hτ hgS in
/-- **A piece is carried backwards**, seen from a marking with the mark of `c` on its side. -/
theorem exists_markedDeathPass {x : ℕ} (hx : x < (M.path c).length) {above : Bool}
    (hab : above = decide (j₀ ≤ (M.path c)[x].1)) {N : TangleMarking T'}
    (hN : F.IsMarkedBeside M hi hJ c N above) {Js Jt : List (ℕ × ℕ)}
    (hS : IsOffState T T' i J side flip j₀ d path c above ((M.path c).take x) Js)
    (hS' : IsOffState T T' i J side flip j₀ d path c above ((M.path c).take (x + 1)) Jt)
    (hJst : ∀ b t, (b < pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 (M.path c)[x].1 ∨
        blockBottom (pushOffStrands i J side flip) T.layers ((M.path c)[x].1 + 1) +
          (if (M.path c)[x].1 < j₀ then 0 else 2) ≤ b) → ((b, t) ∈ Js ↔ (b, t) ∈ Jt))
    {P : ℕ → List TowerStage} {hP : ∀ y, towerAfter u.length (P y) = v.length}
    {G : ∀ y, towerArrow k u.length (P y) (hP y) ⟶ towerArrow k u.length (P (y + 1)) (hP (y + 1))}
    {lev : ℕ → ℕ} {len : ℕ}
    (hG : ∀ y < len,
      pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 (M.path c)[x].1 ≤ lev y ∧
        lev y < blockBottom (pushOffStrands i J side flip) T.layers ((M.path c)[x].1 + 1) +
          (if (M.path c)[x].1 < j₀ then 0 else 2) ∧
        IsStageMove (2 * lev y) (P y) (P (y + 1)) (hP y) (hP (y + 1)) (G y))
    (eP : P 0 = levelTower u T'.layers (cableBase m') (grownMultiplicity T'.layers m' Jt) a
      (F.markedFine N τ c (deathShift (M.path c).length (x + 1))))
    {m₂ : Fin r → ℕ} (hm₂ : m₂ = Function.update mT c (mT c + 2)) (haT : a ≤ mT c)
    {R R' : List TowerStage} {hR : towerAfter u.length R = v.length}
    {hR' : towerAfter u.length R' = v.length}
    (eR : R = stateTower T.layers (cableBase mT)
      (grownMultiplicity T.layers mT ((M.path c).take (x + 1)))
      (configPieces u T.layers (cableBase mT)
        (grownMultiplicity T.layers mT ((M.path c).take (x + 1)))
        (turnbackWords u T.layers (cableBase mT)
          (grownMultiplicity T.layers mT ((M.path c).take (x + 1))) a))
      (M.levelShift fun e => -τT e +
        if e = c then deathShift (M.path c).length (x + 1) else 0))
    (eR' : R' = stateTower T.layers (cableBase mT)
      (grownMultiplicity T.layers mT ((M.path c).take x))
      (configPieces u T.layers (cableBase mT) (grownMultiplicity T.layers mT ((M.path c).take x))
        (turnbackWords u T.layers (cableBase mT)
          (grownMultiplicity T.layers mT ((M.path c).take x)) a))
      (M.levelShift fun e => -τT e + if e = c then deathShift (M.path c).length x else 0))
    {fT : towerArrow k u.length R hR ⟶ towerArrow k u.length R' hR'}
    (hfT : IsFreeLift (2 * (M.path c)[x].1) 3 fT)
    {θ : (hK x).offArrow k above
      (F.markedShift M hi hJ τ c above (deathShift (M.path c).length x)) 0
      (F.markedGap M hi hJ τ c above) hβ ⟶ towerArrow k u.length (P len) (hP len)}
    (hθ : F.IsOffCut M (hK x) hβ Js (F.markedFine N τ c (deathShift (M.path c).length x)) θ)
    {C : towerArrow k u.length R' hR' ⟶ (hK x).offArrow k above
      (F.markedShift M hi hJ τ c above (deathShift (M.path c).length x)) gS
      (F.markedGap M hi hJ τ c above) (IsOffSite.planar_nil (n₁ + n₂))}
    (hC : IsWindowIso (2 * j₀) 1 3 C) :
    ∃ (θ₁ : (hK (x + 1)).offArrow k above
          (F.markedShift M hi hJ τ c above (deathShift (M.path c).length (x + 1))) 0
          (F.markedGap M hi hJ τ c above) hβ ⟶ towerArrow k u.length (P 0) (hP 0))
      (C₁ : towerArrow k u.length R hR ⟶ (hK (x + 1)).offArrow k above
        (F.markedShift M hi hJ τ c above (deathShift (M.path c).length (x + 1))) gS
        (F.markedGap M hi hJ τ c above) (IsOffSite.planar_nil (n₁ + n₂))),
      F.IsOffCut M (hK (x + 1)) hβ Jt
          (F.markedFine N τ c (deathShift (M.path c).length (x + 1))) θ₁ ∧
        IsWindowIso (2 * j₀) 1 3 C₁ ∧
        IsOffSite.IsCarried θ₁ θ C₁ C
          (seqComp (X := fun y => towerArrow k u.length (P y) (hP y)) G len) fT := by
  subst hab
  obtain ⟨θ₁, C₁, hθ₁, hC₁⟩ := F.exists_markedStation M hi hJ hci hcJ hc₁ hcol ha hK hβ hτ hgS
    hN hS' _ eP (hP 0) eR hR (k := k)
  obtain ⟨f, hf⟩ := M.exists_freeDeath (k := k) hm₂ haT
    (t := F.markedTuple M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1))) hx rfl rfl (hK x) (hK (x + 1))
  exact ⟨θ₁, C₁, hθ₁, hC₁, F.isCarried_markedPiece M hi hJ hci hcJ hc₁ hcol ha hK hβ hx
    (.inr ⟨rfl, rfl⟩) hN hS' hS (fun b t hb => (hJst b t hb).symm) (deathShift_step _ x)
    hG eR eR' hfT hf hθ₁ hθ hC₁ hC⟩

end Piece

section Drivers

variable {c : Fin r} (hci : c ≠ i) (hcJ : some c ≠ J) (hc₁ : (M.point c).1 = j₀)
  {m m₂ : Fin r → ℕ} {a₀ a₂ l W n₁ n₂ b : ℕ}
  (hm₂ : ∀ N, Function.update m₂ i N = Function.update (Function.update m i N) c
    (Function.update m i N c + 2))
  (hb : b ≤ m c)
  {h : M.IsBandSite m i a₀ (min posZ posW)}
  {hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W}
  {h₂ : M.IsBandSite m₂ i a₂ (min posZ posW)}
  {hw₂ : (M.siteLevel m₂ i)[M.besidePlace i (min posZ posW)]? = some W} {k : Type} [Field k]
  [CharZero k]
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

include hci hcJ hc₁ hm₂ hb hn hτ hA hA₂ hgS h hw h₂ hw₂ H H₂ in
/-- **An annulus dying at a mark at the band is carried** by that of the diagram. -/
theorem exists_isCarried_markedDeath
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
  have h2 := M.one_lt_length_path c
  have h0 : 0 < (M.path c).length := by omega
  obtain ⟨st₀, hfour, hlast, hstep⟩ := F.markedWay_spec M hi hJ hci hcJ hc₁
  obtain ⟨hN', N₀, N₁, hT₀, hT₁, hN₀, hlev, hget, hmem⟩ :=
    F.exists_markingsBack M hi hJ hci hcJ hc₁ H.pos H.lt h0
  obtain ⟨L, hL⟩ : ∃ L, ((F.pushedMarking M hi hJ).path c).length = L := ⟨_, rfl⟩
  rw [hL] at hfour hlast hstep hget
  have L₁ := hT₁.length_path
  have L₀ := hT₀.length_path
  obtain ⟨F₂, Fs, B, A, E', E, hmv, hBA, hsq, hE', hE, hx₀⟩ :=
    hT₀.exists_deathSpine hT₁ hb' hL hfour (eupd l) hG
  obtain ⟨q₃, hq₃⟩ : ∃ q, q + 3 = L := ⟨L - 3, by omega⟩
  have em : Function.update m₂ i l = addTwo (Function.update m i l) c := eupd l
  have eT : N₀.colourTower τ (Function.update m₂ i l) =
      N₀.wayTower τ (Function.update m i l) c b 1 (L - 0) := by
    rw [em, N₀.wayTower_full 1 (by omega)]
  have eT' : (F.pushedMarking M hi hJ).wayTower τ (Function.update m i l) c b 1
      (L - (q₃ + 2 + 1)) = (F.pushedMarking M hi hJ).colourTower τ (Function.update m i l) := by
    rw [show L - (q₃ + 2 + 1) = 0 by omega, TangleMarking.wayTower_zero]
  obtain ⟨x₀, rfl⟩ := hx₀ q₃ hq₃
    (towerArrow_congr eT (N₀.towerAfter_colourTower τ _) (N₀.towerAfter_wayTower τ _ c b 1 _))
    (towerArrow_congr eT' ((F.pushedMarking M hi hJ).towerAfter_wayTower τ _ c b 1 _)
      ((F.pushedMarking M hi hJ).towerAfter_colourTower τ _))
  obtain ⟨-, -, -, _, _, _, _, _, ⟨hseq', -⟩, ef⟩ := hf
  have e₀' : M.colourTower τT (Function.update m₂ i (l + W)) = M.deathTower τT τT
      (Function.update m₂ i (l + W)) (Function.update m i (l + W)) c b 0 := by
    simp [TangleMarking.deathTower]
  have eL' : M.deathTower τT τT (Function.update m₂ i (l + W)) (Function.update m i (l + W)) c b
      (M.path c).length = M.colourTower τT (Function.update m i (l + W)) := by
    simp [TangleMarking.deathTower, show (M.path c).length ≠ 0 by omega]
  obtain ⟨fp, hfp, rfl⟩ := exists_arrowMoves
    (M.towerAfter_deathTower τT τT _ _ c b) hseq' e₀' eL' ef
  have eR : ∀ y n δ, y + n = (M.path c).length → deathShift (M.path c).length n = δ →
      M.deathTower τT τT (Function.update m₂ i (l + W)) (Function.update m i (l + W)) c b y =
      stateTower T.layers (cableBase (Function.update m i (l + W)))
        (grownMultiplicity T.layers (Function.update m i (l + W)) ((M.path c).take n))
        (configPieces u T.layers (cableBase (Function.update m i (l + W)))
          (grownMultiplicity T.layers (Function.update m i (l + W)) ((M.path c).take n))
          (turnbackWords u T.layers (cableBase (Function.update m i (l + W)))
            (grownMultiplicity T.layers (Function.update m i (l + W)) ((M.path c).take n)) b))
        (M.levelShift fun e => -τT e + if e = c then δ else 0) := fun y n δ hy e => by
    obtain rfl : n = (M.path c).length - y := by omega
    rw [← e, M.deathTower_eq (eupd (l + W)) (show y ≤ (M.path c).length by omega),
      M.grownTower_eq_config hbT]
  -- the towers seen from a marking
  have eW : ∀ (N : TangleMarking T') (y : ℕ) (δ : ℤ),
      (if y = 0 ∨ (N.path c).length ≤ y then 0 else (1 : ℤ)) = δ →
      N.wayTower τ (Function.update m i l) c b 1 y =
        levelTower u T'.layers (cableBase (Function.update m i l))
          (grownMultiplicity T'.layers (Function.update m i l) ((N.path c).take y)) b
          (F.markedFine N τ c δ) := by
    rintro N y _ rfl
    rfl
  have wrap : decide (j₀ ≤ ((M.path c)[(M.path c).length - 1]'(by omega)).1) =
      !decide (j₀ ≤ ((M.path c)[0]).1) := by
    have e := sides_around M H.pos H.lt (show (M.path c).length - 1 < (M.path c).length by omega)
      (by rw [show (M.path c).length - 1 + 1 = (M.path c).length by omega, M.pathPoint_length,
        M.pathPoint_zero, hc₁])
    simpa [show (M.path c).length - 1 + 1 = (M.path c).length by omega] using e
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, decide (j₀ ≤ ((M.path c)[0]).1) = s₀ := ⟨_, rfl⟩
  rw [hs₀] at hN' hN₀ wrap
  obtain ⟨hsF, hsL⟩ := F.isOffState_ends M hi hJ hci hcJ H.pos H.lt false
  obtain ⟨C₀, hC₀⟩ := F.exists_firstCut M hi hJ hτ hgS H (c := c) (k := k)
  obtain ⟨C₁, hC₁⟩ := F.exists_firstCut M hi hJ hτ hgS H₂ (c := c) (k := k)
  refine ⟨C₀, C₁, hC₀, hC₁, fun eb eb₂ => ?_⟩
  -- the moves done, in the band sum and in the diagram
  let Φ : ∀ q, (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m₂ i l) ⟶
      N₀.wayArrow τ (Function.update m i l) c b k 1 (L - q) := fun q => E' ≫ E ≫
    eqToHom (towerArrow_congr eT (N₀.towerAfter_colourTower τ _)
      (N₀.towerAfter_wayTower τ _ c b 1 _)) ≫
    seqComp (X := fun p => N₀.wayArrow τ (Function.update m i l) c b k 1 (L - p)) Fs q
  let ψ : ∀ y, M.colourArrow k τT (Function.update m₂ i (l + W)) ⟶ towerArrow k u.length _
      (M.towerAfter_deathTower τT τT (Function.update m₂ i (l + W))
        (Function.update m i (l + W)) c b y) := fun y =>
    eqToHom (towerArrow_congr e₀' (M.towerAfter_colourTower τT (Function.update m₂ i (l + W)))
      (M.towerAfter_deathTower τT τT _ _ c b 0)) ≫
    seqComp (X := fun y => towerArrow k u.length _
      (M.towerAfter_deathTower τT τT (Function.update m₂ i (l + W))
        (Function.update m i (l + W)) c b y)) fp y
  let R₁ : ℕ → ℕ → ℕ → Prop := fun y n q =>
    ∀ (θ : (hK n).offArrow k s₀ (F.markedShift M hi hJ τ c s₀ (deathShift (M.path c).length n)) 0
          (F.markedGap M hi hJ τ c s₀) hβ ⟶
        (F.pushedMarking M hi hJ).wayArrow τ (Function.update m i l) c b k 1 (L - (q + 2)))
      (C : towerArrow k u.length _ (M.towerAfter_deathTower τT τT (Function.update m₂ i (l + W))
          (Function.update m i (l + W)) c b y) ⟶ (hK n).offArrow k s₀
        (F.markedShift M hi hJ τ c s₀ (deathShift (M.path c).length n)) gS
        (F.markedGap M hi hJ τ c s₀) (IsOffSite.planar_nil (n₁ + n₂))),
      F.IsOffCut M (hK n) hβ (((F.pushedMarking M hi hJ).path c).take (L - (q + 2)))
        (F.markedFine (F.pushedMarking M hi hJ) τ c (deathShift (M.path c).length n)) θ →
      IsWindowIso (2 * j₀) 1 3 C →
      IsOffSite.IsCarried (eqToHom eb₂ ≫ θA₂) θ C₁ C (Φ q ≫ B q ≫ A q) (ψ y)
  let R₂ : ℕ → ℕ → ℕ → Prop := fun y n q =>
    ∀ (θ : (hK n).offArrow k (!s₀)
          (F.markedShift M hi hJ τ c (!s₀) (deathShift (M.path c).length n)) 0
          (F.markedGap M hi hJ τ c (!s₀)) hβ ⟶
        N₀.wayArrow τ (Function.update m i l) c b k 1 (L - q))
      (C : towerArrow k u.length _ (M.towerAfter_deathTower τT τT (Function.update m₂ i (l + W))
          (Function.update m i (l + W)) c b y) ⟶ (hK n).offArrow k (!s₀)
        (F.markedShift M hi hJ τ c (!s₀) (deathShift (M.path c).length n)) gS
        (F.markedGap M hi hJ τ c (!s₀)) (IsOffSite.planar_nil (n₁ + n₂))),
      F.IsOffCut M (hK n) hβ ((N₀.path c).take (L - q))
        (F.markedFine N₀ τ c (deathShift (M.path c).length n)) θ →
      IsWindowIso (2 * j₀) 1 3 C →
      IsOffSite.IsCarried (eqToHom eb₂ ≫ θA₂) θ C₁ C (Φ q) (ψ y)
  let Side : ℕ → Bool := fun x => decide (j₀ ≤ ((M.path c).getD x (0, 0)).1)
  have hSide : ∀ x (hx : x < (M.path c).length), Side x = decide (j₀ ≤ (M.path c)[x].1) :=
    fun x hx => by simp [Side, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]
  have side₀ : Side 0 = s₀ := (hSide 0 h0).trans hs₀
  -- the bounds of a piece
  have bounds : ∀ x, x < (M.path c).length →
      lanePieceStart M i J side flip j₀ d path c x < pieceEnd M i J side flip j₀ d path c x ∧
      pieceEnd M i J side flip j₀ d path c x + 2 ≤ L ∧
      (x + 1 < (M.path c).length → pieceEnd M i J side flip j₀ d path c x + 3 ≤ L) ∧
      (0 < x → 0 < lanePieceStart M i J side flip j₀ d path c x) := fun x hx => by
    have := F.chain_pos M hci hx
    refine ⟨by omega, ?_, fun g => ?_, fun g => ?_⟩
    · rcases Nat.lt_or_ge (x + 1) (M.path c).length with g | g
      · have := hstep x g
        omega
      · have := hlast x (by omega)
        omega
    · have := hstep x g
      omega
    · have := F.chain_pos M hci h0
      have := lanePieceStart_mono M (i := i) (J := J) (side := side) (flip := flip) (j₀ := j₀)
        (d := d) (path := path) (c := c) (show 1 ≤ x by omega)
      have := hstep 0 (by omega)
      simp only [Nat.zero_add] at this
      omega
  -- the state of the band sum at a station
  have state : ∀ x (hx : x < (M.path c).length) n p,
      n = x ∧ p = lanePieceStart M i J side flip j₀ d path c x ∨
        n = x + 1 ∧ p = pieceEnd M i J side flip j₀ d path c x → ∀ q, q + 2 + p = L →
      (Side x = s₀ → IsOffState T T' i J side flip j₀ d path c s₀ ((M.path c).take n)
        (((F.pushedMarking M hi hJ).path c).take (L - (q + 2)))) ∧
      (Side x = (!s₀) → IsOffState T T' i J side flip j₀ d path c (!s₀) ((M.path c).take n)
        ((N₀.path c).take (L - q))) := fun x hx n p hp q hq => by
    obtain ⟨g₁, g₂⟩ := F.isOffState_marked M hi hJ hci hcJ hc₁ H.pos H.lt h0 hmem hx hp
    rw [hs₀, ← hSide x hx] at g₁ g₂
    rw [show L - (q + 2) = p by omega, show L - q = p + 2 by omega]
    exact ⟨fun e => e ▸ g₁ e, fun e => e ▸ g₂ (by rw [e]; simp)⟩
  -- outside the band the bridge at the mark is not seen
  have hout : ∀ p, p + 2 ≤ L → ∀ y t,
      (y < blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
        blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2 ≤ y) →
      ((y, t) ∈ (N₀.path c).take (p + 2) ↔
        (y, t) ∈ ((F.pushedMarking M hi hJ).path c).take p) := fun p hp y t hy => by
    rw [hmem p (by omega)]
    refine or_iff_left fun e => ?_
    have g := (bridge_layers (l := 0) e).1
    simp only at g
    omega
  -- the spine passes the changes of states
  have spine : ∀ q len, 0 < q → q + len + 3 ≤ L → EqUpToUnit k ((B q ≫ A q) ≫
      seqComp (X := fun y =>
        (F.pushedMarking M hi hJ).wayArrow τ (Function.update m i l) c b k 1 (L - (q + y + 2)))
        (fun y => F₂ (q + y + 2)) len)
      (seqComp (X := fun y => N₀.wayArrow τ (Function.update m i l) c b k 1 (L - (q + y)))
        (fun y => Fs (q + y)) len ≫ B (q + len) ≫ A (q + len)) := fun q len h₀ hle =>
    eqUpToUnit_seqComp_comm
      (X := fun y => N₀.wayArrow τ (Function.update m i l) c b k 1 (L - (q + y)))
      (Y := fun y =>
        (F.pushedMarking M hi hJ).wayArrow τ (Function.update m i l) c b k 1 (L - (q + y + 2)))
      (f := fun y => Fs (q + y)) (g := fun y => F₂ (q + y + 2))
      (fun y => B (q + y) ≫ A (q + y)) len fun y hy => hsq (q + y) (by omega) (by omega)
  have free : ∀ y x (hx : x < (M.path c).length), y + x + 1 = (M.path c).length →
      IsFreeLift (2 * (M.path c)[x].1) 3 (fp y) := fun y x hx hyx => by
    have hfree := M.isFreeLift_deathStep (t := τT) hbT (by rw [eupd, Function.update_self]) rfl
      (fun e he => ⟨rfl, by rw [eupd, Function.update_of_ne he]⟩)
      (show y < (M.path c).length by omega) (f := fp y)
      (by simpa [junctionPosition, M.stepLevel_eq_getD] using hfp y (by omega))
    simp only [show (M.path c).length - 1 - y = x by omega, M.stepLevel_eq hx] at hfree
    exact hfree
  -- from the end of a piece back to its start
  have piece : ∀ y x (hx : x < (M.path c).length), 0 < x → y + x + 1 = (M.path c).length →
      ((Side x = s₀ → ∀ q, q + 2 + pieceEnd M i J side flip j₀ d path c x = L → R₁ y (x + 1) q) ∧
        (Side x = (!s₀) → ∀ q, q + 2 + pieceEnd M i J side flip j₀ d path c x = L →
          R₂ y (x + 1) q)) →
      (Side x = s₀ → ∀ q, q + 2 + lanePieceStart M i J side flip j₀ d path c x = L →
          R₁ (y + 1) x q) ∧
        (Side x = (!s₀) → ∀ q, q + 2 + lanePieceStart M i J side flip j₀ d path c x = L →
          R₂ (y + 1) x q) := fun y x hx hx₀ hyx ⟨he₁, he₂⟩ => by
    obtain ⟨b₁, b₂, b₃, b₄⟩ := bounds x hx
    have hl := hlast x
    have hch := fun y t => (F.station_change M hi hJ hci hx y t).1
    have hlv := fun p hp hp' => (F.level_piece M hi hJ hci hcJ (x := x) (p := p) hx hp).1 hp'
    refine ⟨fun hs q' hq' => ?_, fun hs q' hq' => ?_⟩
    · obtain ⟨q, hq⟩ : ∃ q, q + 2 + pieceEnd M i J side flip j₀ d path c x = L :=
        ⟨L - 2 - pieceEnd M i J side flip j₀ d path c x, by omega⟩
      obtain ⟨len, rfl⟩ : ∃ len, q' = q + len := ⟨q' - q, by omega⟩
      intro θ C hθ hC
      have hxL : x + 1 < (M.path c).length := by
        rcases Nat.lt_or_ge (x + 1) (M.path c).length with g | g
        · exact g
        · rw [hSide x hx] at hs
          simp [show (M.path c).length - 1 = x by omega, hs] at wrap
      have hS := (state x hx x _ (.inl ⟨rfl, rfl⟩) (q + len) hq').1 hs
      have hS' := (state x hx (x + 1) _ (.inr ⟨rfl, rfl⟩) q hq).1 hs
      rw [← show L - (q + len + 2) = lanePieceStart M i J side flip j₀ d path c x by omega,
        ← show L - (q + 2) = pieceEnd M i J side flip j₀ d path c x by omega] at hch
      obtain ⟨θ₁, C₁', hθ₁, hC₁', g⟩ := F.exists_markedDeathPass M hi hJ hci hcJ hc₁ hcol hb' hK
        hβ hτ hgS hx (hs.symm.trans (hSide x hx)) hN' hS hS' hch
        (P := fun y => (F.pushedMarking M hi hJ).wayTower τ
          (Function.update m i l) c b 1 (L - (q + y + 2)))
        (hP := fun y =>
          (F.pushedMarking M hi hJ).towerAfter_wayTower τ _ c b 1 (L - (q + y + 2)))
        (G := fun y => F₂ (q + y + 2))
        (lev := fun y => (F.pushedMarking M hi hJ).stepLevel c (L - 1 - (q + y + 2))) (len := len)
        (fun y hy => by
          have g := hlv (L - 1 - (q + y + 2)) (by omega) (by omega)
          exact ⟨by simpa [TangleMarking.stepLevel] using g.1,
            by simpa [TangleMarking.stepLevel] using g.2, (hmv (q + y + 2) (by omega)).1⟩)
        (eW _ (L - (q + 2)) _ (if_congr (by omega) rfl rfl)) (eupd (l + W)) hbT
        (eR y (x + 1) _ (by omega) rfl) (eR (y + 1) x _ (by omega) rfl) (free y x hx hyx) hθ hC
      refine (((he₁ hs q hq θ₁ C₁' hθ₁ hC₁').comp g).congr rfl
        (Category.assoc _ _ _)).of_eqUpToUnit ?_
      have e := ((spine q len (by omega) (by omega)).comp_left (Φ q)).symm
      simpa [Φ, seqComp_add Fs q len, Category.assoc] using e
    · obtain ⟨q, hq⟩ : ∃ q, q + 2 + pieceEnd M i J side flip j₀ d path c x = L :=
        ⟨L - 2 - pieceEnd M i J side flip j₀ d path c x, by omega⟩
      obtain ⟨len, rfl⟩ : ∃ len, q' = q + len := ⟨q' - q, by omega⟩
      intro θ C hθ hC
      have hS := (state x hx x _ (.inl ⟨rfl, rfl⟩) (q + len) hq').2 hs
      have hS' := (state x hx (x + 1) _ (.inr ⟨rfl, rfl⟩) q hq).2 hs
      obtain ⟨θ₁, C₁', hθ₁, hC₁', g⟩ := F.exists_markedDeathPass M hi hJ hci hcJ hc₁ hcol hb' hK
        hβ hτ hgS hx (hs.symm.trans (hSide x hx)) hN₀ hS hS'
        (fun y t hy => by
          rw [show L - (q + len) = lanePieceStart M i J side flip j₀ d path c x + 2 by omega,
            show L - q = pieceEnd M i J side flip j₀ d path c x + 2 by omega]
          exact (hmem _ (by omega) (y, t)).trans
            ((or_congr_left (hch y t hy)).trans (hmem _ (by omega) (y, t)).symm))
        (P := fun y => N₀.wayTower τ (Function.update m i l) c b 1 (L - (q + y)))
        (hP := fun y => N₀.towerAfter_wayTower τ _ c b 1 (L - (q + y)))
        (G := fun y => Fs (q + y))
        (lev := fun y => N₀.stepLevel c (L - 1 - (q + y))) (len := len)
        (fun y hy => by
          obtain ⟨p, hp⟩ : ∃ p, p + 2 = L - 1 - (q + y) := ⟨L - 1 - (q + y) - 2, by omega⟩
          have g := hlv p (by omega) (by omega)
          rw [← hget p (by omega), hp] at g
          exact ⟨by simpa [TangleMarking.stepLevel] using g.1,
            by simpa [TangleMarking.stepLevel] using g.2, (hmv (q + y) (by omega)).2⟩)
        (eW _ (L - q) _ (if_congr (by omega) rfl rfl)) (eupd (l + W)) hbT
        (eR y (x + 1) _ (by omega) rfl) (eR (y + 1) x _ (by omega) rfl) (free y x hx hyx) hθ hC
      exact ((he₂ hs q hq θ₁ C₁' hθ₁ hC₁').comp g).congr
        (by simp [Φ, seqComp_add Fs q len, Category.assoc]) (Category.assoc _ _ _)
  -- from the start of a piece back to the end of the one before
  have link : ∀ y x (hx : x + 1 < (M.path c).length), y + x + 1 = (M.path c).length →
      ((Side (x + 1) = s₀ → ∀ q, q + 2 + lanePieceStart M i J side flip j₀ d path c (x + 1) = L →
          R₁ y (x + 1) q) ∧
        (Side (x + 1) = (!s₀) → ∀ q,
          q + 2 + lanePieceStart M i J side flip j₀ d path c (x + 1) = L → R₂ y (x + 1) q)) →
      (Side x = s₀ → ∀ q, q + 2 + pieceEnd M i J side flip j₀ d path c x = L → R₁ y (x + 1) q) ∧
        (Side x = (!s₀) → ∀ q, q + 2 + pieceEnd M i J side flip j₀ d path c x = L →
          R₂ y (x + 1) q) := fun y x hx hyx ⟨he₁, he₂⟩ => by
    have hxl : x < (M.path c).length := by omega
    obtain ⟨hst, hroom⟩ := hstep x hx
    by_cases hj : (M.pathPoint c (x + 1)).1 = j₀
    swap
    · rw [if_neg hj, Nat.add_zero] at hst
      have e := M.sides_off hx hj
      rw [← hSide x hxl, ← hSide (x + 1) hx] at e
      rw [hst, e]
      exact ⟨he₁, he₂⟩
    rw [if_pos hj] at hst
    obtain ⟨b₁, b₂, b₃, -⟩ := bounds x hxl
    have opp := sides_at_band M H.pos H.lt hx hj
    rw [← hSide x hxl, ← hSide (x + 1) hx] at opp
    have hch := fun y t => (F.station_change M hi hJ hci hxl y t).2
    have hlv := fun p hp hp' => (F.level_piece M hi hJ hci hcJ (x := x) (p := p) hxl
      (by omega)).2 hp hp'
    refine ⟨fun hs q' hq' => ?_, fun hs q' hq' => ?_⟩
    · obtain ⟨q, rfl⟩ : ∃ q, q' = q + 2 := ⟨q' - 2, by omega⟩
      intro θ C hθ hC
      have hq : q + 2 + lanePieceStart M i J side flip j₀ d path c (x + 1) = L := by omega
      have hs' : Side (x + 1) = !s₀ := by rw [← hs, opp, Bool.not_not]
      have hS := (state (x + 1) hx (x + 1) _ (.inl ⟨rfl, rfl⟩) q hq).2 hs'
      have hS' := (state x hxl (x + 1) _ (.inr ⟨rfl, rfl⟩) (q + 2) hq').1 hs
      obtain ⟨θ₁, C₁', hθ₁, hC₁'⟩ := F.exists_markedStation M hi hJ hci hcJ hc₁ hcol hb' hK hβ hτ
        hgS hN₀ hS _ (eW N₀ (L - q) _ (if_congr (by omega) rfl rfl))
        (N₀.towerAfter_wayTower τ _ c b 1 (L - q))
        (eR y (x + 1) _ (by omega) rfl) (M.towerAfter_deathTower τT τT _ _ c b y) (k := k)
      obtain ⟨⟨-, mB⟩, -, mA⟩ := hBA (q + 2) (by omega) (by omega)
      have hb₁ := hlv (pieceEnd M i J side flip j₀ d path c x + 1) (by omega) (by omega)
      have hb₂ := hlv (pieceEnd M i J side flip j₀ d path c x) le_rfl (by omega)
      rw [← hget _ (by omega)] at hb₁ hb₂
      rw [show pieceEnd M i J side flip j₀ d path c x + 1 + 2 = L - 1 - q by omega] at hb₁
      rw [show pieceEnd M i J side flip j₀ d path c x + 2 = L - 1 - (q + 1) by omega] at hb₂
      obtain ⟨eq, eg⟩ := F.markedShift_eq M hi hJ (τ := τ) hc₁ hN₀
      obtain ⟨eq', eg'⟩ := F.markedShift_eq M hi hJ (τ := τ) hc₁ hN'
      have g := F.isCarried_markedFlipFour M hi hJ hci hcJ hcol hK hβ hcaps hN₀ hN' hS hS'
        (fun y t hy => by
          rw [show L - q = lanePieceStart M i J side flip j₀ d path c (x + 1) + 2 by omega,
            show L - (q + 2 + 2) = pieceEnd M i J side flip j₀ d path c x by omega]
          exact (hout _ (by omega) y t hy).trans (hch y t hy).symm)
        eq eg eq' eg' (l₁ := N₀.stepLevel c (L - 1 - q)) (l₂ := N₀.stepLevel c (L - 1 - (q + 1)))
        (l₃ := N₀.stepLevel c 0) (l₄ := N₁.stepLevel c 0)
        (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl
          exacts [by simpa [TangleMarking.stepLevel] using hb₁,
            by simpa [TangleMarking.stepLevel] using hb₂, hlev N₀ (.inl rfl), hlev N₁ (.inr rfl)])
        (hmv q (by omega)).2 (hmv (q + 1) (by omega)).2 mB mA
        (eR y (x + 1) _ (by omega) rfl) hθ₁ hθ hC₁' hC
      exact ((he₂ hs' q hq θ₁ C₁' hθ₁ hC₁').comp g).congr
        (by simp [Φ, seqComp, Category.assoc]) (Category.comp_id _)
    · obtain ⟨q, rfl⟩ : ∃ q, q' = q + 2 := ⟨q' - 2, by omega⟩
      intro θ C hθ hC
      have hq : q + 2 + lanePieceStart M i J side flip j₀ d path c (x + 1) = L := by omega
      have hs' : Side (x + 1) = s₀ := (Bool.not_inj (hs.symm.trans opp)).symm
      have hS := (state (x + 1) hx (x + 1) _ (.inl ⟨rfl, rfl⟩) q hq).1 hs'
      have hS' := (state x hxl (x + 1) _ (.inr ⟨rfl, rfl⟩) (q + 2) hq').2 hs
      obtain ⟨θ₁, C₁', hθ₁, hC₁'⟩ := F.exists_markedStation M hi hJ hci hcJ hc₁ hcol hb' hK hβ hτ
        hgS hN' hS _ (eW _ (L - (q + 2)) _ (if_congr (by omega) rfl rfl))
        ((F.pushedMarking M hi hJ).towerAfter_wayTower τ _ c b 1 (L - (q + 2)))
        (eR y (x + 1) _ (by omega) rfl) (M.towerAfter_deathTower τT τT _ _ c b y) (k := k)
      obtain ⟨⟨vB, mB⟩, vA, mA⟩ := hBA q (by omega) (by omega)
      have := vA.isIso
      have := vB.isIso
      have hb₁ := hlv (pieceEnd M i J side flip j₀ d path c x + 1) (by omega) (by omega)
      have hb₂ := hlv (pieceEnd M i J side flip j₀ d path c x) le_rfl (by omega)
      rw [← hget _ (by omega)] at hb₁ hb₂
      rw [show pieceEnd M i J side flip j₀ d path c x + 1 + 2 = L - 1 - q by omega] at hb₁
      rw [show pieceEnd M i J side flip j₀ d path c x + 2 = L - 1 - (q + 1) by omega] at hb₂
      obtain ⟨eq, eg⟩ := F.markedShift_eq M hi hJ (τ := τ) hc₁ hN'
      obtain ⟨eq', eg'⟩ := F.markedShift_eq M hi hJ (τ := τ) hc₁ hN₀
      have g := F.isCarried_markedFlipFour M hi hJ hci hcJ hcol hK hβ hcaps hN' hN₀ hS hS'
        (fun y t hy => by
          have e₁ := hch y t hy
          have e₂ := hout (pieceEnd M i J side flip j₀ d path c x) b₂ y t hy
          rw [show lanePieceStart M i J side flip j₀ d path c (x + 1) = L - (q + 2) by omega] at e₁
          rw [show pieceEnd M i J side flip j₀ d path c x + 2 = L - (q + 2) by omega] at e₂
          exact e₁.symm.trans e₂.symm)
        eq eg eq' eg' (l₁ := N₁.stepLevel c 0) (l₂ := N₀.stepLevel c 0)
        (l₃ := N₀.stepLevel c (L - 1 - q)) (l₄ := N₀.stepLevel c (L - 1 - (q + 1)))
        (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl
          exacts [hlev N₁ (.inr rfl), hlev N₀ (.inl rfl),
            by simpa [TangleMarking.stepLevel] using hb₁,
            by simpa [TangleMarking.stepLevel] using hb₂])
        (IsStageMove.inv_windowIso vA mA) (IsStageMove.inv_windowIso vB mB)
        (hmv q (by omega)).2 (hmv (q + 1) (by omega)).2
        (eR y (x + 1) _ (by omega) rfl) hθ₁ hθ hC₁' hC
      exact ((he₁ hs' q hq θ₁ C₁' hθ₁ hC₁').comp g).congr
        (by simp [Φ, seqComp, Category.assoc]) (Category.comp_id _)
  -- the straight cable with two parallels more, seen from the other side
  obtain ⟨x, hxe⟩ : ∃ x, x + 1 = (M.path c).length := ⟨(M.path c).length - 1, by omega⟩
  have hxl : x < (M.path c).length := by omega
  have hlx := hlast x hxe
  have hsx : Side x = !s₀ := by
    rw [hSide x hxl]
    simpa [show (M.path c).length - 1 = x by omega] using wrap
  have top : R₂ 0 (x + 1) 0 := fun θ C hθ hC => by
    have sL : deathShift (M.path c).length (x + 1) = 0 := by simp [deathShift, hxe]
    rw [← hxe] at hsL
    have eP : (F.pushedMarking M hi hJ).colourTower τ (Function.update m₂ i l) =
        levelTower u T'.layers (cableBase (Function.update m i l))
          (grownMultiplicity T'.layers (Function.update m i l) ((F.pushedMarking M hi hJ).path c)) b
          (F.stationFine M hi hJ τ c (deathShift (M.path c).length (x + 1))) := by
      rw [em, ← (F.pushedMarking M hi hJ).wayTower_full (t := τ) (a := b) 1 le_rfl,
        eW _ _ 0 (by simp), List.take_length, sL]
    obtain ⟨eq₀, eg₀⟩ := F.stationShift_eq_zero M hi hJ (τ := τ) (c := c) false
    have eq₂ : F.stationShift M hi hJ τ c false (deathShift (M.path c).length (x + 1)) =
        sideShift (pushOffStrands i J side flip) T.layers j₀ false
          (F.stationFine M hi hJ τ c (deathShift (M.path c).length (x + 1))) := by
      rw [sL]; exact eq₀
    have eg₂ : F.stationGap M hi hJ τ false =
        sideGap (pushOffStrands i J side flip) T.layers j₀ false
          (F.stationFine M hi hJ τ c (deathShift (M.path c).length (x + 1))) := by
      rw [sL]; exact eg₀
    obtain ⟨hB, hin⟩ := F.stationFine_zero M hi hJ (τ := τ) (c := c)
      (deathShift (M.path c).length (x + 1))
    obtain ⟨θ₂, -, hθ₂⟩ := F.exists_isOffCut hsL hci hcJ hcol hb' M hi (hK (x + 1)) hβ hB hin
      eq₂ eg₂ eP ((F.pushedMarking M hi hJ).towerAfter_colourTower τ _) (k := k)
    obtain ⟨C₂, hC₂⟩ := F.exists_stationCut M hi hJ hτ hgS (hK (x + 1)) (c := c) false
      (deathShift (M.path c).length (x + 1)) (k := k)
    have eR₀ := eR 0 (x + 1) _ (by omega) rfl
    have hC₂' := hC₂.conj_eqToHom eR₀ rfl (M.towerAfter_deathTower τT τT _ _ c b 0)
      ((hK (x + 1)).towerAfter_offSiteTower _ T.isPath (IsOffSite.planar_nil (n₁ + n₂)) _ _ _)
    obtain ⟨eb', eX, hc⟩ := F.exists_straightStation M hi hJ hbT H₂
      (by rw [hxe, List.take_length, grownMultiplicity_circuit (M.isCircuit c) (eupd _)])
      (by rw [grownMultiplicity_circuit ((F.pushedMarking M hi hJ).isCircuit c) (eupd _)])
      hpar sL eband hA₂ hθ₂
    obtain ⟨eq₁, eg₁⟩ := F.markedShift_eq M hi hJ (τ := τ) hc₁ hN₀
    have hsN := (state x hxl (x + 1) _ (.inr ⟨rfl, rfl⟩) 0 (by omega)).2 hsx
    have lE' : IsStageMove (2 * N₁.stepLevel c 0) _ _
        ((F.pushedMarking M hi hJ).towerAfter_colourTower τ (Function.update m₂ i l))
        (N₁.towerAfter_colourTower τ (Function.update m₂ i l)) E' := by
      have := hE'.isIso
      simpa using IsStageMove.inv_windowIso hE'.inv (N₁.isStageMove_windowIso c hE'.inv)
    have lE : IsStageMove (2 * N₀.stepLevel c 0) _ _
        (N₁.towerAfter_colourTower τ (Function.update m₂ i l))
        (N₀.towerAfter_colourTower τ (Function.update m₂ i l)) E := by
      have := hE.isIso
      simpa using IsStageMove.inv_windowIso hE.inv (N₀.isStageMove_windowIso c hE.inv)
    let P : ℕ → List TowerStage := fun
      | 0 => (F.pushedMarking M hi hJ).colourTower τ (Function.update m₂ i l)
      | 1 => N₁.colourTower τ (Function.update m₂ i l)
      | _ + 2 => N₀.wayTower τ (Function.update m i l) c b 1 (L - 0)
    have hP : ∀ y, towerAfter u.length (P y) = v.length := fun
      | 0 => (F.pushedMarking M hi hJ).towerAfter_colourTower τ _
      | 1 => N₁.towerAfter_colourTower τ _
      | _ + 2 => N₀.towerAfter_wayTower τ _ c b 1 (L - 0)
    let Gs : ∀ y, towerArrow k u.length (P y) (hP y) ⟶
        towerArrow k u.length (P (y + 1)) (hP (y + 1)) := fun
      | 0 => E'
      | 1 => E ≫ eqToHom (towerArrow_congr eT (N₀.towerAfter_colourTower τ _) (hP 2))
      | _ + 2 => 𝟙 _
    have g := F.isCarried_markedFlip M hi hJ hci hcJ hcol hK hβ hcaps hN' hN₀ hsL hsN
      (fun y t hy => by
        rw [show L - 0 = pieceEnd M i J side flip j₀ d path c x + 2 by omega,
          hout _ (by omega) y t hy, (F.station_change M hi hJ hci hxl y t).2 hy,
          lanePieceStart_succ M hci hxl, F.length_offBridge M hci hcJ, hxe, M.pathPoint_length,
          M.pathPoint_zero, if_pos hc₁, List.take_of_length_le (by omega)])
      eq₂ eg₂ eq₁ eg₁ (P := P) (hP := hP) (G := Gs)
      (lev := fun y => if y = 0 then N₁.stepLevel c 0 else N₀.stepLevel c 0) (len := 2)
      (fun y hy => by
        rcases y with _ | _ | y
        · simpa [hlev N₁ (.inr rfl)] using lE'
        · refine ⟨(hlev N₀ (.inl rfl)).1, (hlev N₀ (.inl rfl)).2, ?_⟩
          have e := lE.conj rfl eT (hP 1) (hP 2)
          simp only [eqToHom_refl, Category.id_comp] at e
          exact e
        · omega)
      eR₀ hθ₂ hθ hC₂' hC
    refine ((hc e₀'.symm hC₂' hC₁).2.comp g).congr ?_ ?_
    · simp [Φ, seqComp, Gs]
    · simp [ψ, seqComp]
  have main : ∀ y x (hx : x < (M.path c).length), y + x + 1 = (M.path c).length →
      (Side x = s₀ → ∀ q, q + 2 + pieceEnd M i J side flip j₀ d path c x = L → R₁ y (x + 1) q) ∧
        (Side x = (!s₀) → ∀ q, q + 2 + pieceEnd M i J side flip j₀ d path c x = L →
          R₂ y (x + 1) q) := by
    intro y
    induction y with
    | zero =>
      intro x' hx' hyx
      obtain rfl : x' = x := by omega
      refine ⟨fun hs => by rw [hsx] at hs; simp at hs, fun _ q hq => ?_⟩
      obtain rfl : q = 0 := by omega
      exact top
    | succ y ih =>
      intro x' hx' hyx
      exact link (y + 1) x' (by omega) hyx
        (piece y (x' + 1) (by omega) x'.succ_pos (by omega) (ih (x' + 1) (by omega) (by omega)))
  -- the first piece and the straight station
  obtain ⟨b₁, b₂, b₃, -⟩ := bounds 0 h0
  obtain ⟨y, hy⟩ : ∃ y, y + 1 = (M.path c).length := ⟨(M.path c).length - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, q + 2 + pieceEnd M i J side flip j₀ d path c 0 = L :=
    ⟨L - 2 - pieceEnd M i J side flip j₀ d path c 0, by omega⟩
  obtain ⟨len, rfl⟩ : ∃ len, q₃ = q + len := ⟨q₃ - q, by omega⟩
  have s0 : deathShift (M.path c).length 0 = 0 := by simp [deathShift]
  have hz : L - (q + (len + 1) + 2) = 0 := by omega
  obtain ⟨eq₀, eg₀⟩ := F.stationShift_eq_zero M hi hJ (τ := τ) (c := c) false
  have eq₂ : F.stationShift M hi hJ τ c false (deathShift (M.path c).length 0) =
      sideShift (pushOffStrands i J side flip) T.layers j₀ false
        (F.stationFine M hi hJ τ c (deathShift (M.path c).length 0)) := by rw [s0]; exact eq₀
  have eg₂ : F.stationGap M hi hJ τ false =
      sideGap (pushOffStrands i J side flip) T.layers j₀ false
        (F.stationFine M hi hJ τ c (deathShift (M.path c).length 0)) := by rw [s0]; exact eg₀
  obtain ⟨hB₀, hin₀⟩ := F.stationFine_zero M hi hJ (τ := τ) (c := c)
    (deathShift (M.path c).length 0)
  have eP₀ : (F.pushedMarking M hi hJ).wayTower τ (Function.update m i l) c b 1
      (L - (q + (len + 1) + 2)) = levelTower u T'.layers (cableBase (Function.update m i l))
        (grownMultiplicity T'.layers (Function.update m i l) []) b
        (F.markedFine (F.pushedMarking M hi hJ) τ c (deathShift (M.path c).length 0)) := by
    rw [hz, eW _ 0 0 (by simp), List.take_zero, s0]
  obtain ⟨θ₂, -, hθ₂⟩ := F.exists_isOffCut hsF hci hcJ hcol hb' M hi (hK 0) hβ hB₀ hin₀
    eq₂ eg₂ eP₀ ((F.pushedMarking M hi hJ).towerAfter_wayTower τ _ c b 1 _) (k := k)
  obtain ⟨C₂, hC₂⟩ := F.exists_stationCut M hi hJ hτ hgS (hK 0) (c := c) false
    (deathShift (M.path c).length 0) (k := k)
  have eR₀ := eR (y + 1) 0 _ (by omega) rfl
  have hC₂' := hC₂.conj_eqToHom eR₀ rfl (M.towerAfter_deathTower τT τT _ _ c b (y + 1))
    ((hK 0).towerAfter_offSiteTower _ T.isPath (IsOffSite.planar_nil (n₁ + n₂)) _ _ _)
  obtain ⟨eb', eX, hc⟩ := F.exists_straightStation M hi hJ hbT H
    (by funext s; simp [grownMultiplicity]) (by funext s; simp [grownMultiplicity])
    (fun _ => Iff.rfl) s0 eband hA hθ₂
  have hS : IsOffState T T' i J side flip j₀ d path c s₀ ((M.path c).take 0) [] :=
    (F.isOffState_ends M hi hJ hci hcJ H.pos H.lt s₀).1
  obtain ⟨θ₁, C₁', hθ₁, hC₁'⟩ := F.exists_markedStation M hi hJ hci hcJ hc₁ hcol hb' hK hβ hτ
    hgS hN' hS _ eP₀ ((F.pushedMarking M hi hJ).towerAfter_wayTower τ _ c b 1 _)
    eR₀ (M.towerAfter_deathTower τT τT _ _ c b (y + 1)) (k := k)
  have hS' := (state 0 h0 (0 + 1) _ (.inr ⟨rfl, rfl⟩) q hq).1 side₀
  have hch := fun y t => (F.station_change M hi hJ hci h0 y t).1
  rw [st₀, ← show L - (q + 2) = pieceEnd M i J side flip j₀ d path c 0 by omega,
    List.take_zero] at hch
  have hlv := fun p hp hp' => (F.level_piece M hi hJ hci hcJ (x := 0) (p := p) h0 hp).1 hp'
  rw [st₀] at hlv
  obtain ⟨θ₀, C₀', hθ₀, hC₀', g⟩ := F.exists_markedDeathPass M hi hJ hci hcJ hc₁ hcol hb' hK
    hβ hτ hgS h0 hs₀.symm hN' hS hS' hch
    (P := fun y => (F.pushedMarking M hi hJ).wayTower τ
      (Function.update m i l) c b 1 (L - (q + y + 2)))
    (hP := fun y => (F.pushedMarking M hi hJ).towerAfter_wayTower τ _ c b 1 (L - (q + y + 2)))
    (G := fun y => F₂ (q + y + 2))
    (lev := fun y => (F.pushedMarking M hi hJ).stepLevel c (L - 1 - (q + y + 2)))
    (len := len + 1)
    (fun y hy => by
      have g := hlv (L - 1 - (q + y + 2)) (by omega) (by omega)
      exact ⟨by simpa [TangleMarking.stepLevel] using g.1,
        by simpa [TangleMarking.stepLevel] using g.2, (hmv (q + y + 2) (by omega)).1⟩)
    (eW _ (L - (q + 2)) _ (if_congr (by omega) rfl rfl)) (eupd (l + W)) hbT
    (eR y 1 _ (by omega) rfl) (eR (y + 1) 0 _ (by omega) rfl) (free y 0 h0 (by omega)) hθ₁ hC₁'
  obtain ⟨eq₁, eg₁⟩ := F.markedShift_eq M hi hJ (τ := τ) hc₁ hN'
  have g₂ := F.isCarried_markedFlip M hi hJ hci hcJ hcol hK hβ hcaps hN' hN' hS hsF
    (fun _ _ _ => Iff.rfl) eq₁ eg₁ eq₂ eg₂
    (P := fun _ => (F.pushedMarking M hi hJ).wayTower τ (Function.update m i l) c b 1
      (L - (q + (len + 1) + 2)))
    (hP := fun _ => (F.pushedMarking M hi hJ).towerAfter_wayTower τ _ c b 1 _)
    (G := fun _ => 𝟙 _) (lev := fun _ => 0) (len := 0)
    (fun y hy => absurd hy (Nat.not_lt_zero _)) eR₀ hθ₁ hθ₂ hC₁' hC₂'
  have fin := ((((main y 0 h0 (by omega)).1 side₀ q hq θ₀ C₀' hθ₀ hC₀').comp g).comp g₂).comp
    (hc ((congrArg _ hy).trans eL') hC₂' hC₀).1
  refine ((fin.of_eqUpToUnit ?_).congr rfl ?_).smul_moves (x := x₀) rfl
  · by_cases h0q : len = 0
    · subst h0q
      exact .of_eq (by simp [Φ, seqComp, Category.assoc])
    · have e := ((spine q len (by omega) (by omega)).comp_left (Φ q)).comp_right (F₂ (q + len + 2))
      simp only [Φ, seqComp, seqComp_add Fs q len, Category.assoc, Category.comp_id] at e ⊢
      refine EqUpToUnit.trans ?_ ((e.comp_right (eqToHom eX)).symm.trans (.of_eq ?_))
      · exact .of_eq (by simp [Category.assoc])
      · simp [Category.assoc]
  · rw! [← hy]
    simp [ψ, seqComp]

end Drivers


end BandFrame

end FoamCat

end
