/-
Annuli of a component off the band, marked at its level, carried through the top cuts.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandGen
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.MarkedMovie
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.MarkedSteps

/-!
# Annuli marked at the band

An annulus of a component off the band whose mark is at the level of the band is born piece by
piece along its way.  A piece on the side of the first one is seen from the pushed marking, a
piece on the other side from the marking turned back over the bridge at the mark, and where the way
crosses the band the movie of the band sum changes between the two markings.

## Main results

* `FoamCat.BandFrame.exists_isCarried_markedBirth`: **annuli marked at the band are carried**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)

/-- A window isomorphism of a cable at the first segment from a mark is a local move. -/
theorem isStageMove_windowIso {k : Type} [Field k] {t : Fin r → ℤ}
    {m : Fin r → ℕ} (c : Fin r) {S : List TowerStage} {hS : towerAfter u.length S = v.length}
    {E : M.colourArrow k t m ⟶ towerArrow k u.length S hS}
    (hE : IsWindowIso (2 * M.stepLevel c 0) 3 3 E) :
    IsStageMove (2 * M.stepLevel c 0) (M.colourTower t m) S
      (M.towerAfter_colourTower t m) hS E := by
  obtain ⟨τ, rfl⟩ : ∃ τ, t = τ - Pi.single c 1 := ⟨t + Pi.single c 1, by simp⟩
  obtain ⟨Z⟩ := M.nonempty_soloMoves (k := k) (m := m) (i := c) (Nat.zero_le (m c))
  obtain ⟨N, hN⟩ : ∃ N, (M.path c).length = N + 2 :=
    ⟨(M.path c).length - 2, by have := M.one_lt_length_path c; omega⟩
  obtain ⟨G, hG, -⟩ := Z.exists_birthMoves τ hN
  have := hE.isIso
  exact (hE.retract.isStageMove_of_source
    (.inl ⟨_, (hG 0 (by omega)).conj (M.wayTower_zero _).symm rfl
      (M.towerAfter_colourTower _ _) (M.towerAfter_wayTower _ m c 0 _ 1)⟩)).1

/-- Segments that meet off the level `j₀` lie on one side of it. -/
theorem sides_off {c : Fin r} {j₀ x : ℕ} (hx : x + 1 < (M.path c).length)
    (hj : (M.pathPoint c (x + 1)).1 ≠ j₀) :
    decide (j₀ ≤ (M.path c)[x].1) = decide (j₀ ≤ (M.path c)[x + 1].1) := by
  obtain ⟨σ, hσ, -, -, eh⟩ := M.exists_pathSegment c (show x < (M.path c).length by omega)
  obtain ⟨σ', hσ', -, et, -⟩ := M.exists_pathSegment c hx
  obtain ⟨-, b, -, hb⟩ := endStrand_level T.isPath hσ
  obtain ⟨⟨b', -, hb'⟩, -⟩ := endStrand_level T.isPath hσ'
  rw [eh] at hb
  rw [et] at hb'
  refine decide_eq_decide.2 ?_
  split_ifs at hb hb' <;> omega

end TangleMarking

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
/-- **A piece is carried**, seen from a marking with the mark of `c` on its side. -/
theorem exists_markedPass {x : ℕ} (hx : x < (M.path c).length) {above : Bool}
    (hab : above = decide (j₀ ≤ (M.path c)[x].1)) {N : TangleMarking T'}
    (hN : F.IsMarkedBeside M hi hJ c N above) {Js Jt : List (ℕ × ℕ)}
    (hS : IsOffState T T' i J side flip j₀ d path c above ((M.path c).take x) Js)
    (hS' : IsOffState T T' i J side flip j₀ d path c above ((M.path c).take (x + 1)) Jt)
    (hJst : ∀ b t, (b < pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 (M.path c)[x].1 ∨
        blockBottom (pushOffStrands i J side flip) T.layers ((M.path c)[x].1 + 1) +
          (if (M.path c)[x].1 < j₀ then 0 else 2) ≤ b) → ((b, t) ∈ Js ↔ (b, t) ∈ Jt))
    {δ δ' : ℤ} (hδ : δ = δ' ∨ x = 0 ∨ x + 1 = (M.path c).length)
    {P : ℕ → List TowerStage} {hP : ∀ y, towerAfter u.length (P y) = v.length}
    {G : ∀ y, towerArrow k u.length (P y) (hP y) ⟶ towerArrow k u.length (P (y + 1)) (hP (y + 1))}
    {lev : ℕ → ℕ} {len : ℕ}
    (hG : ∀ y < len,
      pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 (M.path c)[x].1 ≤ lev y ∧
        lev y < blockBottom (pushOffStrands i J side flip) T.layers ((M.path c)[x].1 + 1) +
          (if (M.path c)[x].1 < j₀ then 0 else 2) ∧
        IsStageMove (2 * lev y) (P y) (P (y + 1)) (hP y) (hP (y + 1)) (G y))
    (eP : P 0 = levelTower u T'.layers (cableBase m') (grownMultiplicity T'.layers m' Js) a
      (F.markedFine N τ c δ))
    {R R' : List TowerStage} {hR : towerAfter u.length R = v.length}
    {hR' : towerAfter u.length R' = v.length}
    (eR : R = stateTower T.layers (cableBase mT) (grownMultiplicity T.layers mT ((M.path c).take x))
      (configPieces u T.layers (cableBase mT) (grownMultiplicity T.layers mT ((M.path c).take x))
        (turnbackWords u T.layers (cableBase mT)
          (grownMultiplicity T.layers mT ((M.path c).take x)) a))
      (M.levelShift fun e => -τT e + if e = c then δ else 0))
    (eR' : R' = stateTower T.layers (cableBase mT)
      (grownMultiplicity T.layers mT ((M.path c).take (x + 1)))
      (configPieces u T.layers (cableBase mT)
        (grownMultiplicity T.layers mT ((M.path c).take (x + 1)))
        (turnbackWords u T.layers (cableBase mT)
          (grownMultiplicity T.layers mT ((M.path c).take (x + 1))) a))
      (M.levelShift fun e => -τT e + if e = c then δ' else 0))
    {fT : towerArrow k u.length R hR ⟶ towerArrow k u.length R' hR'}
    (hfT : IsFreeLift (2 * (M.path c)[x].1) 3 fT)
    {f : (hK x).stateArrow k (F.markedShift M hi hJ τ c above δ) ⟶
      (hK (x + 1)).stateArrow k (F.markedShift M hi hJ τ c above δ')}
    (hf : IsFreeLift (2 * (M.path c)[x].1) 3 f)
    {θ : (hK (x + 1)).offArrow k above (F.markedShift M hi hJ τ c above δ') 0
      (F.markedGap M hi hJ τ c above) hβ ⟶ towerArrow k u.length (P len) (hP len)}
    (hθ : F.IsOffCut M (hK (x + 1)) hβ Jt (F.markedFine N τ c δ') θ)
    {C : towerArrow k u.length R' hR' ⟶ (hK (x + 1)).offArrow k above
      (F.markedShift M hi hJ τ c above δ') gS (F.markedGap M hi hJ τ c above)
      (IsOffSite.planar_nil (n₁ + n₂))}
    (hC : IsWindowIso (2 * j₀) 1 3 C) :
    ∃ (θ₁ : (hK x).offArrow k above (F.markedShift M hi hJ τ c above δ) 0
          (F.markedGap M hi hJ τ c above) hβ ⟶ towerArrow k u.length (P 0) (hP 0))
      (C₁ : towerArrow k u.length R hR ⟶ (hK x).offArrow k above
        (F.markedShift M hi hJ τ c above δ) gS (F.markedGap M hi hJ τ c above)
        (IsOffSite.planar_nil (n₁ + n₂))),
      F.IsOffCut M (hK x) hβ Js (F.markedFine N τ c δ) θ₁ ∧ IsWindowIso (2 * j₀) 1 3 C₁ ∧
        IsOffSite.IsCarried θ₁ θ C₁ C
          (seqComp (X := fun y => towerArrow k u.length (P y) (hP y)) G len) fT := by
  subst hab
  obtain ⟨θ₁, C₁, hθ₁, hC₁⟩ := F.exists_markedStation M hi hJ hci hcJ hc₁ hcol ha hK hβ hτ hgS
    hN hS δ eP (hP 0) eR hR (k := k)
  exact ⟨θ₁, C₁, hθ₁, hC₁, F.isCarried_markedPiece M hi hJ hci hcJ hc₁ hcol ha hK hβ hx
    (.inl ⟨rfl, rfl⟩) hN hS hS' hJst hδ hG eR eR' hfT hf hθ₁ hθ hC₁ hC⟩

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
/-- **An annulus born at a mark at the band is carried** by that of the diagram. -/
theorem exists_isCarried_markedBirth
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
  have h2 := M.one_lt_length_path c
  have h0 : 0 < (M.path c).length := by omega
  obtain ⟨st₀, hfour, hlast, hstep⟩ := F.markedWay_spec M hi hJ hci hcJ hc₁
  obtain ⟨hN', N₀, N₁, hT₀, hT₁, hN₀, hlev, hget, hmem⟩ :=
    F.exists_markingsBack M hi hJ hci hcJ hc₁ H.pos H.lt h0
  have L₁ := hT₁.length_path
  have L₀ := hT₀.length_path
  obtain ⟨F₂, Fs, A, B, E, E', hmv, hAB, hsq, hE, hE', x₀, e₀, eL, rfl⟩ :=
    hT₀.exists_twiceBirth hT₁ hb' (by omega) (eupd l) hG
  obtain ⟨-, -, -, _, _, _, _, _, ⟨hseq', -⟩, ef⟩ := hf
  have e₀' : M.colourTower τT (Function.update m i (l + W)) = M.birthTower τT τT
      (Function.update m i (l + W)) (Function.update m₂ i (l + W)) c b 0 := by
    simp [TangleMarking.birthTower]
  have eL' : M.birthTower τT τT (Function.update m i (l + W)) (Function.update m₂ i (l + W)) c b
      (M.path c).length = M.colourTower τT (Function.update m₂ i (l + W)) := by
    simp [TangleMarking.birthTower, show (M.path c).length ≠ 0 by omega]
  obtain ⟨fp, hfp, rfl⟩ := exists_arrowMoves
    (M.towerAfter_birthTower τT τT _ _ c b) hseq' e₀' eL' ef
  have eR : ∀ x, x ≤ (M.path c).length → _ := fun x hx =>
    (M.birthTower_eq (t := τT) (a := b) (eupd (l + W)) hx).trans
      (M.grownTower_eq_config hbT x _)
  -- the towers seen from a marking
  have eW : ∀ (N : TangleMarking T') (y : ℕ) (δ : ℤ),
      (if y = 0 ∨ (N.path c).length ≤ y then 0 else (-1 : ℤ)) = δ →
      N.wayTower τ (Function.update m i l) c b (-1) y =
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
  let R₁ : ℕ → ℕ → Prop := fun n p =>
    ∀ (θ : (hK n).offArrow k s₀ (F.markedShift M hi hJ τ c s₀ (birthShift (M.path c).length n)) 0
          (F.markedGap M hi hJ τ c s₀) hβ ⟶
        (F.pushedMarking M hi hJ).wayArrow τ (Function.update m i l) c b k (-1) p)
      (C : towerArrow k u.length _ (M.towerAfter_birthTower τT τT (Function.update m i (l + W))
          (Function.update m₂ i (l + W)) c b n) ⟶ (hK n).offArrow k s₀
        (F.markedShift M hi hJ τ c s₀ (birthShift (M.path c).length n)) gS
        (F.markedGap M hi hJ τ c s₀) (IsOffSite.planar_nil (n₁ + n₂))),
      F.IsOffCut M (hK n) hβ (((F.pushedMarking M hi hJ).path c).take p)
        (F.markedFine (F.pushedMarking M hi hJ) τ c (birthShift (M.path c).length n)) θ →
      IsWindowIso (2 * j₀) 1 3 C →
      IsOffSite.IsCarried (eqToHom eb ≫ θA) θ C₀ C
        (eqToHom e₀ ≫ seqComp (X := fun y =>
          (F.pushedMarking M hi hJ).wayArrow τ (Function.update m i l) c b k (-1) y) F₂ p)
        (eqToHom (towerArrow_congr e₀' (M.towerAfter_colourTower τT (Function.update m i (l + W)))
          (M.towerAfter_birthTower τT τT _ _ c b 0)) ≫
          seqComp (X := fun y => towerArrow k u.length _
            (M.towerAfter_birthTower τT τT (Function.update m i (l + W))
              (Function.update m₂ i (l + W)) c b y)) fp n)
  let R₂ : ℕ → ℕ → Prop := fun n e =>
    ∀ (θ : (hK n).offArrow k (!s₀)
          (F.markedShift M hi hJ τ c (!s₀) (birthShift (M.path c).length n)) 0
          (F.markedGap M hi hJ τ c (!s₀)) hβ ⟶
        N₀.wayArrow τ (Function.update m i l) c b k (-1) (e + 3))
      (C : towerArrow k u.length _ (M.towerAfter_birthTower τT τT (Function.update m i (l + W))
          (Function.update m₂ i (l + W)) c b n) ⟶ (hK n).offArrow k (!s₀)
        (F.markedShift M hi hJ τ c (!s₀) (birthShift (M.path c).length n)) gS
        (F.markedGap M hi hJ τ c (!s₀)) (IsOffSite.planar_nil (n₁ + n₂))),
      F.IsOffCut M (hK n) hβ ((N₀.path c).take (e + 3))
        (F.markedFine N₀ τ c (birthShift (M.path c).length n)) θ →
      IsWindowIso (2 * j₀) 1 3 C →
      IsOffSite.IsCarried (eqToHom eb ≫ θA) θ C₀ C
        (eqToHom e₀ ≫ seqComp (X := fun y =>
          (F.pushedMarking M hi hJ).wayArrow τ (Function.update m i l) c b k (-1) y) F₂ 1 ≫
          A 1 ≫ B 2 ≫ seqComp (X := fun y =>
            N₀.wayArrow τ (Function.update m i l) c b k (-1) (y + 3)) (fun y => Fs (y + 3)) e)
        (eqToHom (towerArrow_congr e₀' (M.towerAfter_colourTower τT (Function.update m i (l + W)))
          (M.towerAfter_birthTower τT τT _ _ c b 0)) ≫
          seqComp (X := fun y => towerArrow k u.length _
            (M.towerAfter_birthTower τT τT (Function.update m i (l + W))
              (Function.update m₂ i (l + W)) c b y)) fp n)
  let Side : ℕ → Bool := fun x => decide (j₀ ≤ ((M.path c).getD x (0, 0)).1)
  have hSide : ∀ x (hx : x < (M.path c).length), Side x = decide (j₀ ≤ (M.path c)[x].1) :=
    fun x hx => by simp [Side, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]
  have side₀ : Side 0 = s₀ := (hSide 0 h0).trans hs₀
  -- the state of the band sum and the shift at a station
  have state : ∀ x (hx : x < (M.path c).length) n p,
      n = x ∧ p = lanePieceStart M i J side flip j₀ d path c x ∨
        n = x + 1 ∧ p = pieceEnd M i J side flip j₀ d path c x →
      (Side x = s₀ → IsOffState T T' i J side flip j₀ d path c s₀ ((M.path c).take n)
        (((F.pushedMarking M hi hJ).path c).take p)) ∧
      (Side x = (!s₀) → IsOffState T T' i J side flip j₀ d path c (!s₀) ((M.path c).take n)
        ((N₀.path c).take (p + 2))) := fun x hx n p hp => by
    obtain ⟨g₁, g₂⟩ := F.isOffState_marked M hi hJ hci hcJ hc₁ H.pos H.lt h0 hmem hx hp
    rw [hs₀, ← hSide x hx] at g₁ g₂
    exact ⟨fun e => e ▸ g₁ e, fun e => e ▸ g₂ (by rw [e]; simp)⟩
  -- outside the band the bridge at the mark is not seen
  have hout : ∀ p, p + 2 ≤ ((F.pushedMarking M hi hJ).path c).length → ∀ y t,
      (y < blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
        blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2 ≤ y) →
      ((y, t) ∈ (N₀.path c).take (p + 2) ↔
        (y, t) ∈ ((F.pushedMarking M hi hJ).path c).take p) := fun p hp y t hy => by
    rw [hmem p hp]
    refine or_iff_left fun e => ?_
    have g := (bridge_layers (l := 0) e).1
    simp only at g
    omega
  -- from the start of a piece to its end
  have piece : ∀ x (hx : x < (M.path c).length),
      (Side x = s₀ → R₁ x (lanePieceStart M i J side flip j₀ d path c x)) →
      (Side x = (!s₀) → ∀ e, e + 1 = lanePieceStart M i J side flip j₀ d path c x → R₂ x e) →
      (Side x = s₀ → R₁ (x + 1) (pieceEnd M i J side flip j₀ d path c x)) ∧
        (Side x = (!s₀) → ∀ e, e + 1 = pieceEnd M i J side flip j₀ d path c x → R₂ (x + 1) e) :=
    fun x hx hs₁ hs₂ => by
    have := F.chain_pos M hci hx
    have hend : pieceEnd M i J side flip j₀ d path c x + 2 ≤
        ((F.pushedMarking M hi hJ).path c).length ∧
        (x + 1 < (M.path c).length → pieceEnd M i J side flip j₀ d path c x + 3 ≤
          ((F.pushedMarking M hi hJ).path c).length) := by
      rcases Nat.lt_or_ge (x + 1) (M.path c).length with g | g
      · have := hstep x g
        omega
      · have := hlast x (by omega)
        omega
    have hst0 : x = 0 ↔ lanePieceStart M i J side flip j₀ d path c x = 0 := by
      refine ⟨fun e => e ▸ st₀, fun e => ?_⟩
      by_contra g
      have := lanePieceStart_mono M (i := i) (J := J) (side := side) (flip := flip) (j₀ := j₀)
        (d := d) (path := path) (c := c) (show 1 ≤ x by omega)
      have := F.chain_pos M hci h0
      have h₁ := (hstep 0 (by omega)).1
      rw [Nat.zero_add] at h₁
      omega
    have hfree := M.isFreeLift_birthStep (t := τT) hbT (by rw [eupd, Function.update_self]) rfl
      (fun e he => ⟨rfl, by rw [eupd, Function.update_of_ne he]⟩) hx (f := fp x)
      (by simpa [junctionPosition, M.stepLevel_eq_getD] using hfp x hx)
    rw [M.stepLevel_eq hx] at hfree
    obtain ⟨hS₁, hS₂⟩ := state x hx x _ (.inl ⟨rfl, rfl⟩)
    obtain ⟨hS₁', hS₂'⟩ := state x hx (x + 1) _ (.inr ⟨rfl, rfl⟩)
    have hch := fun y t => (F.station_change M hi hJ hci hx y t).1
    have hlv := fun p hp hp' => (F.level_piece M hi hJ hci hcJ (x := x) (p := p) hx hp).1 hp'
    refine ⟨fun hs => ?_, fun hs e he => ?_⟩
    · intro θ C hθ hC
      obtain ⟨q, hq⟩ : ∃ q, q = lanePieceStart M i J side flip j₀ d path c x := ⟨_, rfl⟩
      obtain ⟨len, hlen⟩ : ∃ len, q + len = pieceEnd M i J side flip j₀ d path c x :=
        ⟨_, Nat.add_sub_of_le (by omega)⟩
      obtain ⟨f₂, hf₂⟩ := M.exists_freeBirth (k := k) (eupd (l + W)) hbT
        (t := F.markedTuple M hi hJ τ c s₀) hx rfl rfl (hK x) (hK (x + 1))
      revert θ C
      rw [← hlen]
      rw [← hlen] at hS₁' hch hlv hend
      rw [← hq] at hst0 hs₁ hS₁ hch hlv
      intro θ C hθ hC
      obtain ⟨θ₁, C₁', hθ₁, hC₁', g⟩ := F.exists_markedPass M hi hJ hci hcJ hc₁ hcol hb' hK hβ hτ
        hgS hx (hs.symm.trans (hSide x hx)) hN' (hS₁ hs) (hS₁' hs) hch (birthShift_step _ x)
        (P := fun y => (F.pushedMarking M hi hJ).wayTower τ
          (Function.update m i l) c b (-1) (q + y))
        (hP := fun y => (F.pushedMarking M hi hJ).towerAfter_wayTower τ _ c b (-1) (q + y))
        (G := fun y => F₂ (q + y))
        (lev := fun y => (F.pushedMarking M hi hJ).stepLevel c (q + y)) (len := len)
        (fun y hy => ⟨(hlv (q + y) (by omega) (by omega)).1, (hlv (q + y) (by omega) (by omega)).2,
          (hmv (q + y) (by omega)).1⟩)
        (eW _ q _ (if_congr (by omega) rfl rfl)) (eR x hx.le) (eR (x + 1) hx) hfree hf₂ hθ hC
      exact ((hs₁ hs θ₁ C₁' hθ₁ hC₁').comp g).congr
        (by rw [seqComp_add F₂ q len, Category.assoc]) (Category.assoc _ _ _)
    · intro θ C hθ hC
      have hx0 : x ≠ 0 := fun g => by
        subst g
        rw [side₀] at hs
        simp at hs
      obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ + 1 = lanePieceStart M i J side flip j₀ d path c x :=
        ⟨lanePieceStart M i J side flip j₀ d path c x - 1, by omega⟩
      obtain ⟨len, rfl⟩ : ∃ len, e = e₁ + len := ⟨e - e₁, by omega⟩
      obtain ⟨f₂, hf₂⟩ := M.exists_freeBirth (k := k) (eupd (l + W)) hbT
        (t := F.markedTuple M hi hJ τ c (!s₀)) hx rfl rfl (hK x) (hK (x + 1))
      rw [← he₁] at hch hS₂
      rw [← he] at hch hS₂'
      obtain ⟨θ₁, C₁', hθ₁, hC₁', g⟩ := F.exists_markedPass M hi hJ hci hcJ hc₁ hcol hb' hK hβ hτ
        hgS hx (hs.symm.trans (hSide x hx)) hN₀ (Js := (N₀.path c).take (e₁ + 3))
        (Jt := (N₀.path c).take (e₁ + len + 3)) (hS₂ hs) (hS₂' hs)
        (fun y t hy => (hmem (e₁ + 1) (by omega) (y, t)).trans
          ((or_congr_left (hch y t hy)).trans (hmem (e₁ + len + 1) (by omega) (y, t)).symm))
        (birthShift_step _ x)
        (P := fun y => N₀.wayTower τ (Function.update m i l) c b (-1) (e₁ + y + 3))
        (hP := fun y => N₀.towerAfter_wayTower τ _ c b (-1) (e₁ + y + 3))
        (G := fun y => Fs (e₁ + y + 3))
        (lev := fun y => N₀.stepLevel c (e₁ + y + 3)) (len := len)
        (fun y hy => by
          have g := hlv (e₁ + y + 1) (by omega) (by omega)
          rw [← hget (e₁ + y + 1) (by omega)] at g
          exact ⟨g.1, g.2, (hmv (e₁ + y + 3) (by omega)).2⟩)
        (eW _ (e₁ + 3) _ (if_congr (by omega) rfl rfl)) (eR x hx.le) (eR (x + 1) hx)
        hfree hf₂ hθ hC
      exact ((hs₂ hs e₁ he₁ θ₁ C₁' hθ₁ hC₁').comp g).congr
        (by rw [seqComp_add (fun y => Fs (y + 3)) e₁ len]; simp only [Category.assoc])
        (Category.assoc _ _ _)
  -- from the end of a piece to the start of the next
  have link : ∀ x (hx : x + 1 < (M.path c).length),
      (Side x = s₀ → R₁ (x + 1) (pieceEnd M i J side flip j₀ d path c x)) ∧
        (Side x = (!s₀) → ∀ e, e + 1 = pieceEnd M i J side flip j₀ d path c x → R₂ (x + 1) e) →
      (Side (x + 1) = s₀ → R₁ (x + 1) (lanePieceStart M i J side flip j₀ d path c (x + 1))) ∧
        (Side (x + 1) = (!s₀) → ∀ e, e + 1 = lanePieceStart M i J side flip j₀ d path c (x + 1) →
          R₂ (x + 1) e) := fun x hx ⟨he₁, he₂⟩ => by
    have hxl : x < (M.path c).length := by omega
    obtain ⟨hst, hroom⟩ := hstep x hx
    by_cases hj : (M.pathPoint c (x + 1)).1 = j₀
    swap
    · rw [if_neg hj, Nat.add_zero] at hst
      have e := M.sides_off hx hj
      rw [← hSide x hxl, ← hSide (x + 1) hx] at e
      rw [← hst, ← e]
      exact ⟨he₁, he₂⟩
    rw [if_pos hj] at hst
    have opp := sides_at_band M H.pos H.lt hx hj
    rw [← hSide x hxl, ← hSide (x + 1) hx] at opp
    obtain ⟨hS₁, hS₂⟩ := state x hxl (x + 1) _ (.inr ⟨rfl, rfl⟩)
    obtain ⟨hS₁', hS₂'⟩ := state (x + 1) hx (x + 1) _ (.inl ⟨rfl, rfl⟩)
    have hch := fun y t => (F.station_change M hi hJ hci hxl y t).2
    have hlv := fun p hp hp' => (F.level_piece M hi hJ hci hcJ (x := x) (p := p) hxl
      (by have := F.chain_pos M hci hxl; omega)).2 hp hp'
    have := F.chain_pos M hci hxl
    refine ⟨fun hs' => ?_, fun hs' e he => ?_⟩
    · intro θ C hθ hC
      have hs : Side x = !s₀ := by rw [opp, hs']
      obtain ⟨p, hp⟩ : ∃ p, p + 1 = pieceEnd M i J side flip j₀ d path c x :=
        ⟨pieceEnd M i J side flip j₀ d path c x - 1, by omega⟩
      revert θ C
      rw [← hst, ← hp] at hS₁' hch hroom hlv ⊢
      rw [← hp] at hS₂
      intro θ C hθ hC
      obtain ⟨θ₀, C₀', hθ₀, hC₀'⟩ := F.exists_markedStation M hi hJ hci hcJ hc₁ hcol hb' hK hβ hτ
        hgS hN₀ (hS₂ hs) _ (eW N₀ (p + 3) (birthShift (M.path c).length (x + 1))
          (if_congr (by omega) rfl rfl)) (N₀.towerAfter_wayTower τ _ c b (-1) (p + 3))
        (eR (x + 1) hxl) (M.towerAfter_birthTower τT τT _ _ c b (x + 1)) (k := k)
      obtain ⟨⟨vA, mA⟩, vB, mB⟩ := hAB (p + 3) (by omega) (by omega)
      obtain ⟨-, vB', mB'⟩ := hAB (p + 4) (by omega) (by omega)
      have := vA.isIso
      have := vB'.isIso
      have hb₁ := hlv (p + 1) (by omega) (by omega)
      have hb₂ := hlv (p + 2) (by omega) (by omega)
      rw [← hget _ (by omega)] at hb₁ hb₂
      obtain ⟨ε, hε⟩ := hsq (p + 2) (by omega)
      obtain ⟨eq, eg⟩ := F.markedShift_eq M hi hJ (τ := τ) hc₁ hN₀
      obtain ⟨eq', eg'⟩ := F.markedShift_eq M hi hJ (τ := τ) hc₁ hN'
      have g := F.isCarried_markedFlipFour M hi hJ hci hcJ hcol hK hβ hcaps hN₀ hN' (hS₂ hs)
        (hS₁' hs') (fun y t hy => (hout (p + 1) (by omega) y t hy).trans (hch y t hy))
        eq eg eq' eg' (l₁ := N₀.stepLevel c (p + 3)) (l₂ := N₀.stepLevel c (p + 4))
        (l₃ := N₀.stepLevel c 0) (l₄ := N₁.stepLevel c 0)
        (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl
          exacts [by simpa [TangleMarking.stepLevel] using hb₁,
            by simpa [TangleMarking.stepLevel] using hb₂, hlev N₀ (.inl rfl), hlev N₁ (.inr rfl)])
        (hmv (p + 3) (by omega)).2 (hmv (p + 4) (by omega)).2
        (IsStageMove.inv_windowIso vB' mB') (IsStageMove.inv_windowIso vA mA)
        (eR (x + 1) hxl) hθ₀ hθ hC₀' hC
      refine (((he₂ hs p hp θ₀ C₀' hθ₀ hC₀').comp g).congr rfl (Category.comp_id _)).smul_moves
        (x := (ε : k)) ?_
      have hε' := congrArg (fun z => eqToHom e₀ ≫ z ≫ inv (B (p + 4)) ≫ inv (A (p + 3))) hε
      simpa [seqComp, Category.assoc, Linear.comp_smul, Linear.smul_comp] using hε'
    · intro θ C hθ hC
      have hs : Side x = s₀ := by rw [opp, hs', Bool.not_not]
      obtain ⟨p, hp⟩ : ∃ p, p = pieceEnd M i J side flip j₀ d path c x := ⟨_, rfl⟩
      obtain rfl : e = p + 1 := by omega
      rw [← hst, ← hp] at hS₂' hch hroom hlv
      rw [← hp] at hS₁ he₁
      obtain ⟨θ₀, C₀', hθ₀, hC₀'⟩ := F.exists_markedStation M hi hJ hci hcJ hc₁ hcol hb' hK hβ hτ
        hgS hN' (hS₁ hs) _ (eW _ p (birthShift (M.path c).length (x + 1))
          (if_congr (by omega) rfl rfl))
        ((F.pushedMarking M hi hJ).towerAfter_wayTower τ _ c b (-1) p)
        (eR (x + 1) hxl) (M.towerAfter_birthTower τT τT _ _ c b (x + 1)) (k := k)
      obtain ⟨⟨-, mA⟩, -⟩ := hAB (p + 2) (by omega) (by omega)
      obtain ⟨-, -, mB⟩ := hAB (p + 3) (by omega) (by omega)
      obtain ⟨eq, eg⟩ := F.markedShift_eq M hi hJ (τ := τ) hc₁ hN'
      obtain ⟨eq', eg'⟩ := F.markedShift_eq M hi hJ (τ := τ) hc₁ hN₀
      have g := F.isCarried_markedFlipFour M hi hJ hci hcJ hcol hK hβ hcaps hN' hN₀ (hS₁ hs)
        (hS₂' hs') (fun y t hy => (hch y t hy).trans (hout (p + 2) (by omega) y t hy).symm)
        eq eg eq' eg' (l₁ := (F.pushedMarking M hi hJ).stepLevel c p)
        (l₂ := (F.pushedMarking M hi hJ).stepLevel c (p + 1))
        (l₃ := N₁.stepLevel c 0) (l₄ := N₀.stepLevel c 0)
        (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl
          exacts [hlv p (by omega) (by omega), hlv (p + 1) (by omega) (by omega),
            hlev N₁ (.inr rfl), hlev N₀ (.inl rfl)])
        (hmv p (by omega)).1 (hmv (p + 1) (by omega)).1 mA mB
        (eR (x + 1) hxl) hθ₀ hθ hC₀' hC
      refine (((he₁ hs θ₀ C₀' hθ₀ hC₀').comp g).congr rfl
        (Category.comp_id _)).of_eqUpToUnit ?_
      have := EqUpToUnit.comp_left (k := k) (eqToHom e₀) (hsq (p + 1) (by omega)).symm
      simpa [seqComp, Category.assoc] using this
  -- the first station
  have first : R₁ 0 0 := fun θ C hθ hC => by
    obtain ⟨eq₀, eg₀⟩ := F.stationShift_eq_zero M hi hJ (τ := τ) (c := c) false
    obtain ⟨eq', eg'⟩ := F.markedShift_eq M hi hJ (τ := τ) hc₁ hN'
    obtain ⟨hB₀, hin₀⟩ := F.stationFine_zero M hi hJ (τ := τ) (c := c) 0
    obtain ⟨θ₁, -, hθ₁⟩ := F.exists_isOffCut hsF hci hcJ hcol hb' M hi (hK 0) hβ hB₀ hin₀
      eq₀ eg₀ (eW (F.pushedMarking M hi hJ) 0 0 (by simp))
      ((F.pushedMarking M hi hJ).towerAfter_wayTower τ _ c b (-1) 0) (k := k)
    obtain ⟨C', hC'⟩ := F.exists_stationCut M hi hJ hτ hgS (hK 0) (c := c) false 0 (k := k)
    have s0 : birthShift (M.path c).length 0 = 0 := by simp [birthShift]
    have eR₀ := eR 0 h0.le
    rw [s0] at eR₀
    have hC'' := hC'.conj_eqToHom eR₀ rfl (M.towerAfter_birthTower τT τT _ _ c b 0)
      ((hK 0).towerAfter_offSiteTower _ T.isPath (IsOffSite.planar_nil (n₁ + n₂)) _ _ _)
    obtain ⟨eb', eX, hc⟩ := F.exists_straightStation M hi hJ hbT H
      (by funext s; simp [grownMultiplicity]) (by funext s; simp [grownMultiplicity])
      (fun _ => Iff.rfl) rfl eband hA hθ₁
    have g₂ := F.isCarried_markedFlip M hi hJ hci hcJ hcol hK hβ hcaps hN' hN' hsF
      (F.isOffState_ends M hi hJ hci hcJ H.pos H.lt s₀).1 (fun _ _ _ => Iff.rfl)
      eq₀ eg₀ eq' eg'
      (P := fun _ => (F.pushedMarking M hi hJ).wayTower τ (Function.update m i l) c b (-1) 0)
      (hP := fun _ => (F.pushedMarking M hi hJ).towerAfter_wayTower τ _ c b (-1) 0)
      (G := fun _ => 𝟙 _) (lev := fun _ => 0) (len := 0)
      (fun y hy => absurd hy (Nat.not_lt_zero _)) eR₀ hθ₁ hθ hC'' hC
    exact ((hc e₀'.symm hC'' hC₀).2.comp g₂).congr (by simp [seqComp]) (by simp [seqComp])
  have main : ∀ x (hx : x < (M.path c).length),
      (Side x = s₀ → R₁ (x + 1) (pieceEnd M i J side flip j₀ d path c x)) ∧
        (Side x = (!s₀) → ∀ e, e + 1 = pieceEnd M i J side flip j₀ d path c x → R₂ (x + 1) e) := by
    intro x
    induction x with
    | zero =>
      exact fun hx => piece 0 hx (fun _ => by rw [st₀]; exact first)
        fun hs => by rw [side₀] at hs; simp at hs
    | succ x ih =>
      intro hx
      obtain ⟨l₁, l₂⟩ := link x hx (ih (by omega))
      exact piece (x + 1) hx l₁ l₂
  -- the last changes and the straight station
  obtain ⟨x, hxe⟩ : ∃ x, x + 1 = (M.path c).length := ⟨(M.path c).length - 1, by omega⟩
  have hxl : x < (M.path c).length := by omega
  have hlx := hlast x hxe
  obtain ⟨p, hp⟩ : ∃ p, p + 1 = pieceEnd M i J side flip j₀ d path c x :=
    ⟨pieceEnd M i J side flip j₀ d path c x - 1, by have := F.chain_pos M hci hxl; omega⟩
  have hs : Side x = !s₀ := by
    rw [hSide x hxl]
    simpa [show (M.path c).length - 1 = x by omega] using wrap
  have sL : birthShift (M.path c).length (x + 1) = 0 := by simp [birthShift, hxe]
  have hsL₂ : IsOffState T T' i J side flip j₀ d path c (!s₀) ((M.path c).take (x + 1))
      ((N₀.path c).take (p + 3)) := by
    have g := (state x hxl (x + 1) _ (.inr ⟨rfl, rfl⟩)).2 hs
    rwa [← hp] at g
  rw [← hxe] at hsL
  -- the straight cable with two parallels more
  have em : Function.update m₂ i l = addTwo (Function.update m i l) c := eupd l
  have eP : (F.pushedMarking M hi hJ).colourTower τ (Function.update m₂ i l) =
      levelTower u T'.layers (cableBase (Function.update m i l))
        (grownMultiplicity T'.layers (Function.update m i l) ((F.pushedMarking M hi hJ).path c)) b
        (F.stationFine M hi hJ τ c (birthShift (M.path c).length (x + 1))) := by
    rw [em, ← (F.pushedMarking M hi hJ).wayTower_full (t := τ) (a := b) (-1) le_rfl,
      eW _ _ 0 (by simp), List.take_length, sL]
  obtain ⟨eq₀, eg₀⟩ := F.stationShift_eq_zero M hi hJ (τ := τ) (c := c) false
  have eq₂ : F.stationShift M hi hJ τ c false (birthShift (M.path c).length (x + 1)) =
      sideShift (pushOffStrands i J side flip) T.layers j₀ false
        (F.stationFine M hi hJ τ c (birthShift (M.path c).length (x + 1))) := by rw [sL]; exact eq₀
  have eg₂ : F.stationGap M hi hJ τ false =
      sideGap (pushOffStrands i J side flip) T.layers j₀ false
        (F.stationFine M hi hJ τ c (birthShift (M.path c).length (x + 1))) := by rw [sL]; exact eg₀
  obtain ⟨hB, hin⟩ := F.stationFine_zero M hi hJ (τ := τ) (c := c)
    (birthShift (M.path c).length (x + 1))
  obtain ⟨θ₂, -, hθ₂⟩ := F.exists_isOffCut hsL hci hcJ hcol hb' M hi (hK (x + 1)) hβ hB hin
    eq₂ eg₂ eP ((F.pushedMarking M hi hJ).towerAfter_colourTower τ _) (k := k)
  obtain ⟨C₂, hC₂⟩ := F.exists_stationCut M hi hJ hτ hgS (hK (x + 1)) (c := c) false
    (birthShift (M.path c).length (x + 1)) (k := k)
  have hC₂' := hC₂.conj_eqToHom (eR (x + 1) hxl) rfl
    (M.towerAfter_birthTower τT τT _ _ c b (x + 1))
    ((hK (x + 1)).towerAfter_offSiteTower _ T.isPath (IsOffSite.planar_nil (n₁ + n₂)) _ _ _)
  obtain ⟨eb', eX, hc⟩ := F.exists_straightStation M hi hJ hbT H₂
    (by rw [hxe, List.take_length, grownMultiplicity_circuit (M.isCircuit c) (eupd _)])
    (by rw [grownMultiplicity_circuit ((F.pushedMarking M hi hJ).isCircuit c) (eupd _)])
    hpar sL eband hA₂ hθ₂
  -- the two changes of marking
  obtain ⟨θ₀, C₀', hθ₀, hC₀'⟩ := F.exists_markedStation M hi hJ hci hcJ hc₁ hcol hb' hK hβ hτ
    hgS hN₀ hsL₂ _ (eW N₀ (p + 3) (birthShift (M.path c).length (x + 1))
      (if_congr (by omega) rfl rfl)) (N₀.towerAfter_wayTower τ _ c b (-1) (p + 3))
    (eR (x + 1) hxl) (M.towerAfter_birthTower τT τT _ _ c b (x + 1)) (k := k)
  have eT : N₀.wayTower τ (Function.update m i l) c b (-1) (p + 3) =
      N₀.colourTower τ (Function.update m₂ i l) := by
    rw [em, N₀.wayTower_full (-1) (by omega)]
  obtain ⟨eq₁, eg₁⟩ := F.markedShift_eq M hi hJ (τ := τ) hc₁ hN₀
  let P : ℕ → List TowerStage := fun
    | 0 => N₀.wayTower τ (Function.update m i l) c b (-1) (p + 3)
    | 1 => N₁.colourTower τ (Function.update m₂ i l)
    | _ + 2 => (F.pushedMarking M hi hJ).colourTower τ (Function.update m₂ i l)
  have hP : ∀ y, towerAfter u.length (P y) = v.length := fun
    | 0 => N₀.towerAfter_wayTower τ _ c b (-1) (p + 3)
    | 1 => N₁.towerAfter_colourTower τ _
    | _ + 2 => (F.pushedMarking M hi hJ).towerAfter_colourTower τ _
  let Gs : ∀ y, towerArrow k u.length (P y) (hP y) ⟶
      towerArrow k u.length (P (y + 1)) (hP (y + 1)) := fun
    | 0 => eqToHom (towerArrow_congr eT (hP 0) (N₀.towerAfter_colourTower τ _)) ≫ E
    | 1 => E'
    | _ + 2 => 𝟙 _
  have g := F.isCarried_markedFlip M hi hJ hci hcJ hcol hK hβ hcaps hN₀ hN' hsL₂ hsL
    (fun y t hy => (hout (p + 1) (by omega) y t hy).trans <| by
      have e := (F.station_change M hi hJ hci hxl y t).2 hy
      rw [← hp, lanePieceStart_succ M hci hxl, F.length_offBridge M hci hcJ, hxe,
        M.pathPoint_length, M.pathPoint_zero, if_pos hc₁, ← hp] at e
      rw [e, List.take_of_length_le (by omega)])
    eq₁ eg₁ eq₂ eg₂ (P := P) (hP := hP) (G := Gs)
    (lev := fun y => if y = 0 then N₀.stepLevel c 0 else N₁.stepLevel c 0) (len := 2)
    (fun y hy => by
      rcases y with _ | _ | y
      · simpa [hlev N₀ (.inl rfl)] using
          (N₀.isStageMove_windowIso c hE).conj eT rfl (hP 0) (hP 1)
      · simpa [hlev N₁ (.inr rfl)] using N₁.isStageMove_windowIso c hE'
      · omega)
    (eR (x + 1) hxl) hθ₀ hθ₂ hC₀' hC₂'
  have last := ((main x hxl).2 hs p hp θ₀ C₀' hθ₀ hC₀').comp g
  have fin := last.comp (hc ((congrArg _ hxe).trans eL') hC₂' hC₁).1
  refine (fin.smul_moves (x := x₀) ?_).congr rfl ?_
  · refine congrArg (fun z => x₀ • z) ?_
    rw! [show (N₀.path c).length - 3 = p by omega]
    simp [seqComp, Gs, Category.assoc]
    erw [Category.comp_id]
  · rw! [← hxe]
    simp [seqComp]

end Drivers

end BandFrame

end FoamCat

end
