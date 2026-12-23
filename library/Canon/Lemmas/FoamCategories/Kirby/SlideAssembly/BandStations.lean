/-
The stations of an annulus off the band in the two diagrams, and the passages between them.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.CarriedSaddle
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherWay

/-!
# Passages between stations off the band

At a station the band sum has the shifts of the diagram with the shift beside the word moved to
`i`.  The moves of a piece of the way and those across the band after it, or before it when the
annulus dies, are carried by the move of the diagram at the segment.

## Main results

* `FoamCat.BandFrame.exists_offStation`: **a station**.
* `FoamCat.BandFrame.isCarried_pieceMoves`, `FoamCat.BandFrame.isCarried_turnMoves`: the moves.
* `FoamCat.BandFrame.exists_birthPass`, `FoamCat.BandFrame.exists_deathPass`: **the passages**.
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

section Stations

variable {c : Fin r} (hci : c ≠ i) (hcJ : some c ≠ J) (hc₀ : (M.point c).1 ≠ j₀)
  {mT m' : Fin r → ℕ} {a : ℕ}
  (hcol : ∀ y : TangleStrand r,
    cableBase mT y.1 = cabledWidth (cableBase m') (pushOffStrands i J side flip y))
  (ha : a ≤ m' c) {k : Type} [Field k] {n₁ n₂ : ℕ}
  (hK : ∀ n, IsOffSite u T.layers (cableBase mT) j₀ (min posZ posW) n₁ n₂
    (grownMultiplicity T.layers mT ((M.path c).take n))
    (turnbackWords u T.layers (cableBase mT) (grownMultiplicity T.layers mT ((M.path c).take n)) a))
  (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) (offBand m' J M i (min posZ posW)))
  (hcaps : IsCapsCups (n₁ + n₂) (offBand m' J M i (min posZ posW)))
  {τ τT : Fin r → ℤ}
  (hτ : ∀ l, l ≠ j₀ → M.levelShift (fun e => -τT e) l = M.levelShift (fun e => -τ e) l)
  {gS : ℤ} (hgS : M.levelShift (fun e => -τ e) j₀ + gS = M.levelShift (fun e => -τT e) j₀)

/-- The shift beside the word on a side. -/
abbrev stationGap (τ : Fin r → ℤ) (above : Bool) : ℤ :=
  sideGap (pushOffStrands i J side flip) T.layers j₀ above
    ((F.pushedMarking M hi hJ).levelShift fun e => -τ e)

/-- The tuple of the diagram on a side: the shift beside the word is off `i`. -/
abbrev stationTuple (τ : Fin r → ℤ) (above : Bool) : Fin r → ℤ :=
  Function.update τ i (τ i + F.stationGap M hi hJ τ above)

/-- The shifts of the diagram at a station. -/
abbrev stationShift (τ : Fin r → ℤ) (c : Fin r) (above : Bool) (δ : ℤ) : ℕ → ℤ :=
  M.levelShift fun e => -(F.stationTuple M hi hJ τ above) e + if e = c then δ else 0

/-- The shifts of the band sum at a station. -/
abbrev stationFine (τ : Fin r → ℤ) (c : Fin r) (δ : ℤ) : ℕ → ℤ :=
  (F.pushedMarking M hi hJ).levelShift fun e => -τ e + if e = c then δ else 0

include hc₀ in
/-- The shifts of a station are the sides of those of the band sum. -/
theorem stationShift_eq (above : Bool) (δ : ℤ) :
    F.stationShift M hi hJ τ c above δ =
        sideShift (pushOffStrands i J side flip) T.layers j₀ above (F.stationFine M hi hJ τ c δ) ∧
      F.stationGap M hi hJ τ above =
        sideGap (pushOffStrands i J side flip) T.layers j₀ above (F.stationFine M hi hJ τ c δ) := by
  obtain ⟨e₁, e₂⟩ := F.levelShift_pushedMarking_band M hc₀ hi hJ (fun e => -τ e) δ
  have eg : F.stationGap M hi hJ τ above =
      sideGap (pushOffStrands i J side flip) T.layers j₀ above (F.stationFine M hi hJ τ c δ) := by
    simp only [stationGap, sideGap, stationFine, e₁, e₂]
  refine ⟨?_, eg⟩
  rw [F.sideShift_pushedMarking M hi hJ τ δ above, ← eg]

/-- With no shift at the mark this needs nothing of the mark. -/
theorem stationShift_eq_zero (above : Bool) :
    F.stationShift M hi hJ τ c above 0 =
        sideShift (pushOffStrands i J side flip) T.layers j₀ above (F.stationFine M hi hJ τ c 0) ∧
      F.stationGap M hi hJ τ above =
        sideGap (pushOffStrands i J side flip) T.layers j₀ above (F.stationFine M hi hJ τ c 0) := by
  have eg : F.stationGap M hi hJ τ above =
      sideGap (pushOffStrands i J side flip) T.layers j₀ above (F.stationFine M hi hJ τ c 0) := by
    simp [stationGap, stationFine]
  refine ⟨?_, eg⟩
  rw [F.sideShift_pushedMarking M hi hJ τ 0 above, ← eg]

/-- The shifts of the band sum vanish inside the band and the blocks. -/
theorem stationFine_zero (δ : ℤ) :
    F.stationFine M hi hJ τ c δ (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) = 0 ∧
      ∀ l L, T.layers[l]? = some L → ∀ x, 0 < x →
        x < (laneBlock (pushOffStrands i J side flip) L).length →
        F.stationFine M hi hJ τ c δ
          (pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 l + x) = 0 := by
  refine ⟨F.levelShift_pushedMarking_zero M hi hJ _ fun l _ => ?_, fun l L hL x hx₀ hx =>
    F.levelShift_pushedMarking_zero M hi hJ _ fun l' hl' => ?_⟩
  · constructor <;> intro g₀
    all_goals
      have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers g₀
      omega
  · have hb := blockBottom_succ (D := pushOffStrands i J side flip) hL
    rcases Nat.lt_or_ge l l' with g | g
    · have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers (show l + 1 ≤ l' from g)
      constructor <;> intro <;> simp only [pushedBottom] <;> split <;> omega
    · have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers g
      constructor <;> intro <;> simp only [pushedBottom] <;> split <;> omega

/-- The shifts of a station at a level. -/
theorem stationShift_apply (above : Bool) (δ : ℤ) (l : ℕ) :
    F.stationShift M hi hJ τ c above δ l =
      M.levelShift (fun e => -τ e) l + (if (M.point c).1 = l then δ else 0) -
        if l = j₀ then F.stationGap M hi hJ τ above else 0 := by
  simp only [stationShift, stationTuple]
  rw [levelShift_update M hi, M.levelShift_add]

include hτ hgS in
/-- The straight cut of the diagram at a station. -/
theorem exists_stationCut {base : Option (Fin r) → ℕ} {ν : ℕ × ℕ → ℕ}
    {V : ℕ × ℕ → List PlanarPiece}
    (K : IsOffSite u T.layers base j₀ (min posZ posW) n₁ n₂ ν V) (above : Bool) (δ : ℤ) :
    ∃ C : K.stateArrow k (M.levelShift fun e => -τT e + if e = c then δ else 0) ⟶
        K.offArrow k above (F.stationShift M hi hJ τ c above δ) gS
          (F.stationGap M hi hJ τ above) (IsOffSite.planar_nil (n₁ + n₂)),
      IsWindowIso (2 * j₀) 1 3 C :=
  K.exists_straightCut above
    (fun l hl => by
      rw [F.stationShift_apply M hi hJ, M.levelShift_add, hτ l hl, if_neg hl, sub_zero])
    (by rw [F.stationShift_apply M hi hJ, M.levelShift_add, if_pos rfl, ← hgS]; ring)

include hτ hgS in
/-- The straight cut of a cable of the diagram. -/
theorem exists_firstCut {m : Fin r → ℕ}
    (H : IsOffSite u T.layers (cableBase m) j₀ (min posZ posW) n₁ n₂ (segmentBase T.layers m)
      fun _ => []) :
    ∃ C : M.colourArrow k τT m ⟶ H.offArrow k false (F.stationShift M hi hJ τ c false 0) gS
        (F.stationGap M hi hJ τ false) (IsOffSite.planar_nil (n₁ + n₂)),
      IsWindowIso (2 * j₀) 1 3 C := by
  obtain ⟨C, hC⟩ := F.exists_stationCut M hi hJ hτ hgS H (c := c) false 0 (k := k)
  have e : M.colourTower τT m = stateTower T.layers (cableBase m) (segmentBase T.layers m)
      (configPieces u T.layers (cableBase m) (segmentBase T.layers m) fun _ => [])
      (M.levelShift fun e => -τT e + if e = c then (0 : ℤ) else 0) := by
    simp [M.colourTower_eq_config τT m i]
  exact ⟨_, hC.conj_eqToHom e rfl (M.towerAfter_colourTower τT m) _⟩

include hci hcJ hc₀ hcol ha hτ hgS in
/-- **A station exists**: the refinement of the cable of the band sum and the cut of the one of
the diagram. -/
theorem exists_offStation (above : Bool) {n : ℕ} {Jc : List (ℕ × ℕ)}
    (hS : IsOffState T T' i J side flip j₀ d path c above ((M.path c).take n) Jc) (δ : ℤ)
    {P : List TowerStage}
    (eP : P = levelTower u T'.layers (cableBase m') (grownMultiplicity T'.layers m' Jc) a
      (F.stationFine M hi hJ τ c δ))
    (hP : towerAfter u.length P = v.length) {R : List TowerStage}
    (eR : R = stateTower T.layers (cableBase mT) (grownMultiplicity T.layers mT ((M.path c).take n))
      (configPieces u T.layers (cableBase mT) (grownMultiplicity T.layers mT ((M.path c).take n))
        (turnbackWords u T.layers (cableBase mT)
          (grownMultiplicity T.layers mT ((M.path c).take n)) a))
      (M.levelShift fun e => -τT e + if e = c then δ else 0))
    (hR : towerAfter u.length R = v.length) :
    ∃ (θ : (hK n).offArrow k above (F.stationShift M hi hJ τ c above δ) 0
          (F.stationGap M hi hJ τ above) hβ ⟶ towerArrow k u.length P hP)
      (C : towerArrow k u.length R hR ⟶ (hK n).offArrow k above
          (F.stationShift M hi hJ τ c above δ) gS (F.stationGap M hi hJ τ above)
          (IsOffSite.planar_nil (n₁ + n₂))),
      F.IsOffCut M (hK n) hβ Jc (F.stationFine M hi hJ τ c δ) θ ∧
        IsWindowIso (2 * j₀) 1 3 C := by
  obtain ⟨e₁, e₂⟩ := F.stationShift_eq M hi hJ hc₀ (τ := τ) above δ
  obtain ⟨hB, hin⟩ := F.stationFine_zero M hi hJ (τ := τ) (c := c) δ
  obtain ⟨θ, -, hθ⟩ := F.exists_isOffCut hS hci hcJ hcol ha M hi (hK n) hβ hB hin e₁ e₂ eP hP
    (k := k)
  subst eR
  obtain ⟨C, hC⟩ := F.exists_stationCut M hi hJ hτ hgS (hK n) (c := c) above δ (k := k)
  exact ⟨θ, C, hθ, hC⟩

/-- Two shifts at the mark differ at the mark alone. -/
theorem stationFine_congr {δ δ' : ℤ} {x : ℕ}
    (h : δ = δ' ∨ ((F.pushedMarking M hi hJ).point c).1 ≠ x) :
    F.stationFine M hi hJ τ c δ x = F.stationFine M hi hJ τ c δ' x := by
  simp only [stationFine, TangleMarking.levelShift_add]
  rcases h with rfl | h
  · rfl
  · simp [h]

include hci hcJ hc₀ hcol ha in
/-- **The moves of a piece are carried** by the move at its segment, in either direction. -/
theorem isCarried_pieceMoves {x : ℕ} (hx : x < (M.path c).length) {ns nt : ℕ}
    (hnm : ns = x ∧ nt = x + 1 ∨ ns = x + 1 ∧ nt = x)
    {Js Jt : List (ℕ × ℕ)}
    (hS : IsOffState T T' i J side flip j₀ d path c (decide (j₀ ≤ (M.path c)[x].1))
      ((M.path c).take ns) Js)
    (hS' : IsOffState T T' i J side flip j₀ d path c (decide (j₀ ≤ (M.path c)[x].1))
      ((M.path c).take nt) Jt)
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
    {R R' : List TowerStage} {hR : towerAfter u.length R = v.length}
    {hR' : towerAfter u.length R' = v.length}
    (eR : R = stateTower T.layers (cableBase mT)
      (grownMultiplicity T.layers mT ((M.path c).take ns))
      (configPieces u T.layers (cableBase mT) (grownMultiplicity T.layers mT ((M.path c).take ns))
        (turnbackWords u T.layers (cableBase mT)
          (grownMultiplicity T.layers mT ((M.path c).take ns)) a))
      (M.levelShift fun e => -τT e + if e = c then δ else 0))
    (eR' : R' = stateTower T.layers (cableBase mT)
      (grownMultiplicity T.layers mT ((M.path c).take nt))
      (configPieces u T.layers (cableBase mT) (grownMultiplicity T.layers mT ((M.path c).take nt))
        (turnbackWords u T.layers (cableBase mT)
          (grownMultiplicity T.layers mT ((M.path c).take nt)) a))
      (M.levelShift fun e => -τT e + if e = c then δ' else 0))
    {fT : towerArrow k u.length R hR ⟶ towerArrow k u.length R' hR'}
    (hfT : IsFreeLift (2 * (M.path c)[x].1) 3 fT)
    {f : (hK ns).stateArrow k (F.stationShift M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)) δ) ⟶
      (hK nt).stateArrow k (F.stationShift M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)) δ')}
    (hf : IsFreeLift (2 * (M.path c)[x].1) 3 f)
    {θ : (hK ns).offArrow k (decide (j₀ ≤ (M.path c)[x].1))
        (F.stationShift M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)) δ) 0
        (F.stationGap M hi hJ τ (decide (j₀ ≤ (M.path c)[x].1))) hβ ⟶
      towerArrow k u.length (P 0) (hP 0)}
    {θ' : (hK nt).offArrow k (decide (j₀ ≤ (M.path c)[x].1))
        (F.stationShift M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)) δ') 0
        (F.stationGap M hi hJ τ (decide (j₀ ≤ (M.path c)[x].1))) hβ ⟶
      towerArrow k u.length (P len) (hP len)}
    (hθ : F.IsOffCut M (hK ns) hβ Js (F.stationFine M hi hJ τ c δ) θ)
    (hθ' : F.IsOffCut M (hK nt) hβ Jt (F.stationFine M hi hJ τ c δ') θ')
    {C : towerArrow k u.length R hR ⟶ (hK ns).offArrow k (decide (j₀ ≤ (M.path c)[x].1))
      (F.stationShift M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)) δ) gS
      (F.stationGap M hi hJ τ (decide (j₀ ≤ (M.path c)[x].1)))
      (IsOffSite.planar_nil (n₁ + n₂))}
    {C' : towerArrow k u.length R' hR' ⟶ (hK nt).offArrow k (decide (j₀ ≤ (M.path c)[x].1))
      (F.stationShift M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)) δ') gS
      (F.stationGap M hi hJ τ (decide (j₀ ≤ (M.path c)[x].1)))
      (IsOffSite.planar_nil (n₁ + n₂))}
    (hCw : IsWindowIso (2 * j₀) 1 3 C) (hCw' : IsWindowIso (2 * j₀) 1 3 C') :
    IsOffSite.IsCarried θ θ' C C'
      (seqComp (X := fun y => towerArrow k u.length (P y) (hP y)) G len) fT := by
  obtain ⟨σ, hσ, -, -, -⟩ := M.exists_pathSegment c hx
  obtain ⟨L₀, hl, -⟩ := segmentAt_eq_some.1 hσ
  have hl' := (List.getElem?_eq_some_iff.1 hl).1
  have hν : ∀ y t, y ≠ (M.path c)[x].1 →
      ((y, t) ∈ (M.path c).take ns ↔ (y, t) ∈ (M.path c).take nt) := fun y t hy => by
    have key : (y, t) ∈ (M.path c).take (x + 1) ↔ (y, t) ∈ (M.path c).take x := by
      rw [List.take_succ_eq_append_getElem hx, List.mem_append, List.mem_singleton]
      exact or_iff_left fun e => hy (congrArg Prod.fst e)
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [key.symm, key]
  have hmark : ∀ {y : ℕ}, (y ≠ pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2
        (M.path c)[x].1 ∧
      y ≠ blockBottom (pushOffStrands i J side flip) T.layers ((M.path c)[x].1 + 1) +
        (if (M.path c)[x].1 < j₀ then 0 else 2)) →
      δ = δ' ∨ ((F.pushedMarking M hi hJ).point c).1 ≠ y := fun ⟨h₁, h₂⟩ => by
    rcases hδ with h | h
    · exact .inl h
    · rcases F.markLevel_piece M hi hJ hc₀ hx h with e | e
      · exact .inr (e ▸ Ne.symm h₁)
      · exact .inr (e ▸ Ne.symm h₂)
  have inner : ((F.pushedMarking M hi hJ).point c).1 ≠ 0 ∧
      ((F.pushedMarking M hi hJ).point c).1 ≠ blockBottom (pushOffStrands i J side flip) T.layers
        T.layers.length + 2 := by
    obtain ⟨y, hy, hyc, -⟩ := M.exists_markStrand c
    obtain ⟨h₀, h₁⟩ := levelWord_name_inner T hy hyc
    have hD := isDoubling_pushOffStrands i J side flip
    have := blockBottom_lt hD T.layers h₁ le_rfl
    have := blockBottom_lt hD T.layers h₀ h₁.le
    obtain ⟨-, ⟨-, e⟩ | ⟨-, e⟩⟩ := F.level_pushedMarking M hi hJ c <;>
      simp only [blockBottom, List.take_zero, List.flatMap_nil, List.length_nil] at * <;> omega
  subst eR eR'
  exact F.isCarried_offStep M hci hcJ hcol hi (hK ns) (hK nt) hβ ha hl' hS hS' hν hJst
    (fun y h₁ h₂ => F.stationFine_congr M hi hJ (hmark ⟨h₁, h₂⟩))
    ⟨F.stationFine_congr M hi hJ (.inr inner.1), F.stationFine_congr M hi hJ (.inr inner.2)⟩
    (F.stationFine_zero M hi hJ (τ := τ) (c := c) δ).1 hθ hθ' hf hfT hCw hCw' hG

include hci hcJ hc₀ hcol hcaps in
/-- **The moves across the band are carried** by none. -/
theorem isCarried_turnMoves {above above' : Bool} {n : ℕ} {Js Jt : List (ℕ × ℕ)}
    (hS : IsOffState T T' i J side flip j₀ d path c above ((M.path c).take n) Js)
    (hS' : IsOffState T T' i J side flip j₀ d path c above' ((M.path c).take n) Jt)
    (hJst : ∀ b t, (b < blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
        blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2 ≤ b) →
      ((b, t) ∈ Js ↔ (b, t) ∈ Jt))
    {δ : ℤ}
    {P : ℕ → List TowerStage} {hP : ∀ y, towerAfter u.length (P y) = v.length}
    {G : ∀ y, towerArrow k u.length (P y) (hP y) ⟶ towerArrow k u.length (P (y + 1)) (hP (y + 1))}
    {lev : ℕ → ℕ} {len : ℕ}
    (hG : ∀ y < len, blockBottom (pushOffStrands i J side flip) T.layers j₀ ≤ lev y ∧
      lev y < blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2 ∧
      IsStageMove (2 * lev y) (P y) (P (y + 1)) (hP y) (hP (y + 1)) (G y))
    {R : List TowerStage} {hR : towerAfter u.length R = v.length}
    (eR : R = stateTower T.layers (cableBase mT) (grownMultiplicity T.layers mT ((M.path c).take n))
      (configPieces u T.layers (cableBase mT) (grownMultiplicity T.layers mT ((M.path c).take n))
        (turnbackWords u T.layers (cableBase mT)
          (grownMultiplicity T.layers mT ((M.path c).take n)) a))
      (M.levelShift fun e => -τT e + if e = c then δ else 0))
    {θ : (hK n).offArrow k above (F.stationShift M hi hJ τ c above δ) 0
      (F.stationGap M hi hJ τ above) hβ ⟶ towerArrow k u.length (P 0) (hP 0)}
    {θ' : (hK n).offArrow k above' (F.stationShift M hi hJ τ c above' δ) 0
      (F.stationGap M hi hJ τ above') hβ ⟶ towerArrow k u.length (P len) (hP len)}
    (hθ : F.IsOffCut M (hK n) hβ Js (F.stationFine M hi hJ τ c δ) θ)
    (hθ' : F.IsOffCut M (hK n) hβ Jt (F.stationFine M hi hJ τ c δ) θ')
    {C : towerArrow k u.length R hR ⟶ (hK n).offArrow k above
      (F.stationShift M hi hJ τ c above δ) gS (F.stationGap M hi hJ τ above)
      (IsOffSite.planar_nil (n₁ + n₂))}
    {C' : towerArrow k u.length R hR ⟶ (hK n).offArrow k above'
      (F.stationShift M hi hJ τ c above' δ) gS (F.stationGap M hi hJ τ above')
      (IsOffSite.planar_nil (n₁ + n₂))}
    (hCw : IsWindowIso (2 * j₀) 1 3 C) (hCw' : IsWindowIso (2 * j₀) 1 3 C') :
    IsOffSite.IsCarried θ θ' C C'
      (seqComp (X := fun y => towerArrow k u.length (P y) (hP y)) G len) (𝟙 _) := by
  obtain ⟨e₁, g₁⟩ := F.stationShift_eq M hi hJ hc₀ (τ := τ) above δ
  obtain ⟨e₂, g₂⟩ := F.stationShift_eq M hi hJ hc₀ (τ := τ) above' δ
  subst eR
  refine F.isCarried_offTurn M hci hcJ hcol hi (hK n) hβ hcaps hS hS' hJst
    (F.stationFine_zero M hi hJ (τ := τ) (c := c) δ).1 (fun y hy => ?_) ?_ hθ hθ' hCw hCw' hG
  · rw [e₁, e₂]
    rcases Nat.lt_or_gt_of_ne hy with g | g <;> simp [sideShift, g, g.not_gt]
  · rw [e₁, e₂, g₁, g₂]
    cases above <;> cases above' <;> simp [sideShift, sideGap] <;> ring

omit hcJ hc₀ in
include hci in
/-- The segments passed change in the block of a piece, and then in the band. -/
theorem station_change {x : ℕ} (hx : x < (M.path c).length) (b' t : ℕ) :
    ((b' < pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 (M.path c)[x].1 ∨
        blockBottom (pushOffStrands i J side flip) T.layers ((M.path c)[x].1 + 1) +
          (if (M.path c)[x].1 < j₀ then 0 else 2) ≤ b') →
      ((b', t) ∈ ((F.pushedMarking M hi hJ).path c).take
          (lanePieceStart M i J side flip j₀ d path c x) ↔
        (b', t) ∈ ((F.pushedMarking M hi hJ).path c).take
          (pieceEnd M i J side flip j₀ d path c x))) ∧
    ((b' < blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
        blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2 ≤ b') →
      ((b', t) ∈ ((F.pushedMarking M hi hJ).path c).take
          (pieceEnd M i J side flip j₀ d path c x) ↔
        (b', t) ∈ ((F.pushedMarking M hi hJ).path c).take
          (lanePieceStart M i J side flip j₀ d path c (x + 1)))) := by
  obtain ⟨h₀, h₁⟩ := F.isStationList_take M hi hJ hci hx.le
  obtain ⟨h₂, -⟩ := F.isStationList_take M hi hJ hci (show x + 1 ≤ (M.path c).length from hx)
  obtain ⟨σ, hσ, hc, -, -⟩ := M.exists_pathSegment c hx
  have chain : (b', t) ∈ path (M.path c)[x] 0 →
      pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 (M.path c)[x].1 ≤ b' ∧
        b' < blockBottom (pushOffStrands i J side flip) T.layers ((M.path c)[x].1 + 1) +
          (if (M.path c)[x].1 < j₀ then 0 else 2) := fun hm =>
    F.lanes.level _ σ 0 hσ (pushOff_offLane hci hc).1 _ hm
  rw [h₀, h₁ hx, h₂]
  constructor <;> intro hb' <;> constructor <;> rintro ⟨y, hy, ⟨h, ht⟩ | ⟨h, ht⟩⟩
  · exact ⟨y, hy, .inl ⟨by omega, ht⟩⟩
  · exact ⟨y, hy, .inr ⟨h, ht⟩⟩
  · refine ⟨y, hy, .inl ⟨?_, ht⟩⟩
    by_contra
    obtain rfl : y = x := by omega
    obtain ⟨g₁, g₂⟩ := chain ht
    omega
  · exact ⟨y, hy, .inr ⟨h, ht⟩⟩
  · exact ⟨y, hy, .inl ⟨h, ht⟩⟩
  · exact ⟨y, hy, .inr ⟨by omega, ht⟩⟩
  · exact ⟨y, hy, .inl ⟨h, ht⟩⟩
  · refine ⟨y, hy, .inr ⟨?_, ht⟩⟩
    by_contra
    obtain rfl : y = x := by omega
    obtain ⟨g, -⟩ := bridge_layers (l := 0) ht
    simp only at g
    omega

include hci hc₀ in
/-- **The stations of the way are states off the band.** -/
theorem isOffState_take (hpos : 0 < j₀) (hlt : j₀ < T.layers.length) {x : ℕ}
    (hx : x ≤ (M.path c).length) {above : Bool}
    (hside : ∀ h : x < (M.path c).length, 0 < x → above = decide (j₀ ≤ (M.path c)[x].1)) :
    IsOffState T T' i J side flip j₀ d path c above ((M.path c).take x)
        (((F.pushedMarking M hi hJ).path c).take
          (lanePieceStart M i J side flip j₀ d path c x)) ∧
      ∀ h : x < (M.path c).length,
        IsOffState T T' i J side flip j₀ d path c (decide (j₀ ≤ (M.path c)[x].1))
          ((M.path c).take (x + 1)) (((F.pushedMarking M hi hJ).path c).take
            (pieceEnd M i J side flip j₀ d path c x)) := by
  obtain ⟨h₀, h₁⟩ := F.isStationList_take M hi hJ hci hx
  have name : ∀ n, ∀ t ∈ ((F.pushedMarking M hi hJ).path c).take n,
      ∀ τ, segmentAt T'.layers t = some τ → τ.strand.1 = some c := fun n t ht τ hτ => by
    obtain ⟨τ', hτ', e⟩ :=
      ((F.pushedMarking M hi hJ).isCircuit c).1.2.2.1 t (List.mem_of_mem_take ht)
    rwa [Option.some.inj (hτ.symm.trans hτ')]
  exact ⟨F.isOffState_station M hci hc₀ hpos hlt h₀ (name _) ⟨le_rfl, by omega⟩ hside,
    fun h => F.isOffState_station M hci hc₀ hpos hlt (h₁ h) (name _) ⟨by omega, le_rfl⟩
      fun _ _ => rfl⟩

include hci hcJ hc₀ in
/-- **The shift at the mark at the stations** is that of the diagram. -/
theorem birthShift_stations {x : ℕ} (hx : x ≤ (M.path c).length) :
    (birthShift ((F.pushedMarking M hi hJ).path c).length
        (lanePieceStart M i J side flip j₀ d path c x) = birthShift (M.path c).length x ∧
      deathShift ((F.pushedMarking M hi hJ).path c).length
        (lanePieceStart M i J side flip j₀ d path c x) = deathShift (M.path c).length x) ∧
    (x < (M.path c).length →
      birthShift ((F.pushedMarking M hi hJ).path c).length
          (pieceEnd M i J side flip j₀ d path c x) = birthShift (M.path c).length (x + 1) ∧
        deathShift ((F.pushedMarking M hi hJ).path c).length
          (pieceEnd M i J side flip j₀ d path c x) = deathShift (M.path c).length (x + 1)) := by
  obtain ⟨-, -, -, hE, hB⟩ := F.stations_spec M hi hJ hci hcJ hc₀
  obtain ⟨b₁, b₂, b₃⟩ := hB x hx
  refine ⟨?_, fun h => ?_⟩
  · constructor <;> refine if_congr ?_ rfl rfl <;> omega
  · obtain ⟨e₁, e₂⟩ := hE x h
    have := F.chain_pos M hci h
    constructor <;> refine if_congr ?_ rfl rfl <;> omega

include hci hcJ hc₀ hcol hcaps ha hτ hgS in
/-- **A piece and the moves after it are carried**, forwards. -/
theorem exists_birthPass {x : ℕ} (hx : x < (M.path c).length) {q l₁ l₂ : ℕ}
    (hq : q = lanePieceStart M i J side flip j₀ d path c x)
    (hl₁ : q + l₁ = pieceEnd M i J side flip j₀ d path c x)
    (hl₂ : q + l₁ + l₂ = lanePieceStart M i J side flip j₀ d path c (x + 1))
    {δ δ' : ℤ} (hδ : δ = δ' ∨ x = 0 ∨ x + 1 = (M.path c).length)
    {S : ℕ → List TowerStage} {hS : ∀ y, towerAfter u.length (S y) = v.length}
    {G : ∀ y, towerArrow k u.length (S y) (hS y) ⟶ towerArrow k u.length (S (y + 1)) (hS (y + 1))}
    (hG : ∀ y < q + l₁ + l₂, IsStageMove
      (2 * (((F.pushedMarking M hi hJ).path c).getD y (0, 0)).1) (S y) (S (y + 1)) (hS y)
        (hS (y + 1)) (G y))
    (e₁ : S q = levelTower u T'.layers (cableBase m')
      (grownMultiplicity T'.layers m' (((F.pushedMarking M hi hJ).path c).take q)) a
      (F.stationFine M hi hJ τ c δ))
    (e₂ : S (q + l₁) = levelTower u T'.layers (cableBase m')
      (grownMultiplicity T'.layers m' (((F.pushedMarking M hi hJ).path c).take (q + l₁))) a
      (F.stationFine M hi hJ τ c δ'))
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
    {f : (hK x).stateArrow k (F.stationShift M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)) δ) ⟶
      (hK (x + 1)).stateArrow k (F.stationShift M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)) δ')}
    (hf : IsFreeLift (2 * (M.path c)[x].1) 3 f)
    {above : Bool} (hst : IsOffState T T' i J side flip j₀ d path c above
      ((M.path c).take (x + 1)) (((F.pushedMarking M hi hJ).path c).take (q + l₁ + l₂)))
    {θ : (hK (x + 1)).offArrow k above (F.stationShift M hi hJ τ c above δ') 0
      (F.stationGap M hi hJ τ above) hβ ⟶
        towerArrow k u.length (S (q + l₁ + l₂)) (hS (q + l₁ + l₂))}
    (hθ : F.IsOffCut M (hK (x + 1)) hβ (((F.pushedMarking M hi hJ).path c).take (q + l₁ + l₂))
      (F.stationFine M hi hJ τ c δ') θ)
    {C : towerArrow k u.length R' hR' ⟶ (hK (x + 1)).offArrow k above
      (F.stationShift M hi hJ τ c above δ') gS (F.stationGap M hi hJ τ above)
      (IsOffSite.planar_nil (n₁ + n₂))}
    (hC : IsWindowIso (2 * j₀) 1 3 C) :
    ∃ (θ₁ : (hK x).offArrow k (decide (j₀ ≤ (M.path c)[x].1))
          (F.stationShift M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)) δ) 0
          (F.stationGap M hi hJ τ (decide (j₀ ≤ (M.path c)[x].1))) hβ ⟶
        towerArrow k u.length (S q) (hS q))
      (C₁ : towerArrow k u.length R hR ⟶ (hK x).offArrow k (decide (j₀ ≤ (M.path c)[x].1))
        (F.stationShift M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)) δ) gS
        (F.stationGap M hi hJ τ (decide (j₀ ≤ (M.path c)[x].1)))
        (IsOffSite.planar_nil (n₁ + n₂))),
      IsOffState T T' i J side flip j₀ d path c (decide (j₀ ≤ (M.path c)[x].1))
          ((M.path c).take x) (((F.pushedMarking M hi hJ).path c).take q) ∧
        F.IsOffCut M (hK x) hβ (((F.pushedMarking M hi hJ).path c).take q)
          (F.stationFine M hi hJ τ c δ) θ₁ ∧
        IsWindowIso (2 * j₀) 1 3 C₁ ∧
        IsOffSite.IsCarried θ₁ θ C₁ C
          (seqComp (X := fun y => towerArrow k u.length (S (q + y)) (hS (q + y)))
              (fun y => G (q + y)) l₁ ≫
            seqComp (X := fun y => towerArrow k u.length (S (q + l₁ + y)) (hS (q + l₁ + y)))
              (fun y => G (q + l₁ + y)) l₂) fT := by
  obtain ⟨hsB, hsE⟩ := F.isOffState_take M hi hJ hci hc₀ (hK 0).pos (hK 0).lt hx.le
    (above := decide (j₀ ≤ (M.path c)[x].1)) fun _ _ => rfl
  have hsE := hsE hx
  rw [← hq] at hsB
  rw [← hl₁] at hsE
  obtain ⟨θ₁, C₁, hθ₁, hC₁⟩ := F.exists_offStation M hi hJ hci hcJ hc₀ hcol ha hK hβ hτ hgS
    _ hsB δ e₁ (hS q) eR hR (k := k)
  obtain ⟨θ₂, C₂, hθ₂, hC₂⟩ := F.exists_offStation M hi hJ hci hcJ hc₀ hcol ha hK hβ hτ hgS
    _ hsE δ' e₂ (hS _) eR' hR' (k := k)
  have lev₁ := fun y (hy : y < l₁) =>
    (F.level_piece M hi hJ hci hcJ (x := x) (p := q + y) hx (by omega)).1 (by omega)
  have lev₂ := fun y (hy : y < l₂) =>
    (F.level_piece M hi hJ hci hcJ (x := x) (p := q + l₁ + y) hx (by omega)).2 (by omega) (by omega)
  have g₁ := F.isCarried_pieceMoves M hi hJ hci hcJ hc₀ hcol ha hK hβ hx (.inl ⟨rfl, rfl⟩)
    hsB hsE (fun b t hbt => by rw [hl₁, hq]; exact (F.station_change M hi hJ hci hx b t).1 hbt)
    hδ (P := fun y => S (q + y)) (hP := fun y => hS (q + y)) (G := fun y => G (q + y))
    (fun y hy => ⟨(lev₁ y hy).1, (lev₁ y hy).2, hG (q + y) (by omega)⟩)
    eR eR' hfT hf hθ₁ hθ₂ hC₁ hC₂
  have g₂ := F.isCarried_turnMoves M hi hJ hci hcJ hc₀ hcol hK hβ hcaps hsE hst
    (fun b t hbt => by rw [hl₂, hl₁]; exact (F.station_change M hi hJ hci hx b t).2 hbt)
    (P := fun y => S (q + l₁ + y)) (hP := fun y => hS (q + l₁ + y))
    (G := fun y => G (q + l₁ + y))
    (fun y hy => ⟨(lev₂ y hy).1, (lev₂ y hy).2, hG (q + l₁ + y) (by omega)⟩)
    eR' hθ₂ hθ hC₂ hC
  exact ⟨θ₁, C₁, hsB, hθ₁, hC₁, (g₁.comp g₂).congr rfl (Category.comp_id _)⟩

include hci hcJ hc₀ hcol hcaps ha hτ hgS in
/-- **A piece and the moves before it are carried**, backwards. -/
theorem exists_deathPass {x : ℕ} (hx : x < (M.path c).length) {q l₁ l₂ : ℕ}
    (hq : q + lanePieceStart M i J side flip j₀ d path c (x + 1) =
      ((F.pushedMarking M hi hJ).path c).length)
    (hl₁ : q + l₁ + pieceEnd M i J side flip j₀ d path c x =
      ((F.pushedMarking M hi hJ).path c).length)
    (hl₂ : q + l₁ + l₂ + lanePieceStart M i J side flip j₀ d path c x =
      ((F.pushedMarking M hi hJ).path c).length)
    {δ δ' : ℤ} (hδ : δ' = δ ∨ x = 0 ∨ x + 1 = (M.path c).length)
    {S : ℕ → List TowerStage} {hS : ∀ y, towerAfter u.length (S y) = v.length}
    {G : ∀ y, towerArrow k u.length (S y) (hS y) ⟶ towerArrow k u.length (S (y + 1)) (hS (y + 1))}
    (hG : ∀ y < q + l₁ + l₂, IsStageMove
      (2 * (((F.pushedMarking M hi hJ).path c).getD
        (((F.pushedMarking M hi hJ).path c).length - 1 - y) (0, 0)).1) (S y) (S (y + 1)) (hS y)
        (hS (y + 1)) (G y))
    (e₁ : S q = levelTower u T'.layers (cableBase m')
      (grownMultiplicity T'.layers m' (((F.pushedMarking M hi hJ).path c).take
        (lanePieceStart M i J side flip j₀ d path c (x + 1)))) a
      (F.stationFine M hi hJ τ c δ'))
    (e₂ : S (q + l₁) = levelTower u T'.layers (cableBase m')
      (grownMultiplicity T'.layers m' (((F.pushedMarking M hi hJ).path c).take
        (pieceEnd M i J side flip j₀ d path c x))) a
      (F.stationFine M hi hJ τ c δ'))
    (e₃ : S (q + l₁ + l₂) = levelTower u T'.layers (cableBase m')
      (grownMultiplicity T'.layers m' (((F.pushedMarking M hi hJ).path c).take
        (lanePieceStart M i J side flip j₀ d path c x))) a
      (F.stationFine M hi hJ τ c δ))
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
    {fT : towerArrow k u.length R' hR' ⟶ towerArrow k u.length R hR}
    (hfT : IsFreeLift (2 * (M.path c)[x].1) 3 fT)
    {f : (hK (x + 1)).stateArrow k
          (F.stationShift M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)) δ') ⟶
      (hK x).stateArrow k (F.stationShift M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)) δ)}
    (hf : IsFreeLift (2 * (M.path c)[x].1) 3 f)
    {above₁ : Bool} (hs₁ : IsOffState T T' i J side flip j₀ d path c above₁
      ((M.path c).take (x + 1)) (((F.pushedMarking M hi hJ).path c).take
        (lanePieceStart M i J side flip j₀ d path c (x + 1))))
    {above : Bool} (hst : IsOffState T T' i J side flip j₀ d path c above
      ((M.path c).take x) (((F.pushedMarking M hi hJ).path c).take
        (lanePieceStart M i J side flip j₀ d path c x)))
    {θ : (hK x).offArrow k above (F.stationShift M hi hJ τ c above δ) 0
      (F.stationGap M hi hJ τ above) hβ ⟶
        towerArrow k u.length (S (q + l₁ + l₂)) (hS (q + l₁ + l₂))}
    (hθ : F.IsOffCut M (hK x) hβ (((F.pushedMarking M hi hJ).path c).take
      (lanePieceStart M i J side flip j₀ d path c x)) (F.stationFine M hi hJ τ c δ) θ)
    {C : towerArrow k u.length R hR ⟶ (hK x).offArrow k above
      (F.stationShift M hi hJ τ c above δ) gS (F.stationGap M hi hJ τ above)
      (IsOffSite.planar_nil (n₁ + n₂))}
    (hC : IsWindowIso (2 * j₀) 1 3 C) :
    ∃ (θ₁ : (hK (x + 1)).offArrow k above₁ (F.stationShift M hi hJ τ c above₁ δ') 0
          (F.stationGap M hi hJ τ above₁) hβ ⟶ towerArrow k u.length (S q) (hS q))
      (C₁ : towerArrow k u.length R' hR' ⟶ (hK (x + 1)).offArrow k above₁
        (F.stationShift M hi hJ τ c above₁ δ') gS (F.stationGap M hi hJ τ above₁)
        (IsOffSite.planar_nil (n₁ + n₂))),
      F.IsOffCut M (hK (x + 1)) hβ (((F.pushedMarking M hi hJ).path c).take
          (lanePieceStart M i J side flip j₀ d path c (x + 1)))
          (F.stationFine M hi hJ τ c δ') θ₁ ∧
        IsWindowIso (2 * j₀) 1 3 C₁ ∧
        IsOffSite.IsCarried θ₁ θ C₁ C
          (seqComp (X := fun y => towerArrow k u.length (S (q + y)) (hS (q + y)))
              (fun y => G (q + y)) l₁ ≫
            seqComp (X := fun y => towerArrow k u.length (S (q + l₁ + y)) (hS (q + l₁ + y)))
              (fun y => G (q + l₁ + y)) l₂) fT := by
  obtain ⟨hsB, hsE⟩ := F.isOffState_take M hi hJ hci hc₀ (hK 0).pos (hK 0).lt hx.le
    (above := decide (j₀ ≤ (M.path c)[x].1)) fun _ _ => rfl
  have hsE := hsE hx
  obtain ⟨θ₁, C₁, hθ₁, hC₁⟩ := F.exists_offStation M hi hJ hci hcJ hc₀ hcol ha hK hβ hτ hgS
    _ hs₁ δ' e₁ (hS q) eR' hR' (k := k)
  obtain ⟨θ₂, C₂, hθ₂, hC₂⟩ := F.exists_offStation M hi hJ hci hcJ hc₀ hcol ha hK hβ hτ hgS
    _ hsE δ' e₂ (hS _) eR' hR' (k := k)
  obtain ⟨θ₃, C₃, hθ₃, hC₃⟩ := F.exists_offStation M hi hJ hci hcJ hc₀ hcol ha hK hβ hτ hgS
    _ hsB δ e₃ (hS _) eR hR (k := k)
  set L := ((F.pushedMarking M hi hJ).path c).length
  have lev₁ := fun y (hy : y < l₁) => (F.level_piece M hi hJ hci hcJ (x := x)
    (p := L - 1 - (q + y)) hx (by omega)).2 (by omega) (by omega)
  have lev₂ := fun y (hy : y < l₂) => (F.level_piece M hi hJ hci hcJ (x := x)
    (p := L - 1 - (q + l₁ + y)) hx (by omega)).1 (by omega)
  have g₁ := F.isCarried_turnMoves M hi hJ hci hcJ hc₀ hcol hK hβ hcaps hs₁ hsE
    (fun b t hbt => ((F.station_change M hi hJ hci hx b t).2 hbt).symm)
    (P := fun y => S (q + y)) (hP := fun y => hS (q + y)) (G := fun y => G (q + y))
    (fun y hy => ⟨(lev₁ y hy).1, (lev₁ y hy).2, hG (q + y) (by omega)⟩)
    eR' hθ₁ hθ₂ hC₁ hC₂
  have g₂ := F.isCarried_pieceMoves M hi hJ hci hcJ hc₀ hcol ha hK hβ hx (.inr ⟨rfl, rfl⟩)
    hsE hsB (fun b t hbt => ((F.station_change M hi hJ hci hx b t).1 hbt).symm)
    hδ (P := fun y => S (q + l₁ + y)) (hP := fun y => hS (q + l₁ + y))
    (G := fun y => G (q + l₁ + y))
    (fun y hy => ⟨(lev₂ y hy).1, (lev₂ y hy).2, hG (q + l₁ + y) (by omega)⟩)
    eR' eR hfT hf hθ₂ hθ₃ hC₂ hC₃
  have g₃ := F.isCarried_turnMoves M hi hJ hci hcJ hc₀ hcol hK hβ hcaps hsB hst
    (fun _ _ _ => Iff.rfl) (P := fun _ => S (q + l₁ + l₂)) (hP := fun _ => hS (q + l₁ + l₂))
    (G := fun _ => 𝟙 _) (lev := fun _ => 0) (len := 0)
    (fun y hy => absurd hy (Nat.not_lt_zero _)) eR hθ₃ hθ hC₃ hC
  exact ⟨θ₁, C₁, hθ₁, hC₁, ((g₁.comp g₂).comp g₃).congr (by simp [seqComp]) (by simp)⟩

end Stations

/-- The shift of a birth changes at the ends alone. -/
theorem birthShift_step (L x : ℕ) :
    birthShift L x = birthShift L (x + 1) ∨ x = 0 ∨ x + 1 = L := by
  by_cases g₀ : x = 0
  · exact .inr (.inl g₀)
  by_cases g₁ : x + 1 = L
  · exact .inr (.inr g₁)
  refine .inl (if_congr ?_ rfl rfl)
  omega

/-- The shift of a death changes at the ends alone. -/
theorem deathShift_step (L x : ℕ) :
    deathShift L (x + 1) = deathShift L x ∨ x = 0 ∨ x + 1 = L := by
  by_cases g₀ : x = 0
  · exact .inr (.inl g₀)
  by_cases g₁ : x + 1 = L
  · exact .inr (.inr g₁)
  refine .inl (if_congr ?_ rfl rfl)
  omega

end BandFrame

end FoamCat

end
