/-
Carried moves between the stations of a component marked at the band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.MarkedWay

/-!
# Moves from a mark at the band

Between the stations of the way of a component marked at the band the moves of a piece are carried
by the move of the diagram at its segment, seen from the marking with the mark on the side of the
piece.  Where the way crosses the band the moves of the bridge and the change of marking are
carried by none.

## Main results

* `FoamCat.IsOffSite.IsCarried.smul_moves`: carried moves times scalars.
* `FoamCat.BandFrame.exists_markedStation`: **a station**.
* `FoamCat.BandFrame.isCarried_markedPiece`: **the moves of a piece**.
* `FoamCat.BandFrame.isCarried_markedFlip`, `FoamCat.BandFrame.isCarried_markedFlipFour`:
  **flips at the band**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

namespace IsOffSite.IsCarried

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {k : Type} [Field k]
  {base base' : Option (Fin r) → ℕ} {j P₀ n₁ n₂ : ℕ} {ν ν' : ℕ × ℕ → ℕ}
  {W W' : ℕ × ℕ → List PlanarPiece} {h : IsOffSite u T.layers base j P₀ n₁ n₂ ν W}
  {h' : IsOffSite u T.layers base' j P₀ n₁ n₂ ν' W'} {above above' : Bool}
  {q q' : ℕ → ℤ} {g g₀ g₀' gS : ℤ} {β : List PlanarPiece}
  {hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β}
  {X X' R R' : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩}
  {θ : h.offArrow k above q g g₀ hβ ⟶ X} {θ' : h'.offArrow k above' q' g g₀' hβ ⟶ X'}
  {C : R ⟶ h.offArrow k above q gS g₀ (planar_nil (n₁ + n₂))}
  {C' : R' ⟶ h'.offArrow k above' q' gS g₀' (planar_nil (n₁ + n₂))}
  {F F' : X ⟶ X'} {f : R ⟶ R'}

/-- A multiple of carried moves is carried. -/
theorem smul_moves (h₁ : IsCarried θ θ' C C' F f) {x : k} (eF : F' = x • F) :
    IsCarried θ θ' C C' F' f := by
  obtain ⟨φ, hφ, e, c, ec⟩ := h₁
  exact ⟨φ, hφ, e, x * c, by rw [eF, Linear.comp_smul, ec, smul_smul]⟩

/-- Moves that are carried moves up to a unit are carried. -/
theorem of_eqUpToUnit (h₁ : IsCarried θ θ' C C' F f) (eF : EqUpToUnit k F' F) :
    IsCarried θ θ' C C' F' f :=
  h₁.smul_moves eF.choose_spec

end IsOffSite.IsCarried

namespace BandFrame

variable {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ e, J = some e → M.point e = (j₀, posZ))
  {c : Fin r} (hci : c ≠ i) (hcJ : some c ≠ J) (hc₁ : (M.point c).1 = j₀)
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
/-- **A station exists**, seen from a marking with the mark of `c` on its side. -/
theorem exists_markedStation {N : TangleMarking T'} {above : Bool}
    (hN : F.IsMarkedBeside M hi hJ c N above) {n : ℕ} {Jc : List (ℕ × ℕ)}
    (hS : IsOffState T T' i J side flip j₀ d path c above ((M.path c).take n) Jc) (δ : ℤ)
    {P : List TowerStage}
    (eP : P = levelTower u T'.layers (cableBase m') (grownMultiplicity T'.layers m' Jc) a
      (F.markedFine N τ c δ))
    (hP : towerAfter u.length P = v.length) {R : List TowerStage}
    (eR : R = stateTower T.layers (cableBase mT) (grownMultiplicity T.layers mT ((M.path c).take n))
      (configPieces u T.layers (cableBase mT) (grownMultiplicity T.layers mT ((M.path c).take n))
        (turnbackWords u T.layers (cableBase mT)
          (grownMultiplicity T.layers mT ((M.path c).take n)) a))
      (M.levelShift fun e => -τT e + if e = c then δ else 0))
    (hR : towerAfter u.length R = v.length) :
    ∃ (θ : (hK n).offArrow k above (F.markedShift M hi hJ τ c above δ) 0
          (F.markedGap M hi hJ τ c above) hβ ⟶ towerArrow k u.length P hP)
      (C : towerArrow k u.length R hR ⟶ (hK n).offArrow k above
          (F.markedShift M hi hJ τ c above δ) gS (F.markedGap M hi hJ τ c above)
          (IsOffSite.planar_nil (n₁ + n₂))),
      F.IsOffCut M (hK n) hβ Jc (F.markedFine N τ c δ) θ ∧ IsWindowIso (2 * j₀) 1 3 C := by
  obtain ⟨e₁, e₂⟩ := F.markedShift_eq M hi hJ (δ := δ) (τ := τ) hc₁ hN
  obtain ⟨hB, hin⟩ := F.markedFine_zero M hi hJ (δ := δ) (τ := τ) hN
  obtain ⟨θ, -, hθ⟩ := F.exists_isOffCut hS hci hcJ hcol ha M hi (hK n) hβ hB hin e₁ e₂ eP hP
    (k := k)
  subst eR
  obtain ⟨C, hC⟩ := (hK n).exists_straightCut (k := k) above (w := gS)
    (L := M.levelShift fun e => -τT e + if e = c then δ else 0)
    (q := F.markedShift M hi hJ τ c above δ) (g₀ := F.markedGap M hi hJ τ c above)
    (fun l hl => by
      simp only [markedShift, markedTuple]
      rw [levelShift_update M hi, M.levelShift_add, M.levelShift_add, hτ l hl, if_neg hl,
        sub_zero])
    (by
      simp only [markedShift, markedTuple]
      rw [levelShift_update M hi, M.levelShift_add, M.levelShift_add, if_pos rfl, if_pos hc₁,
        ← hgS]
      ring)
  exact ⟨θ, C, hθ, hC⟩

include hci hcJ hc₁ hcol ha in
/-- **The moves of a piece are carried** by the move at its segment, in either direction. -/
theorem isCarried_markedPiece {x : ℕ} (hx : x < (M.path c).length) {ns nt : ℕ}
    (hnm : ns = x ∧ nt = x + 1 ∨ ns = x + 1 ∧ nt = x) {N : TangleMarking T'}
    (hN : F.IsMarkedBeside M hi hJ c N (decide (j₀ ≤ (M.path c)[x].1)))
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
    {f : (hK ns).stateArrow k (F.markedShift M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)) δ) ⟶
      (hK nt).stateArrow k (F.markedShift M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)) δ')}
    (hf : IsFreeLift (2 * (M.path c)[x].1) 3 f)
    {θ : (hK ns).offArrow k (decide (j₀ ≤ (M.path c)[x].1))
        (F.markedShift M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)) δ) 0
        (F.markedGap M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1))) hβ ⟶
      towerArrow k u.length (P 0) (hP 0)}
    {θ' : (hK nt).offArrow k (decide (j₀ ≤ (M.path c)[x].1))
        (F.markedShift M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)) δ') 0
        (F.markedGap M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1))) hβ ⟶
      towerArrow k u.length (P len) (hP len)}
    (hθ : F.IsOffCut M (hK ns) hβ Js (F.markedFine N τ c δ) θ)
    (hθ' : F.IsOffCut M (hK nt) hβ Jt (F.markedFine N τ c δ') θ')
    {C : towerArrow k u.length R hR ⟶ (hK ns).offArrow k (decide (j₀ ≤ (M.path c)[x].1))
      (F.markedShift M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)) δ) gS
      (F.markedGap M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)))
      (IsOffSite.planar_nil (n₁ + n₂))}
    {C' : towerArrow k u.length R' hR' ⟶ (hK nt).offArrow k (decide (j₀ ≤ (M.path c)[x].1))
      (F.markedShift M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)) δ') gS
      (F.markedGap M hi hJ τ c (decide (j₀ ≤ (M.path c)[x].1)))
      (IsOffSite.planar_nil (n₁ + n₂))}
    (hCw : IsWindowIso (2 * j₀) 1 3 C) (hCw' : IsWindowIso (2 * j₀) 1 3 C') :
    IsOffSite.IsCarried θ θ' C C'
      (seqComp (X := fun y => towerArrow k u.length (P y) (hP y)) G len) fT := by
  obtain ⟨σ, hσ, -, et, eh⟩ := M.exists_pathSegment c hx
  obtain ⟨L₀, hl, -⟩ := segmentAt_eq_some.1 hσ
  have hl' := (List.getElem?_eq_some_iff.1 hl).1
  have hν : ∀ y t, y ≠ (M.path c)[x].1 →
      ((y, t) ∈ (M.path c).take ns ↔ (y, t) ∈ (M.path c).take nt) := fun y t hy => by
    have key : (y, t) ∈ (M.path c).take (x + 1) ↔ (y, t) ∈ (M.path c).take x := by
      rw [List.take_succ_eq_append_getElem hx, List.mem_append, List.mem_singleton]
      exact or_iff_left fun e => hy (congrArg Prod.fst e)
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [key.symm, key]
  have hpos := (hK 0).pos
  have hlt := (hK 0).lt
  have hD := isDoubling_pushOffStrands i J side flip
  have hB₀ := blockBottom_lt hD T.layers hpos hlt.le
  have hBL := blockBottom_lt hD T.layers hlt le_rfl
  -- at the first and the last piece the mark is at the end of the block
  have hend : x = 0 ∨ x + 1 = (M.path c).length →
      blockBottom (pushOffStrands i J side flip) T.layers j₀ +
          (bif decide (j₀ ≤ (M.path c)[x].1) then 2 else 0) =
        if (M.path c)[x].1 < j₀ then blockBottom (pushOffStrands i J side flip) T.layers
            ((M.path c)[x].1 + 1)
        else pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 (M.path c)[x].1 :=
    fun h => by
    obtain ⟨⟨b₁, -, hb₁⟩, b₂, -, hb₂⟩ := endStrand_level T.isPath hσ
    have hs : (M.path c)[x].1 = j₀ ∨ (M.path c)[x].1 + 1 = j₀ := by
      rcases h with rfl | h
      · rw [et, M.pathPoint_zero, hc₁] at hb₁
        split_ifs at hb₁ <;> omega
      · rw [eh, h, M.pathPoint_length, M.pathPoint_zero, hc₁] at hb₂
        split_ifs at hb₂ <;> omega
    rcases hs with e | e
    · simp [e, pushedBottom]
    · simp [show (M.path c)[x].1 < j₀ by omega, show ¬ j₀ ≤ (M.path c)[x].1 by omega, e]
  have hmark : ∀ {y : ℕ}, (y ≠ pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2
        (M.path c)[x].1 ∧
      y ≠ blockBottom (pushOffStrands i J side flip) T.layers ((M.path c)[x].1 + 1) +
        (if (M.path c)[x].1 < j₀ then 0 else 2)) →
      δ = δ' ∨ blockBottom (pushOffStrands i J side flip) T.layers j₀ +
        (bif decide (j₀ ≤ (M.path c)[x].1) then 2 else 0) ≠ y := fun ⟨h₁, h₂⟩ => by
    rcases hδ with h | h
    · exact .inl h
    · refine .inr fun e => ?_
      rw [hend h] at e
      split_ifs at e h₂ with g
      · exact h₂ (by omega)
      · exact h₁ e.symm
  subst eR eR'
  refine F.isCarried_offStep M hci hcJ hcol hi (hK ns) (hK nt) hβ ha hl' hS hS' hν hJst
    (fun y h₁ h₂ => F.markedFine_congr M hi hJ hN (hmark ⟨h₁, h₂⟩))
    ⟨F.markedFine_congr M hi hJ hN (.inr ?_), F.markedFine_congr M hi hJ hN (.inr ?_)⟩
    (F.markedFine_zero M hi hJ hN).1 hθ hθ' hf hfT hCw hCw' hG
  · simp only [blockBottom, List.take_zero, List.flatMap_nil, List.length_nil] at hB₀ ⊢
    omega
  · cases decide (j₀ ≤ (M.path c)[x].1) <;> simp <;> omega

variable (hcaps : IsCapsCups (n₁ + n₂) (offBand m' J M i (min posZ posW)))

include hci hcJ hcol hcaps in
/-- **A flip at the band is carried** by none: the states may be seen from markings with the mark
of `c` on either side, the shifts those of the sides. -/
theorem isCarried_markedFlip {above above' : Bool} {N N' : TangleMarking T'} {sN sN' : Bool}
    (hN : F.IsMarkedBeside M hi hJ c N sN) (hN' : F.IsMarkedBeside M hi hJ c N' sN') {n : ℕ}
    {Js Jt : List (ℕ × ℕ)}
    (hS : IsOffState T T' i J side flip j₀ d path c above ((M.path c).take n) Js)
    (hS' : IsOffState T T' i J side flip j₀ d path c above' ((M.path c).take n) Jt)
    (hJst : ∀ b t, (b < blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
        blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2 ≤ b) →
      ((b, t) ∈ Js ↔ (b, t) ∈ Jt))
    {δ : ℤ} {q q' : ℕ → ℤ} {g₀ g₀' : ℤ}
    (eq : q = sideShift (pushOffStrands i J side flip) T.layers j₀ above (F.markedFine N τ c δ))
    (eg : g₀ = sideGap (pushOffStrands i J side flip) T.layers j₀ above (F.markedFine N τ c δ))
    (eq' : q' = sideShift (pushOffStrands i J side flip) T.layers j₀ above'
      (F.markedFine N' τ c δ))
    (eg' : g₀' = sideGap (pushOffStrands i J side flip) T.layers j₀ above'
      (F.markedFine N' τ c δ))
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
    {θ : (hK n).offArrow k above q 0 g₀ hβ ⟶ towerArrow k u.length (P 0) (hP 0)}
    {θ' : (hK n).offArrow k above' q' 0 g₀' hβ ⟶ towerArrow k u.length (P len) (hP len)}
    (hθ : F.IsOffCut M (hK n) hβ Js (F.markedFine N τ c δ) θ)
    (hθ' : F.IsOffCut M (hK n) hβ Jt (F.markedFine N' τ c δ) θ')
    {C : towerArrow k u.length R hR ⟶ (hK n).offArrow k above q gS g₀
      (IsOffSite.planar_nil (n₁ + n₂))}
    {C' : towerArrow k u.length R hR ⟶ (hK n).offArrow k above' q' gS g₀'
      (IsOffSite.planar_nil (n₁ + n₂))}
    (hCw : IsWindowIso (2 * j₀) 1 3 C) (hCw' : IsWindowIso (2 * j₀) 1 3 C') :
    IsOffSite.IsCarried θ θ' C C'
      (seqComp (X := fun y => towerArrow k u.length (P y) (hP y)) G len) (𝟙 _) := by
  subst eR eq eg eq' eg'
  refine F.isCarried_offFlip M hci hcJ hcol hi (hK n) hβ hcaps hS hS' hJst
    (F.markedFine_zero M hi hJ hN).1 (F.markedFine_zero M hi hJ hN').1
    (fun y hy => F.markedFine_side M hi hJ hN hN' hy) (fun y hy => ?_) ?_ hθ hθ' hCw hCw' hG
  · have hD := isDoubling_pushOffStrands i J side flip
    rcases Nat.lt_or_gt_of_ne hy with g | g
    · have := blockBottom_lt hD T.layers g (hK n).lt.le
      simp only [sideShift, g, if_true]
      exact F.markedFine_side M hi hJ hN hN' (.inl this)
    · simp only [sideShift, g, if_true, g.not_gt, if_false]
      refine F.markedFine_side M hi hJ hN hN' (.inr ?_)
      by_cases gT : y ≤ T.layers.length
      · have := blockBottom_lt hD T.layers g gT
        omega
      · have := blockBottom_lt hD T.layers (hK n).lt le_rfl
        rw [show blockBottom (pushOffStrands i J side flip) T.layers y =
          blockBottom (pushOffStrands i J side flip) T.layers T.layers.length by
            simp [blockBottom, List.take_of_length_le (show T.layers.length ≤ y by omega)]]
        omega
  · simp only [sideShift, sideGap, lt_irrefl, if_false, F.markedFine_apply M hi hJ hN,
      F.markedFine_apply M hi hJ hN']
    cases above <;> cases above' <;> cases sN <;> cases sN' <;> simp <;> ring

include hci hcJ hcol hcaps in
/-- **Four moves at the band are carried** by none. -/
theorem isCarried_markedFlipFour {above above' : Bool} {N N' : TangleMarking T'} {sN sN' : Bool}
    (hN : F.IsMarkedBeside M hi hJ c N sN) (hN' : F.IsMarkedBeside M hi hJ c N' sN') {n : ℕ}
    {Js Jt : List (ℕ × ℕ)}
    (hS : IsOffState T T' i J side flip j₀ d path c above ((M.path c).take n) Js)
    (hS' : IsOffState T T' i J side flip j₀ d path c above' ((M.path c).take n) Jt)
    (hJst : ∀ b t, (b < blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
        blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2 ≤ b) →
      ((b, t) ∈ Js ↔ (b, t) ∈ Jt))
    {δ : ℤ} {q q' : ℕ → ℤ} {g₀ g₀' : ℤ}
    (eq : q = sideShift (pushOffStrands i J side flip) T.layers j₀ above (F.markedFine N τ c δ))
    (eg : g₀ = sideGap (pushOffStrands i J side flip) T.layers j₀ above (F.markedFine N τ c δ))
    (eq' : q' = sideShift (pushOffStrands i J side flip) T.layers j₀ above'
      (F.markedFine N' τ c δ))
    (eg' : g₀' = sideGap (pushOffStrands i J side flip) T.layers j₀ above'
      (F.markedFine N' τ c δ))
    {P₀ P₁ P₂ P₃ P₄ : List TowerStage} {h₀ : towerAfter u.length P₀ = v.length}
    {h₁ : towerAfter u.length P₁ = v.length} {h₂ : towerAfter u.length P₂ = v.length}
    {h₃ : towerAfter u.length P₃ = v.length} {h₄ : towerAfter u.length P₄ = v.length}
    {l₁ l₂ l₃ l₄ : ℕ}
    (hl : ∀ l ∈ [l₁, l₂, l₃, l₄], blockBottom (pushOffStrands i J side flip) T.layers j₀ ≤ l ∧
      l < blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2)
    {g₁ : towerArrow k u.length P₀ h₀ ⟶ towerArrow k u.length P₁ h₁}
    (hg₁ : IsStageMove (2 * l₁) P₀ P₁ h₀ h₁ g₁)
    {g₂ : towerArrow k u.length P₁ h₁ ⟶ towerArrow k u.length P₂ h₂}
    (hg₂ : IsStageMove (2 * l₂) P₁ P₂ h₁ h₂ g₂)
    {g₃ : towerArrow k u.length P₂ h₂ ⟶ towerArrow k u.length P₃ h₃}
    (hg₃ : IsStageMove (2 * l₃) P₂ P₃ h₂ h₃ g₃)
    {g₄ : towerArrow k u.length P₃ h₃ ⟶ towerArrow k u.length P₄ h₄}
    (hg₄ : IsStageMove (2 * l₄) P₃ P₄ h₃ h₄ g₄)
    {R : List TowerStage} {hR : towerAfter u.length R = v.length}
    (eR : R = stateTower T.layers (cableBase mT) (grownMultiplicity T.layers mT ((M.path c).take n))
      (configPieces u T.layers (cableBase mT) (grownMultiplicity T.layers mT ((M.path c).take n))
        (turnbackWords u T.layers (cableBase mT)
          (grownMultiplicity T.layers mT ((M.path c).take n)) a))
      (M.levelShift fun e => -τT e + if e = c then δ else 0))
    {θ : (hK n).offArrow k above q 0 g₀ hβ ⟶ towerArrow k u.length P₀ h₀}
    {θ' : (hK n).offArrow k above' q' 0 g₀' hβ ⟶ towerArrow k u.length P₄ h₄}
    (hθ : F.IsOffCut M (hK n) hβ Js (F.markedFine N τ c δ) θ)
    (hθ' : F.IsOffCut M (hK n) hβ Jt (F.markedFine N' τ c δ) θ')
    {C : towerArrow k u.length R hR ⟶ (hK n).offArrow k above q gS g₀
      (IsOffSite.planar_nil (n₁ + n₂))}
    {C' : towerArrow k u.length R hR ⟶ (hK n).offArrow k above' q' gS g₀'
      (IsOffSite.planar_nil (n₁ + n₂))}
    (hCw : IsWindowIso (2 * j₀) 1 3 C) (hCw' : IsWindowIso (2 * j₀) 1 3 C') :
    IsOffSite.IsCarried θ θ' C C' (g₁ ≫ g₂ ≫ g₃ ≫ g₄) (𝟙 _) := by
  let P : ℕ → List TowerStage := fun
    | 0 => P₀
    | 1 => P₁
    | 2 => P₂
    | 3 => P₃
    | _ + 4 => P₄
  have hP : ∀ y, towerAfter u.length (P y) = v.length := fun
    | 0 => h₀
    | 1 => h₁
    | 2 => h₂
    | 3 => h₃
    | _ + 4 => h₄
  let G : ∀ y, towerArrow k u.length (P y) (hP y) ⟶
      towerArrow k u.length (P (y + 1)) (hP (y + 1)) := fun
    | 0 => g₁
    | 1 => g₂
    | 2 => g₃
    | 3 => g₄
    | _ + 4 => 𝟙 _
  have key := F.isCarried_markedFlip M hi hJ hci hcJ hcol hK hβ hcaps hN hN' hS hS' hJst
    eq eg eq' eg' (P := P) (hP := hP) (G := G) (len := 4)
    (lev := fun y => [l₁, l₂, l₃, l₄].getD y 0)
    (fun y hy => by
      have hb := hl ([l₁, l₂, l₃, l₄].getD y 0) (by
        rcases y with _ | _ | _ | _ | y <;> simp; omega)
      rcases y with _ | _ | _ | _ | y
      exacts [⟨hb.1, hb.2, hg₁⟩, ⟨hb.1, hb.2, hg₂⟩, ⟨hb.1, hb.2, hg₃⟩, ⟨hb.1, hb.2, hg₄⟩,
        absurd hy (by omega)])
    eR hθ hθ' hCw hCw'
  simpa [seqComp, G] using key

end BandFrame

end FoamCat

end
