/-
The states of a band sum while the slid component runs along the parallel of the other one.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ForeignStates
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.CarriedBundles
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandBlock

/-!
# States on the detour of a band sum

An annulus of the slid component that has passed the component and a turn of the band travels on
through the detour, along the parallel of `i`.  Its states are states of the diagram in which `i`
carries a turnback on its way while the cup of the slid component waits at the band.

## Main definitions

* `FoamCat.TangleMarking.detourBand`: the band, two more caps or two more cups.

## Main results

* `FoamCat.BandFrame.isForeignSite`: the setting.
* `FoamCat.BandFrame.lowerBundles_detour`, `FoamCat.BandFrame.upperBundles_detour`: **the
  junctions are those beside the waiting cup**.
* `FoamCat.BandFrame.isStageBlock_detour`: **the band**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- The band at `i` with the turn of `c` gone into the junction beside it. -/
def TangleMarking.detourBand {T : FramedTangle r u v} (M : TangleMarking T) (m : Fin r → ℕ)
    (i c : Fin r) (P₀ : ℕ) : List PlanarPiece :=
  (nestedCaps (m c + if M.runsUp (M.point c) then 2 else 0) ++
      nestedCups (m c + if M.runsUp (M.point c) then 0 else 2)).map
    (PlanarPiece.move (M.bandStart i P₀ (m i) (m c) (m c)))

/-- The push-off that runs with `i` is a slid doubling. -/
theorem isSlidDoubling_pushOffStrands {i c : Fin r} (hne : c ≠ i) (side : Bool) :
    IsSlidDoubling (pushOffStrands i (some c) side false) i c side false :=
  ⟨hne, fun y hy => by simp [pushOffStrands, hy], fun ⟨n, b⟩ hy => by
    obtain rfl : n = some i := hy
    cases side <;> cases b <;> simp [pushOffStrands]⟩

/-- Two more parallels on a component leave parities. -/
theorem odd_cableBase_addTwo (m : Fin r → ℕ) (c : Fin r) (x : Option (Fin r)) :
    Odd (cableBase (addTwo m c) x) ↔ Odd (cableBase m x) := by
  rcases x with _ | l
  · rfl
  · rcases eq_or_ne l c with rfl | h
    · show Odd (Function.update m l (m l + 2) l) ↔ Odd (m l)
      rw [Function.update_self, Nat.odd_iff, Nat.odd_iff, Nat.add_mod_right]
    · simp [cableBase, addTwo, h]

/-- The towers of states see only the parities of the colours off the segments. -/
theorem stateTower_congr_base {ls : List (TangleLayer r)} {base base' : Option (Fin r) → ℕ}
    (h : ∀ x, Odd (base x) ↔ Odd (base' x)) (μ : ℕ × ℕ → ℕ)
    (P : ℕ → List (ℕ × List PlanarPiece)) (q : ℕ → ℤ) :
    stateTower ls base μ P q = stateTower ls base' μ P q := by
  refine List.flatMap_congr fun l _ => ?_
  simp only [stateLevel, stateStage, junctionBalance, oddCrossings_congr h]

/-- The multiplicities at a level see only the colour of the open ends. -/
theorem multiplicities_congr_base {T : FramedTangle r u v} {base base' : Option (Fin r) → ℕ}
    (h : base none = base' none) (ν : ℕ × ℕ → ℕ) (l : ℕ) :
    belowMultiplicities u T.layers base ν l = belowMultiplicities u T.layers base' ν l ∧
      (l ≤ T.layers.length →
        aboveMultiplicities u T.layers base ν l = aboveMultiplicities u T.layers base' ν l) := by
  constructor
  · rcases l with _ | l
    · simp [belowMultiplicities, levelWord, h]
    · rfl
  · intro hl
    rcases hl.lt_or_eq with hl | rfl
    · simp [aboveMultiplicities, List.getElem?_eq_getElem hl]
    · simp [aboveMultiplicities, (levelWord_eq T.isPath).2, h]

namespace BandFrame

variable {T T' : FramedTangle r u v} {i c : Fin r} {side : Bool} {j₀ d : ℕ}
  {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r} {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i (some c) side false j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW)) (hc : M.point c = (j₀, posZ))
  {m m' : Fin r → ℕ}

include F hi hc

/-- **The slid component waits with its cup** beside the turn of `i`. -/
theorem isForeignSite {a a' : ℕ} (ha : a ≤ m c) (ha' : a' ≤ m i) :
    M.IsForeignSite m i c a' a (min posZ posW) := by
  have hne : c ≠ i := fun e => F.slid_ne (by rw [e])
  have h := F.isBandSite M hi (m := addTwo m c) (a := a')
    (by simpa [addTwo, Ne.symm hne] using ha')
  have hadj := F.positions
  refine ⟨h, ⟨ha, by rw [hc]; simpa [hi] using h.pos, by rw [hc]; simpa [hi] using h.lt,
    ?_, ?_, ?_⟩,
    by rw [hi, hc], hne, ?_⟩
  · simpa [hc, hi] using h.inRange
  · rw [hc]
    dsimp only
    omega
  · intro P y hP hPne hy
    rw [hc] at hPne hy
    obtain rfl : P = posW := by dsimp only at hPne; omega
    rw [← Option.some.inj (F.w_at.symm.trans hy), F.w_eq]
    exact fun e => hne (Option.some.inj e).symm
  · have := F.flip_eq
    simp [TangleMarking.runsUp, hi, hc, F.z_at, F.w_at]
    cases hz : z.2 <;> cases hw : w.2 <;> simp [hz, hw] at this ⊢

/-- **The parallels beside the middle stage**: two more at the points passed, at the band on one
side. -/
theorem getElem?_foreignMid {y : ℕ} {e : Bool} (hst : IsPassState (M.path i).length y e) {P : ℕ}
    {Y : TangleStrand r} (hY : (levelWord u T.layers j₀)[P]? = some Y) (up : Bool) :
    (bif up then M.foreignHigh m i c y e else M.foreignLow m i c y e)[P]? = some (cableBase m Y.1 +
      if (Y.1 = some c ∨ Y.1 = some i) ∧ (if P = posZ ∨ P = posW then (z.2 != up) = true
        else Y.1 = some c ∨ (j₀, P) ∈ (List.range' 1 ((if e then y + 1 else y) - 1)).map
          (M.pathPoint i)) then 2 else 0) := by
  have hne : c ≠ i := fun e => F.slid_ne (by rw [e])
  have h := F.isBandSite M hi (m := addTwo m c) (a := 0) (Nat.zero_le _)
  have hzc := F.z_eq
  have hwi := F.w_eq
  have hzw : w.2 = !z.2 := by
    have := F.flip_eq
    cases hz : z.2 <;> cases hw : w.2 <;> simp [hz, hw] at this ⊢
  have hpq : posZ ≠ posW := by have := F.positions; omega
  have hz' : M.runsUp (j₀, posZ) = z.2 := by simp [TangleMarking.runsUp, F.z_at]
  have add : ∀ n : Option (Fin r), cableBase (addTwo m c) n =
      cableBase m n + if n = some c then 2 else 0 := by
    rintro (_ | l)
    · simp [cableBase]
    · rcases eq_or_ne l c with rfl | hl <;> simp [cableBase, addTwo, *]
  have site : ∀ Q, (Q = posZ ∨ Q = posW) → ∀ n,
      M.midMultiplicity (addTwo m c) i y e (j₀, Q) n =
        cableBase (addTwo m c) n := by
    intro Q hQ n
    have hadj := F.positions
    have := h.midMultiplicity_site hst (P := Q) (by omega) n
    rwa [hi] at this
  have hlen : P < (levelWord u T.layers j₀).length := (List.getElem?_eq_some_iff.1 hY).1
  rcases eq_or_ne P posZ with rfl | hPz
  · obtain rfl : z = Y := Option.some.inj (F.z_at.symm.trans hY)
    have := site P (.inl rfl) (some c)
    rw [add] at this
    simp [cableBase] at this
    have hget := (List.getElem?_eq_some_iff.1 hY).2
    cases up <;> cases hz : z.2 <;>
      simp [TangleMarking.foreignLow, TangleMarking.foreignHigh, TangleMarking.midBelow,
        TangleMarking.midAbove, hz', hz, hi, hc, hpq, hget, this, hlen, hzc, cableBase]
  rcases eq_or_ne P posW with rfl | hPw
  · obtain rfl : w = Y := Option.some.inj (F.w_at.symm.trans hY)
    have := site P (.inr rfl) (some i)
    have hget := (List.getElem?_eq_some_iff.1 hY).2
    rw [add] at this
    simp [cableBase, Ne.symm hne] at this
    cases up <;> cases hz : z.2 <;>
      simp [TangleMarking.foreignLow, TangleMarking.foreignHigh, TangleMarking.midBelow,
        TangleMarking.midAbove, hz', hz, hi, hc, Ne.symm hPz, hlen, hget, this, hzw, hwi, cableBase,
        Ne.symm hne]
  have hiff : Y.1 = some c ∧ (j₀, P) ∈ (List.range' 1 ((if e then y + 1 else y) - 1)).map
      (M.pathPoint i) → False := by
    rintro ⟨hYc, hQ⟩
    obtain ⟨q, -, hq⟩ := List.mem_map.1 hQ
    obtain ⟨τ, hτ, hτi, ht, -⟩ := M.exists_pathSegment i (Nat.mod_lt q
      (show 0 < (M.path i).length by have := M.one_lt_length_path i; omega))
    rw [TangleMarking.pathPoint_mod, hq] at ht
    rw [Option.some.inj (hY.symm.trans (strand_of_end T.isPath hτ (.inl ht))), hτi] at hYc
    exact hne (Option.some.inj hYc).symm
  have hname : (j₀, P) ∈ (List.range' 1 ((if e then y + 1 else y) - 1)).map (M.pathPoint i) →
      Y.1 = some i := fun hQ => by
    obtain ⟨q, -, hq⟩ := List.mem_map.1 hQ
    obtain ⟨τ, hτ, hτi, ht, -⟩ := M.exists_pathSegment i (Nat.mod_lt q
      (show 0 < (M.path i).length by have := M.one_lt_length_path i; omega))
    rw [TangleMarking.pathPoint_mod, hq] at ht
    rw [Option.some.inj (hY.symm.trans (strand_of_end T.isPath hτ (.inl ht))), hτi]
  have eV : M.midMultiplicity (addTwo m c) i y e (j₀, P) Y.1 = cableBase m Y.1 +
      if (Y.1 = some c ∨ Y.1 = some i) ∧ (Y.1 = some c ∨ (j₀, P) ∈
        (List.range' 1 ((if e then y + 1 else y) - 1)).map (M.pathPoint i)) then 2 else 0 := by
    rw [TangleMarking.midMultiplicity, add]
    by_cases h₁ : Y.1 = some c
    · have h₂ := fun h => hiff ⟨h₁, h⟩
      simp only [h₁, true_or, and_self, if_true]
      rw [if_neg h₂, Nat.add_zero]
    · by_cases h₂ : (j₀, P) ∈ (List.range' 1 ((if e then y + 1 else y) - 1)).map (M.pathPoint i)
      · simp [h₂, hname h₂, Ne.symm hne]
      · simp [h₁, h₂]
  simp only [show ¬ (P = posZ ∨ P = posW) from not_or.2 ⟨hPz, hPw⟩, if_false]
  cases up <;> cases hz : z.2 <;>
    simp [TangleMarking.foreignLow, TangleMarking.foreignHigh, TangleMarking.midBelow,
      TangleMarking.midAbove, hz', hz, hi, hc, hY, Ne.symm hPz, hPw, eV]

omit F hi hc in
/-- The segments of the state: all of `c`, and those passed of `i`. -/
theorem reachedMultiplicity_addTwo (y : ℕ) {s : ℕ × ℕ} {σ : Segment r}
    (hσ : segmentAt T.layers s = some σ) :
    M.reachedMultiplicity (addTwo m c) i y s = cableBase m σ.strand.1 +
      (if σ.strand.1 = some c then 2 else 0) + if s ∈ (M.path i).take y then 2 else 0 := by
  simp only [TangleMarking.reachedMultiplicity, segmentBase, hσ, Option.elim_some]
  rcases hn : σ.strand.1 with _ | l
  · simp [cableBase]
  · rcases eq_or_ne l c with rfl | hl <;> simp [cableBase, addTwo, *]

variable (hcol : ∀ y : TangleStrand r,
    cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i (some c) side false y))
  {a a' : ℕ} (ha : a ≤ m' c) (ha' : a' = (bif side then 0 else m' i) + a)

omit hi hc in
include hcol ha in
/-- The places are free. -/
theorem place_le_detour : a ≤ m c ∧ (bif side then 0 else m' i) + a ≤ m i := by
  have hne : c ≠ i := fun e => F.slid_ne (by rw [e])
  have h₁ := hcol (some c, true)
  have h₂ := hcol (some i, true)
  cases side <;> simp [pushOffStrands, cabledWidth, cableBase, hne] at h₁ h₂ ⊢ <;> omega

variable {mid : List (TangleLayer r)} {Js : List (ℕ × ℕ)} {qf q q' : ℕ → ℤ}
  {f : ℕ × ℕ → ℕ → ℕ} {Ml Mu : List (List ℕ)} {y : ℕ} {e : Bool}
  (hs : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ (cableBase m)
    (cableBase m') (grownMultiplicity T'.layers m' Js) a qf f
    (M.reachedMultiplicity (addTwo m c) i y) q q' Ml Mu)
  (hJ : ∀ t ∈ Js, ∀ τ, segmentAt T'.layers t = some τ → τ.strand.1 = some c)
  (hst : IsPassState (M.path i).length y e)

include hcol ha ha' hs hJ hst

/-- **The junctions below the band**, with the cup of `c` beside the mark. -/
theorem lowerBundles_detour (hMl : Ml.map List.sum = M.foreignLow m i c y e) {l : ℕ} (hl : l ≤ j₀) :
    hs.lowerBundles l = M.foreignLower m i c a' a y e l := by
  obtain ⟨h₁, h₂⟩ := F.place_le_detour hcol ha
  have H := F.isForeignSite M hi hc h₁ (ha' ▸ h₂)
  have hne : c ≠ i := fun e => F.slid_ne (by rw [e])
  have hcfg := H.isCutConfig hst
  have hlT : l ≤ T.layers.length := hl.trans hs.lt.le
  have hb := fun ν => multiplicities_congr_base (T := T) (base := cableBase m)
    (base' := cableBase (addTwo m c)) rfl ν l
  rw [hs.lowerBundles_carried (W := M.foreignBelow i c a' a y e)
    (isSlidDoubling_pushOffStrands hne side) hcol hJ ha hl ?_]
  · simp only [TangleMarking.foreignLower, lowerPieces, hi, (hb _).1, (hb _).2 hlT, hMl]
  intro P Y A B hY hA hB
  obtain ⟨-, -, hrow⟩ := hcfg.lower l (hi ▸ hl)
  rw [(hb _).1] at hA
  rw [(hb _).2 hlT, hMl] at hB
  refine ⟨hrow P Y A B hY hA (by simpa only [hi] using hB), ?_⟩
  rcases H.word hY _ (.inl rfl) with h | ⟨hn, h⟩ | ⟨hn, h⟩
  · exact .inl h
  · refine .inr ⟨.inl hn, .inr ?_⟩
    simp [h, carriedPlace, hn, hne]
  · refine .inr ⟨.inr hn, .inl ?_⟩
    rw [h]
    simp [carriedPlace, hn, ha']

/-- **The junctions above the band.** -/
theorem upperBundles_detour (hMu : Mu.map List.sum = M.foreignHigh m i c y e) {l : ℕ} (hl : j₀ ≤ l)
    (hlT : l ≤ T.layers.length) :
    hs.upperBundles l = M.foreignUpper m i c a' a y e l := by
  obtain ⟨h₁, h₂⟩ := F.place_le_detour hcol ha
  have H := F.isForeignSite M hi hc h₁ (ha' ▸ h₂)
  have hne : c ≠ i := fun e => F.slid_ne (by rw [e])
  have hcfg := H.isCutConfig hst
  have hb := fun ν => multiplicities_congr_base (T := T) (base := cableBase m)
    (base' := cableBase (addTwo m c)) rfl ν l
  rw [hs.upperBundles_carried (W := M.foreignAbove i c a' a y e)
    (isSlidDoubling_pushOffStrands hne side) hcol hJ ha hl hlT ?_]
  · simp only [TangleMarking.foreignUpper, upperPieces, hi, (hb _).1, (hb _).2 hlT, hMu]
  intro P Y A B hY hA hB
  obtain ⟨-, -, hrow⟩ := hcfg.upper l (hi ▸ hl) hlT
  rw [(hb _).1, hMu] at hA
  rw [(hb _).2 hlT] at hB
  refine ⟨hrow P Y A B hY (by simpa only [hi] using hA) hB, ?_⟩
  rcases H.word hY _ (.inr rfl) with h | ⟨hn, h⟩ | ⟨hn, h⟩
  · exact .inl h
  · refine .inr ⟨.inl hn, .inr ?_⟩
    simp [h, carriedPlace, hn, hne]
  · refine .inr ⟨.inr hn, .inl ?_⟩
    rw [h]
    simp [carriedPlace, hn, ha']

omit hJ in
/-- **The band is the middle stage of the state.** -/
theorem isStageBlock_detour (hMl : Ml.map List.sum = M.foreignLow m i c y e)
    (hμ : ∀ t, t ≠ d → grownMultiplicity T'.layers m' Js
        (blockBottom (pushOffStrands i (some c) side false) T.layers j₀ + 1, t) =
      grownMultiplicity T'.layers m' Js
        (blockBottom (pushOffStrands i (some c) side false) T.layers j₀, t))
    (hK : grownMultiplicity T'.layers m' Js
        (blockBottom (pushOffStrands i (some c) side false) T.layers j₀, d) =
      m c + if z.2 then 2 else 0)
    (hK' : grownMultiplicity T'.layers m' Js
        (blockBottom (pushOffStrands i (some c) side false) T.layers j₀ + 1, d) =
      m c + if z.2 then 0 else 2)
    (hB : qf (blockBottom (pushOffStrands i (some c) side false) T.layers j₀ + 1) = 0) :
    let γ : TowerStage := (0, 0, (M.passRows (addTwo m c) i a' (min posZ posW) y
      e).middle (M.detourBand m i c (min posZ posW)))
    IsStageBlock (sideTops (hs.lowerBundles j₀)).sum (sideBottoms (hs.upperBundles j₀)).sum
        [γ] hs.middle ∧ blockShift [γ] hs.middle = 0 := by
  intro γ
  obtain ⟨h₁, h₂⟩ := F.place_le_detour hcol ha
  have H := F.isForeignSite M hi hc h₁ (ha' ▸ h₂)
  have hne : c ≠ i := fun e => F.slid_ne (by rw [e])
  have hz' : M.runsUp (M.point c) = z.2 := by simp [TangleMarking.runsUp, hc, F.z_at]
  have hN : (Ml.map List.sum)[posW]? = some (m i + if z.2 then 2 else 0) := by
    rw [hMl]
    have := F.getElem?_foreignMid M hi hc (m := m) hst F.w_at false
    simpa [F.w_eq, cableBase] using this
  have e₀ : ((Ml.map List.sum).take (min posZ posW)).sum =
      (sideTops (M.passRows (addTwo m c) i a' (min posZ posW) y e).lowLeft).sum := by
    obtain ⟨g₁, g₂⟩ := H.site.tops_passLower hst, H.turn.mark
    rw [hMl]
    simp only [TangleMarking.foreignLow, TangleMarking.passRows]
    rw [← g₁]
    simp only [sideTops, List.map_take]
    split
    · rfl
    · rw [List.take_set_of_le (by rw [hc]; dsimp only; omega)]
  obtain ⟨hblock, hd, -⟩ := F.isStageBlock_turns hs hμ M hi hN
  have eγ : γ = ((0, qf (blockBottom (pushOffStrands i (some c) side false) T.layers j₀ + 1),
      (nestedCaps (grownMultiplicity T'.layers m' Js
          (blockBottom (pushOffStrands i (some c) side false) T.layers j₀, d)) ++
        nestedCups (grownMultiplicity T'.layers m' Js
          (blockBottom (pushOffStrands i (some c) side false) T.layers j₀ + 1, d))).map
        (PlanarPiece.move (((Ml.map List.sum).take (min posZ posW)).sum +
          M.bandStart i (min posZ posW) (m i + if z.2 then 2 else 0)
            (grownMultiplicity T'.layers m' Js
              (blockBottom (pushOffStrands i (some c) side false) T.layers j₀, d))
            (grownMultiplicity T'.layers m' Js
              (blockBottom (pushOffStrands i (some c) side false) T.layers j₀, d))))) :
      TowerStage) := by
    rw [hB, e₀, hK, hK']
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [γ, TangleMarking.detourBand, PassRows.middle, hz', List.map_map]
    congr 1
    funext p
    simp only [Function.comp_apply, PlanarPiece.move_move]
    congr 1
    simp only [TangleMarking.bandStart]
    split <;> cases z.2 <;> simp
  rw [eγ]
  exact ⟨hblock, hd⟩

end BandFrame

end FoamCat

end
