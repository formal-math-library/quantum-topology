/-
The movie of an annulus through a band sum, read at the straddled states.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WayStates
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PieceTransport
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.EndMoves

/-!
# Annuli through a band sum

The moves of an annulus along a chain of the band sum lie in one block, those over a crossing of
the band in its two layers.  Read through the refinements of the states at the ends of these
pieces they are scalars times the slides and the steps across the cut of the straddled states, so
the moves between the first chain and a later one are a scalar times the chain of these.

## Main results

* `FoamCat.BandFrame.exists_eq_smul_wayChain`: moves along a chain.
* `FoamCat.BandFrame.exists_eq_smul_wayBridge`: moves over the band.
* `FoamCat.BandFrame.exists_eq_smul_way`: **the middle of the movie**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- A cable with pairs grown on components begins with straight strands. -/
theorem word_junctionStage_grown {T : FramedTangle r u v} {m : Fin r → ℕ} {a : ℕ}
    {K : List (ℕ × ℕ)} (hK : CarriesPairs T.layers m a K) (q : ℕ → ℤ) :
    (junctionStage u T.layers (cableBase m) (grownMultiplicity T.layers m K) a q 0).word = [] := by
  have h0 : aboveMultiplicities u T.layers (cableBase m) (grownMultiplicity T.layers m K) 0 =
      belowMultiplicities u T.layers (cableBase m) (grownMultiplicity T.layers m K) 0 := by
    cases hl : T.layers[0]? with
    | none => simp [aboveMultiplicities, belowMultiplicities, hl]
    | some l =>
      refine List.ext_getElem? fun P => ?_
      simp only [aboveMultiplicities, belowMultiplicities, hl, Option.elim_some,
        List.getElem?_map]
      have hdom := (levelWord_eq T.isPath).1 0 l hl
      rcases hy : (levelWord u T.layers 0)[P]? with _ | y
      · have hlen := congrArg List.length (map_bottomSlots l 0)
        rw [List.getElem?_eq_none_iff, hdom] at hy
        simp at hlen
        simp [List.getElem?_eq_none (show (bottomSlots l).length ≤ P by omega)]
      · obtain ⟨t, σ, ht, hσ, ec, -⟩ :=
          (exists_segment_of_slots (k := P) hl).1 _ rfl y (by rw [← hdom]; exact hy)
        have hy' : y.1 = none := by
          simp only [levelWord, List.getElem?_map, Option.map_eq_some_iff] at hy
          obtain ⟨b, -, rfl⟩ := hy
          rfl
        simp only [ht, Option.map_some, grownMultiplicity_eq hσ, ec, hy']
        rw [if_neg fun hmem => ?_, Nat.add_zero]
        obtain ⟨c, hc, -⟩ := hK _ hmem σ hσ
        rw [ec, hy'] at hc
        exact Option.some_ne_none c hc.symm
  simp only [junctionStage, TowerStage.word, h0,
    junctionWord_eq_nil _ _ _ fun z hz => eq_of_mem_zip_zip hz]

/-- A carry of a shift is determined by its towers. -/
theorem IsCarryStep.unique {k : Type} [CommRing k] {n n₁ m e b : ℕ} {s s' : TowerStage} {d : ℤ}
    {L Bk : List TowerStage} {hs : towerAfter n [s] = n₁}
    {hs' : towerAfter n [s', straightStage d d] = n₁}
    {hL : towerAfter m (straightStage d d :: L) = e} {hBk : towerAfter m Bk = e}
    {σ : towerArrow k n [s] hs ⟶ towerArrow k n [s', straightStage d d] hs'}
    {ι : towerArrow k m (straightStage d d :: L) hL ⟶ towerArrow k m Bk hBk}
    {pre post : List TowerStage} {hpre : towerAfter n₁ pre = m} {S T : List TowerStage}
    {hS : towerAfter n S = b} {hT : towerAfter n T = b}
    {θ θ' : towerArrow k n S hS ⟶ towerArrow k n T hT}
    (h : IsCarryStep σ ι pre post hpre θ) (h' : IsCarryStep σ ι pre post hpre θ') : θ = θ' := by
  obtain ⟨M, M', hM, hM', f₁, f₂, f₃, -, rfl, rfl, -, l₁, l₂, l₃, rfl⟩ := h
  obtain ⟨M₁, M₁', _, _, g₁, g₂, g₃, -, rfl, rfl, -, r₁, r₂, r₃, rfl⟩ := h'
  rw [l₁.eq r₁, l₂.eq r₂, l₃.eq r₃]

/-- **A refinement is determined by its items and towers.** -/
theorem IsRefinement.unique {k : Type} [CommRing k] {n b : ℕ} {s : TowerStage} :
    ∀ {R : List RefinedItem} {pre : List TowerStage} {S T : List TowerStage}
      {hS : towerAfter n S = b} {hT : towerAfter n T = b}
      {θ θ' : towerArrow k n S hS ⟶ towerArrow k n T hT},
      IsRefinement n s pre R θ → IsRefinement n s pre R θ' → θ = θ'
  | [], _, _, _, _, _, _, _, ⟨_, _, _, e⟩, ⟨_, _, _, e'⟩ => e.trans e'.symm
  | .inl _ :: R, _, _, _, _, _, _, _, h, h' => IsRefinement.unique (R := R) h h'
  | .inr B :: R, _, _, _, _, _, _, _,
      ⟨_, _, n₁, m, e, M, hM, hs, hs', hL, hBk, hpre, θ₁, θ₂, rfl, rfl, h₁, h₂, e₀⟩,
      ⟨_, _, n₁', m', e', M', hM', gs, gs', gL, gBk, gpre, η₁, η₂, rfl, rfl, g₁, g₂, e₀'⟩ => by
    obtain rfl : M = M' := h₁.shape.2.trans g₁.shape.2.symm
    obtain rfl : n₁ = n₁' := hs.symm.trans gs
    obtain rfl : m = m' := hpre.symm.trans gpre
    obtain rfl : e = e' := hBk.symm.trans gBk
    rw [e₀, e₀', IsRefinement.unique h₁ g₁, h₂.unique g₂]

namespace BandFrame

variable {k : Type} [Field k] {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  {m m' : Fin r → ℕ}
  (hcol : ∀ y : TangleStrand r,
    cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i J side flip y))
  {a a' x : ℕ} (ha : a ≤ m' i) (ha' : a' = (bif side then cableBase m' J else 0) + a)
  {qf : ℕ → ℤ} (hB : qf (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) = 0)
  {h : M.IsBandSite m i a' (min posZ posW)}
  {hβ : IsPlanarWord (M.siteOffset m i (min posZ posW + 2) - M.siteOffset m i (min posZ posW))
    (M.siteOffset m i (min posZ posW + 2) - M.siteOffset m i (min posZ posW))
    (M.levelBand i (min posZ posW) (m i) (cableBase m J) (cableBase m J))}

include F hi hcol ha ha' hB

/-- **Moves along a chain** are a scalar times the slide, read through the refinements. -/
theorem exists_eq_smul_wayChain (hx : 1 ≤ x) (hxL : x < (M.path i).length)
    {hst : IsPassState (M.path i).length x true}
    {hst' : IsPassState (M.path i).length (x + 1) false}
    {P : ℕ → List TowerStage} {hP : ∀ p, towerAfter u.length (P p) = v.length}
    {G : ∀ p, towerArrow k u.length (P p) (hP p) ⟶ towerArrow k u.length (P (p + 1)) (hP (p + 1))}
    {n : ℕ} {pos : ℕ → ℕ}
    (hG : ∀ p < n, IsStageMove (pos p) _ _ (hP p) (hP (p + 1)) (G p) ∧
      ∃ t ∈ path ((M.path i)[x]) (originalLane i side i), pos p = 2 * t.1)
    {θ : h.straddledArrow k hst (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers
      l)) (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
        towerArrow k u.length (P 0) (hP 0)}
    {θ' : h.straddledArrow k hst' (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers
      l)) (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
        towerArrow k u.length (P n) (hP n)}
    (hθ : F.IsWayCut M qf m' a x true h hst θ) (hθ' : F.IsWayCut M qf m' a (x + 1) false h hst' θ')
    {f : h.straddledArrow k hst (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers
      l)) (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
        h.straddledArrow k hst' (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers
          l)) (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ}
    (hf : IsFreeLift (if M.stepLevel i x < (M.point i).1 then 2 * M.stepLevel i x
      else 2 * M.stepLevel i x + 2) 3 f) :
    ∃ c : k, θ ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
      c • (f ≫ θ') := by
  obtain ⟨mid, hs, hr⟩ := hθ
  obtain ⟨mid', hs', hr'⟩ := hθ'
  obtain rfl : mid = mid' := List.append_cancel_left
    (List.append_cancel_right (hs.layers.symm.trans hs'.layers))
  obtain ⟨hmid, -⟩ := F.mid_spec hs.layers
  obtain ⟨hγ, -⟩ := F.isStageBlock_way M hi hcol hx hst ha hs.layers hs.inside ha' hB
  obtain ⟨σ, hσ, hc, -, -⟩ := M.exists_pathSegment i hxL
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 hσ
  rw [M.stepLevel_eq hxL] at hf
  simp only [hi] at hf
  set i₀ := ((M.path i)[x]).1
  have hit : i₀ < T.layers.length := (List.getElem?_eq_some_iff.1 hl).1
  obtain ⟨emid, emid', -, eγ⟩ :=
    TangleMarking.IsBandSite.middle_slide (M := M) (m := m) (a := a') (P₀ := min posZ posW) hxL
      (M.levelBand i (min posZ posW) (m i) (cableBase m J) (cableBase m J))
  have eS : M.straddleMid m i (x + 1) false = M.straddleMid m i x true := by
    simp only [TangleMarking.straddleMid, emid, emid']
  have eR : wayRows M m m' i J side x true = wayRows M m m' i J side (x + 1) false := by
    rw [wayRows, wayRows, eS]
  rw [eγ h] at hr'
  have hstep : ∀ s : ℕ × ℕ, s.1 ≠ i₀ →
      (s ∈ (M.path i).take (x + 1) ↔ s ∈ (M.path i).take x) := fun s hs' =>
    TangleMarking.mem_take_succ_iff hxL hs'
  have hν : ∀ b t, b ≠ i₀ → M.reachedMultiplicity m i x (b, t) =
      M.reachedMultiplicity m i (x + 1) (b, t) := fun b t hb => by
    simp only [TangleMarking.reachedMultiplicity, hstep (b, t) hb]
  have hch : ∀ b t, b ≠ i₀ →
      wayChains M m' i J side flip x (b, t) = wayChains M m' i J side flip (x + 1) (b, t) :=
    fun b t hb => by
      funext q
      simp only [wayChains, hstep (b, t) hb]
  have hlev : ∀ t ∈ path ((M.path i)[x]) (originalLane i side i),
      pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 i₀ ≤ t.1 ∧
        t.1 < (blockBottom (pushOffStrands i J side flip) T.layers (i₀ + 1) + if i₀ < j₀ then 0
          else 2) :=
    fun t ht => F.lanes.level _ σ _ hσ (originalLane_lt hc) t ht
  have hμ : ∀ b t, (b < pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 i₀ ∨
      (blockBottom (pushOffStrands i J side flip) T.layers (i₀ + 1) + if i₀ < j₀ then 0 else 2) ≤
        b) →
      grownMultiplicity T'.layers m' (reachedPieces M i J side flip j₀ d path z w x true) (b, t) =
        grownMultiplicity T'.layers m' (reachedPieces M i J side flip j₀ d path z w (x + 1) false)
          (b, t) := fun b t hb => by
    simp only [grownMultiplicity]
    congr 1
    refine if_congr ?_ rfl rfl
    simp only [mem_reachedPieces J side flip j₀ d path z w hx hst,
      mem_reachedPieces J side flip j₀ d path z w (by omega : 1 ≤ x + 1) hst', if_true,
      Bool.false_eq_true, if_false]
    constructor
    · rintro ⟨p, hp, ⟨hpx, g⟩ | g⟩
      exacts [⟨p, hp, .inl ⟨by omega, g⟩⟩, ⟨p, hp, .inr g⟩]
    · rintro ⟨p, hp, ⟨hpx, g⟩ | g⟩
      · rcases (show p < x ∨ p = x by omega) with hp' | rfl
        · exact ⟨p, hp, .inl ⟨hp', g⟩⟩
        · have := hlev _ g
          omega
      · exact ⟨p, hp, .inr g⟩
  have hmidle : hs.middle = hs'.middle := by
    refine innerPairs_congr (by
      have := blockBottom_mono (D := (pushOffStrands i J side flip)) T.layers hs.lt.le
      have := hs.length_layers
      omega) (fun q hq t => hμ _ t ?_) fun _ _ _ => rfl
    rw [hmid] at hq
    simp only [pushedBottom]
    by_cases g : i₀ < j₀
    · have := blockBottom_mono (D := (pushOffStrands i J side flip)) T.layers (show i₀ + 1 ≤ j₀
      from g)
      simp only [g, if_true]
      omega
    · have := blockBottom_mono (D := (pushOffStrands i J side flip)) T.layers (Nat.le_of_not_lt g)
      simp only [g, if_false]
      omega
  have hbelow : ∀ l' ≤ T.layers.length, l' ≠ i₀ + 1 →
      (belowRows (pushOffStrands i J side flip) u T.layers (cableBase m') (wayChains M m' i J side
        flip x) l').map List.sum =
        (belowRows (pushOffStrands i J side flip) u T.layers (cableBase m') (wayChains M m' i J
          side flip (x + 1)) l').map
          List.sum := fun l' hl' hne => by
    rw [← hs.map_sum_belowRows hl', ← hs'.map_sum_belowRows hl']
    exact belowMultiplicities_congr fun b t e => hν b t (by omega)
  have habove : ∀ l' ≤ T.layers.length, l' ≠ i₀ →
      (aboveRows (pushOffStrands i J side flip) u T.layers (cableBase m') (wayChains M m' i J side
        flip x) l').map List.sum =
        (aboveRows (pushOffStrands i J side flip) u T.layers (cableBase m') (wayChains M m' i J
          side flip (x + 1)) l').map
          List.sum := fun l' hl' hne => by
    rw [← hs.map_sum_aboveRows hl', ← hs'.map_sum_aboveRows hl']
    exact aboveMultiplicities_congr_level fun t => hν l' t hne
  have window : ∀ p < n, ∀ lo hi' : ℕ,
      (∀ t ∈ path ((M.path i)[x]) (originalLane i side i), lo ≤ t.1 ∧ t.1 < hi') →
      2 * lo ≤ pos p ∧ pos p + 3 ≤ 2 * hi' + 1 ∧
      ∃ (x₁ x₂ x₃ y₁ y₂ y₃ : TowerStage) (l₀ l' : ℕ) (hl : towerAfter l₀ [x₁, x₂, x₃] = l')
        (hl' : towerAfter l₀ [y₁, y₂, y₃] = l')
        (G' : towerArrow k l₀ [x₁, x₂, x₃] hl ⟶ towerArrow k l₀ [y₁, y₂, y₃] hl'),
        IsLift (pos p) G' (G p) ∧ (False → IsIso G') := by
    intro p hp lo hi' hbd
    obtain ⟨hmove, t, ht, ep⟩ := hG p hp
    obtain ⟨h₁, h₂⟩ := hbd t ht
    obtain ⟨_, _, _, _, _, _, _, _, hl, hl', G', -, hG'⟩ := hmove.exists_isLift
    exact ⟨by omega, by omega, _, _, _, _, _, _, _, _, hl, hl', G', hG', False.elim⟩
  have h00 : stateStage T.layers (cableBase m) hs.lowerBundles (fun l => qf (blockBottom
    (pushOffStrands i J side flip) T.layers l)) 0 =
      stateStage T.layers (cableBase m) hs'.lowerBundles (fun l => qf (blockBottom (pushOffStrands
        i J side flip) T.layers l)) 0 ∧
      (stateStage T.layers (cableBase m) hs.lowerBundles (fun l => qf (blockBottom (pushOffStrands
        i J side flip) T.layers l)) 0).word = [] := by
    have w₀ := (hs.lowerBundles_spec (Nat.zero_le _)).1
    have w₁ := (hs'.lowerBundles_spec (Nat.zero_le _)).1
    simp only [blockBottom, List.take_zero, List.flatMap_nil, List.length_nil,
      word_junctionStage_grown (F.carriesPairs_reached M (x := x) (e := true) (ha := ha)) qf] at w₀
    simp only [blockBottom, List.take_zero, List.flatMap_nil, List.length_nil,
      word_junctionStage_grown (F.carriesPairs_reached M (x := x + 1) (e := false) (ha := ha))
        qf] at w₁
    simp only [stateStage, TowerStage.word] at w₀ w₁ ⊢
    exact ⟨Prod.ext rfl (Prod.ext rfl (w₀.symm.trans w₁)), w₀.symm⟩
  rcases Nat.lt_or_ge i₀ j₀ with g | g
  · rw [if_pos (show ((M.path i)[x]).1 < j₀ from g)] at hf
    obtain ⟨c, e, -⟩ := hs.exists_eq_smul_lower hs' (pos := pos)
      (Q := fun _ => False) hγ g hit hch
      hν
      (fun b t hb => hμ b t (by simp only [pushedBottom, g, if_true]; omega))
      ⟨eR, eR⟩ (fun _ _ _ => rfl) rfl hmidle h00.1 (fun _ => h00.2)
      (by
        rw [(hs.lowerBundles_spec g.le).2.2.1, (hs'.lowerBundles_spec g.le).2.2.1,
          hbelow _ hit.le (by omega)])
      (by
        rw [(hs.lowerBundles_spec g).2.2.2.1, (hs'.lowerBundles_spec g).2.2.2.1]
        split
        · rw [eR]
        · rw [habove _ hit (by omega)])
      hr hr' hf fun p hp => window p hp _ _ fun t ht => by
        simpa [pushedBottom, g] using hlev t ht
    exact ⟨c, e⟩
  · rw [if_neg (show ¬ ((M.path i)[x]).1 < j₀ from g.not_gt)] at hf
    obtain ⟨c, e, -⟩ := hs.exists_eq_smul_upper hs' (pos := pos)
      (Q := fun _ => False) hγ g hit hch hν
      (fun b t hb => hμ b t (by simp only [pushedBottom, g.not_gt, if_false, hmid] at hb ⊢; omega))
      ⟨eR, eR⟩ rfl (fun _ _ _ => rfl) hmidle
      (by
        rw [(hs.upperBundles_spec g hit.le).2.2.1, (hs'.upperBundles_spec g hit.le).2.2.1]
        split
        · rw [eR]
        · rw [hbelow _ hit.le (by omega)])
      (by
        rw [(hs.upperBundles_spec (by omega) hit).2.2.2.1,
          (hs'.upperBundles_spec (by omega) hit).2.2.2.1, habove _ hit (by omega)])
      hr hr' hf fun p hp => by
        rw [hmid]
        exact window p hp (blockBottom (pushOffStrands i J side flip) T.layers i₀ + 2) (blockBottom
          (pushOffStrands i J side flip) T.layers (i₀ + 1) + 2) fun t ht => by
          simpa [pushedBottom, g.not_gt] using hlev t ht
    exact ⟨c, e⟩

/-- **Moves over the band** are a scalar times the step across the cut, read through the
refinements. -/
theorem exists_eq_smul_wayBridge (hx : 1 ≤ x)
    {hst : IsPassState (M.path i).length x false} {hst' : IsPassState (M.path i).length x true}
    {P : ℕ → List TowerStage} {hP : ∀ p, towerAfter u.length (P p) = v.length}
    {G : ∀ p, towerArrow k u.length (P p) (hP p) ⟶ towerArrow k u.length (P (p + 1)) (hP (p + 1))}
    {n : ℕ} {pos : ℕ → ℕ}
    (hG : ∀ p < n, IsStageMove (pos p) _ _ (hP p) (hP (p + 1)) (G p) ∧
      ∃ b, (b = blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨ b = blockBottom
        (pushOffStrands i J side flip) T.layers j₀ + 1) ∧ pos p = 2 * b)
    {θ : h.straddledArrow k hst (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers
      l)) (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
        towerArrow k u.length (P 0) (hP 0)}
    {θ' : h.straddledArrow k hst' (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers
      l)) (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
        towerArrow k u.length (P n) (hP n)}
    (hθ : F.IsWayCut M qf m' a x false h hst θ) (hθ' : F.IsWayCut M qf m' a x true h hst' θ')
    {f : h.straddledArrow k hst (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers
      l)) (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
        h.straddledArrow k hst' (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers
          l)) (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ}
    (hf : IsFreeLift (2 * (M.point i).1) 3 f) :
    ∃ c : k, θ ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
      c • (f ≫ θ') := by
  obtain ⟨mid, hs, hr⟩ := hθ
  obtain ⟨mid', hs', hr'⟩ := hθ'
  obtain rfl : mid = mid' := List.append_cancel_left
    (List.append_cancel_right (hs.layers.symm.trans hs'.layers))
  obtain ⟨hmid, -⟩ := F.mid_spec hs.layers
  obtain ⟨hγ, hd⟩ := F.isStageBlock_way M hi hcol hx hst ha hs.layers hs.inside ha' hB
  obtain ⟨hγ', hd'⟩ := F.isStageBlock_way M hi hcol hx hst' ha hs.layers hs.inside ha' hB
  simp only [hi] at hf
  have hμ : ∀ b t, (b < blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨ blockBottom
    (pushOffStrands i J side flip) T.layers j₀ + mid.length ≤ b) →
      grownMultiplicity T'.layers m' (reachedPieces M i J side flip j₀ d path z w x false) (b, t) =
        grownMultiplicity T'.layers m' (reachedPieces M i J side flip j₀ d path z w x true) (b, t)
          := fun b t hb => by
    simp only [grownMultiplicity]
    congr 1
    refine if_congr ?_ rfl rfl
    simp only [mem_reachedPieces J side flip j₀ d path z w hx hst,
      mem_reachedPieces J side flip j₀ d path z w hx hst', if_true, Bool.false_eq_true, if_false]
    refine exists_congr fun p => exists_congr fun hp => ⟨?_, ?_⟩
    · rintro (g | ⟨hpx, g⟩)
      exacts [.inl g, .inr ⟨by omega, g⟩]
    · rintro (g | ⟨-, g⟩)
      · exact .inl g
      · obtain ⟨τ, -, -, hcol'⟩ := mem_laneBridge g
        have := (mem_bandColumn hcol').2.2.1
        rw [hmid] at hb
        omega
  obtain ⟨c, e, -⟩ := hs.exists_eq_smul_cut hs' (Q := fun _ => False) hγ hγ' (hd.trans hd'.symm)
    (fun _ _ => rfl) (fun _ _ => rfl) hμ (fun _ _ => rfl) (fun _ _ => rfl) hr hr' hf fun p hp => by
      obtain ⟨hmove, b, hb, ep⟩ := hG p hp
      obtain ⟨_, _, _, _, _, _, _, _, hl, hl', G', -, hG'⟩ := hmove.exists_isLift
      exact ⟨by omega, by rw [hmid]; omega, _, _, _, _, _, _, _, _, hl, hl', G', hG', False.elim⟩
  exact ⟨c, e⟩

omit F hi hcol ha ha' hB in
/-- **The prefixes of the way at the states**: a chain, and a bridge after it. -/
theorem take_laneReach {x : ℕ} (hx : x < (M.path i).length) :
    (laneReach M i J side flip j₀ d path x true ≤ laneReach M i J side flip j₀ d path (x + 1) false
      ∧
      (pushedWay M i J side flip j₀ d path z w i).take (laneReach M i J side flip j₀ d path (x + 1)
        false) =
        (pushedWay M i J side flip j₀ d path z w i).take (laneReach M i J side flip j₀ d path x
          true) ++ path (M.path i)[x] (originalLane i side i)) ∧
    (laneReach M i J side flip j₀ d path (x + 1) false ≤ laneReach M i J side flip j₀ d path (x +
      1) true ∧
      (pushedWay M i J side flip j₀ d path z w i).take (laneReach M i J side flip j₀ d path (x + 1)
        true) = (pushedWay M i J side flip j₀ d path z w i).take (laneReach M i J side flip j₀ d
          path (x + 1) false) ++
        laneBridge T.layers j₀ (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d
          (originalLane i side i))
          (M.path i)[x]) ∧
    laneReach M i J side flip j₀ d path (x + 1) true ≤ (pushedWay M i J side flip j₀ d path z w
      i).length := by
  obtain ⟨C, hC⟩ : ∃ C, (pushedWay M i J side flip j₀ d path z w i) = ((M.path i).take x).flatMap
        (lanePiece j₀ d path (originalLane i side i) T (pushOffStrands i J side flip)) ++
      (path (M.path i)[x] (originalLane i side i) ++
        laneBridge T.layers j₀ (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d
          (originalLane i side i))
          (M.path i)[x] ++ C) := by
    refine Exists.intro ?_ ?_
    rotate_left
    · rw [pushedWay]
      conv_lhs =>
        rw [← List.take_append_drop x (M.path i), List.drop_eq_getElem_cons hx]
      simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc, lanePiece]
      rfl
  set A := ((M.path i).take x).flatMap (lanePiece j₀ d path (originalLane i side i) T
    (pushOffStrands i J side flip)) 
  set P₁ := path (M.path i)[x] (originalLane i side i) 
  set P₂ := laneBridge T.layers j₀ (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d
    (originalLane i side i))
    (M.path i)[x] 
  have e₀ : laneReach M i J side flip j₀ d path x true = A.length := rfl
  have e₁ : laneReach M i J side flip j₀ d path (x + 1) false = (A ++ P₁).length := by
    simp only [laneReach, Bool.false_eq_true, if_false, lanePieceStart, Nat.add_sub_cancel,
      List.getElem?_eq_getElem hx, Option.elim_some, List.length_append]
    rfl
  have e₂ : laneReach M i J side flip j₀ d path (x + 1) true = (A ++ P₁ ++ P₂).length := by
    simp only [laneReach, if_true, lanePieceStart, List.take_succ_eq_append_getElem hx,
      List.flatMap_append, List.flatMap_singleton, List.length_append, Nat.add_assoc]
    simp only [A, P₁, P₂, lanePiece, List.length_append]
  have t₁ : (pushedWay M i J side flip j₀ d path z w i).take (laneReach M i J side flip j₀ d path
    (x + 1) false) = A ++ P₁ := by
    rw [hC, e₁, List.append_assoc P₁, ← List.append_assoc A]; exact List.take_left' rfl
  have t₂ : (pushedWay M i J side flip j₀ d path z w i).take (laneReach M i J side flip j₀ d path
    (x + 1) true) = A ++ P₁ ++ P₂ := by
    rw [hC, e₂, ← List.append_assoc A, ← List.append_assoc A]; exact List.take_left' rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, by rw [t₂, t₁]⟩, ?_⟩
  · rw [e₀, e₁]; simp
  · rw [t₁, hC, e₀, List.take_left' rfl]
  · rw [e₁, e₂]; simp
  · rw [e₂, hC]; simp

omit F hi hcol ha ha' hB in
/-- The prefixes grow along the states. -/
theorem laneReach_one_le : ∀ {y : ℕ}, 1 ≤ y → y ≤ (M.path i).length → laneReach M i J side flip j₀
  d path 1 false ≤ laneReach M i J side flip j₀ d path y false
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => le_rfl
  | y + 2, _, h => by
    have h₁ := (take_laneReach (J := J) (side := side) (flip := flip) (j₀ := j₀) (d := d)
      (path := path) (z := (none, true)) (w := (none, true)) (i := i) M (x := y) (by omega)).2.1.1
    have h₂ := (take_laneReach (J := J) (side := side) (flip := flip) (j₀ := j₀) (d := d)
      (path := path) (z := (none, true)) (w := (none, true)) (i := i) M (x := y + 1) (by omega)).1.1
    exact Nat.le_trans (laneReach_one_le (y := y + 1) (by omega) (by omega)) (Nat.le_trans h₁ h₂)

/-- **The middle of the movie**: moves between the state after the first chain and the one after a
later chain are a scalar times the chain of slides and steps. -/
theorem exists_eq_smul_way {hst : IsPassState (M.path i).length 1 false} :
    ∀ {y : ℕ} {hst' : IsPassState (M.path i).length y false}
      {χ : h.straddledArrow k hst (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers
        l)) (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
          h.straddledArrow k hst' (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers
            l)) (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ},
      h.IsStraddledChain k hβ y χ →
      ∀ {P : ℕ → List TowerStage} {hP : ∀ p, towerAfter u.length (P p) = v.length}
        {G : ∀ p, towerArrow k u.length (P p) (hP p) ⟶
          towerArrow k u.length (P (p + 1)) (hP (p + 1))} {n : ℕ},
      laneReach M i J side flip j₀ d path 1 false + n = laneReach M i J side flip j₀ d path y false
        →
      (∀ p ≤ n, P p = levelTower u T'.layers (cableBase m')
        (grownMultiplicity T'.layers m' ((pushedWay M i J side flip j₀ d path z w i).take
          (laneReach M i J side flip j₀ d path 1 false + p))) a qf) →
      (∀ p < n, IsStageMove (2 * (((pushedWay M i J side flip j₀ d path z w i)[laneReach M i J side
        flip j₀ d path 1 false + p]?).getD (0, 0)).1) _ _ (hP p)
        (hP (p + 1)) (G p)) →
      ∀ {θ : h.straddledArrow k hst (fun l => qf (blockBottom (pushOffStrands i J side flip)
        T.layers l)) (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ
          ⟶ towerArrow k u.length (P 0) (hP 0)}
        {θ' : h.straddledArrow k hst' (fun l => qf (blockBottom (pushOffStrands i J side flip)
          T.layers l)) (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0
            hβ ⟶ towerArrow k u.length (P n) (hP n)},
      F.IsWayCut M qf m' a 1 false h hst θ → F.IsWayCut M qf m' a y false h hst' θ' →
      ∃ c : k, θ ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
        c • (χ ≫ θ')
  | 0, _, _, hχ, _, _, _, _, _, _, _, _, _, _, _ => hχ.elim
  | 1, _, _, hχ, P, hP, G, n, hn, _, _, θ, θ', hθ, hθ' => by
    obtain rfl : n = 0 := by omega
    obtain rfl := hχ
    obtain ⟨mid, hs, hr⟩ := hθ
    obtain ⟨mid', hs', hr'⟩ := hθ'
    obtain rfl : mid = mid' := List.append_cancel_left
      (List.append_cancel_right (hs.layers.symm.trans hs'.layers))
    exact ⟨1, by
      rw [one_smul, seqComp, Category.comp_id, Category.id_comp]
      exact hr.unique hr'⟩
  | y + 2, hst', _, hχ, P, hP, G, n, hn, hstates, hG, θ, θ', hθ, hθ' => by
    obtain ⟨s₁, s₂, ψ, t, f, hψ, -, ht, -, hf, rfl⟩ := hχ
    have hlt : y + 1 < (M.path i).length := by simpa [IsPassState] using s₂
    obtain ⟨-, ⟨hb, eb⟩, -⟩ := take_laneReach (J := J) (side := side) (flip := flip)
      (j₀ := j₀) (d := d) (path := path) (z := z) (w := w) (i := i) M (x := y) (by omega)
    obtain ⟨⟨hc, ec⟩, ⟨hbb, -⟩, hlen⟩ := take_laneReach (J := J) (side := side) (flip := flip)
      (j₀ := j₀) (d := d) (path := path) (z := z) (w := w) M hlt
    rw [show y + 1 + 1 = y + 2 from rfl] at hc ec hbb hlen
    obtain ⟨mid, hs, -⟩ := id hθ
    obtain ⟨hmid, -⟩ := F.mid_spec hs.layers
    have hin := hs.inside
    rw [hmid] at hin
    obtain ⟨n₁, hn₁⟩ := Nat.exists_eq_add_of_le
      (laneReach_one_le (J := J) (side := side) (flip := flip) (j₀ := j₀) (d := d)
        (path := path) M (y := y + 1) (by omega) hlt.le)
    obtain ⟨n₂, hn₂⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨n₃, hn₃⟩ := Nat.exists_eq_add_of_le hc
    obtain rfl : n = n₁ + (n₂ + n₃) := by omega
    -- the segment number `p` of a piece is one of its segments
    have elem : ∀ {A B : ℕ} {C : List (ℕ × ℕ)}, A ≤ B → B ≤ (pushedWay M i J side flip j₀ d path z
      w i).length →
        (pushedWay M i J side flip j₀ d path z w i).take B = (pushedWay M i J side flip j₀ d path z
          w i).take A ++ C → ∀ p, A + p < B →
        ∃ e, e ∈ C ∧ ((pushedWay M i J side flip j₀ d path z w i)[A + p]?).getD (0, 0) = e := by
      intro A B C hAB hB e p hp
      have h' := congrArg (·[A + p]?) e
      simp only [List.getElem?_take, hp, if_true] at h'
      rw [List.getElem?_append_right (by simp), List.length_take, Nat.min_eq_left (by omega),
        Nat.add_sub_cancel_left] at h'
      have hC : C.length = B - A := by
        have := congrArg List.length e
        simp at this
        omega
      refine ⟨C[p]'(by omega), List.getElem_mem _, ?_⟩
      rw [h', List.getElem?_eq_getElem, Option.getD_some]
    obtain ⟨θ₁, -, hθ₁⟩ := F.exists_isWayCut (k := k) M hi hcol (by omega) s₁ ha hin hB ha' h hβ
      (hS := hP n₁) (by rw [hstates n₁ (by omega), reachedPieces, hn₁])
    obtain ⟨θ₂, -, hθ₂⟩ := F.exists_isWayCut (k := k) M hi hcol (by omega) s₂ ha hin hB ha' h hβ
      (hS := hP (n₁ + n₂))
      (by rw [hstates (n₁ + n₂) (by omega), reachedPieces, hn₂, hn₁, Nat.add_assoc])
    obtain ⟨c₁, e₁⟩ := exists_eq_smul_way (y := y + 1) hψ hn₁.symm
      (fun p hp => hstates p (by omega)) (fun p hp => hG p (by omega)) hθ hθ₁
    obtain ⟨c₂, e₂⟩ := F.exists_eq_smul_wayBridge M hi hcol ha ha' hB (by omega)
      (P := fun p => P (n₁ + p)) (hP := fun p => hP (n₁ + p)) (G := fun p => G (n₁ + p)) (n := n₂)
      (pos := fun p => 2 * (((pushedWay M i J side flip j₀ d path z w i)[laneReach M i J side flip
        j₀ d path (y + 1) false + p]?).getD (0, 0)).1)
      (fun p hp => by
        refine ⟨?_, ?_⟩
        · rw [hn₁, Nat.add_assoc]
          exact hG (n₁ + p) (by omega)
        · obtain ⟨e, he, ep⟩ := elem hb (by omega) eb p (by omega)
          obtain ⟨τ, -, -, hcol'⟩ := mem_laneBridge he
          exact ⟨e.1, (mem_bandColumn hcol').2.2.1, by rw [ep]⟩)
      (θ := θ₁) (θ' := θ₂) hθ₁ hθ₂ ht
    obtain ⟨c₃, e₃⟩ := F.exists_eq_smul_wayChain M hi hcol ha ha' hB (by omega) hlt
      (P := fun p => P (n₁ + (n₂ + p))) (hP := fun p => hP (n₁ + (n₂ + p)))
      (G := fun p => G (n₁ + (n₂ + p))) (n := n₃)
      (pos := fun p => 2 * (((pushedWay M i J side flip j₀ d path z w i)[laneReach M i J side flip
        j₀ d path (y + 1) true + p]?).getD (0, 0)).1)
      (fun p hp => by
        refine ⟨?_, ?_⟩
        · rw [hn₂, hn₁, Nat.add_assoc, Nat.add_assoc]
          exact hG (n₁ + (n₂ + p)) (by omega)
        · obtain ⟨e, he, ep⟩ := elem hc (by omega) ec p (by omega)
          exact ⟨e, he, by rw [ep]⟩)
      (θ := θ₂) (θ' := θ') hθ₂ hθ' hf
    refine ⟨c₁ * c₂ * c₃, ?_⟩
    rw [seqComp_add (X := fun p => towerArrow k u.length (P p) (hP p)) G n₁,
      seqComp_add (X := fun p => towerArrow k u.length (P (n₁ + p)) (hP (n₁ + p)))
        (fun p => G (n₁ + p)) n₂, ← Category.assoc θ, e₁, Linear.smul_comp, Category.assoc,
      ← Category.assoc θ₁, e₂, Linear.smul_comp, Linear.comp_smul, Category.assoc,
      e₃, Linear.comp_smul, Linear.comp_smul, smul_smul, smul_smul, Category.assoc, Category.assoc,
      mul_assoc]

end BandFrame

end FoamCat

end
