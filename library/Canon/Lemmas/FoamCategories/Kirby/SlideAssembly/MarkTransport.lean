/-
An annulus of the slid component on the pieces of that component.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.DetourStates
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidReach
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidRings
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WayTransport

/-!
# The first phase of an annulus of the slid component

An annulus of the slid component `c` of a band sum, marked at the band, first goes over the
pieces of `c`.  The cable at the ends of its chains and bridges is refined from the states with
the cup at the mark of `c` in the diagram, with the band on the two bundles, and the moves along
a chain or a bridge are scalars times the slide or the step across the cut of these states.

## Main definitions

* `FoamCat.BandFrame.IsMarkCut`: the refinement of such a state.

## Main results

* `FoamCat.BandFrame.exists_markState`: **the states**.
* `FoamCat.BandFrame.exists_isMarkCut`: the refinements exist.
* `FoamCat.BandFrame.exists_eq_smul_markWay`: **the phase**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- The pieces after the first chain begin those after a later one. -/
theorem markPieces_one_prefix {T : FramedTangle r u v} {M : TangleMarking T} {i c : Fin r}
    {side : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} :
    ∀ {y : ℕ}, 1 ≤ y → y ≤ (M.path c).length →
      markPieces M i c side j₀ d path 1 false <+: markPieces M i c side j₀ d path y false
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => List.prefix_refl _
  | y + 2, _, h => by
    refine (markPieces_one_prefix (y := y + 1) (by omega) (by omega)).trans ?_
    simp only [markPieces, (passedPieces_succ (show y + 1 < (M.path c).length by omega)).1,
      (passedPieces_succ (show y < (M.path c).length by omega)).2, List.append_assoc]
    exact List.prefix_append _ _

namespace BandFrame

variable {T T' : FramedTangle r u v} {i c : Fin r} {side : Bool} {j₀ d : ℕ}
  {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r} {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i (some c) side false j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW)) (hJ : M.point c = (j₀, posZ))
  {m m' : Fin r → ℕ}
  (hcol : ∀ y : TangleStrand r,
    cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i (some c) side false y))
  {a : ℕ}

include F hi hJ in
/-- The site of the slid component at the band. -/
theorem isBandSite_slid {m₁ : Fin r → ℕ} {a₁ : ℕ} (ha : a₁ ≤ m₁ c) :
    M.IsBandSite m₁ c a₁ (min posZ posW) := by
  refine (F.isBandSite M hi (m := m₁) (a := 0) (Nat.zero_le _)).beside ?_ F.slid_ne' ha
  rw [hJ, hi]
  simp only [TangleMarking.besidePlace, hi]
  rcases F.positions with ⟨e, -⟩ | ⟨e, -⟩ <;> subst e <;> simp

include F hcol in
/-- The slid component keeps its colour. -/
theorem colour_slid : m c = m' c := by
  have := hcol (some c, true)
  simpa [pushOffStrands, F.slid_ne', cabledWidth, cableBase] using this

include F hi hJ hcol

variable {x : ℕ} {e : Bool} (hst : IsPassState (M.path c).length x e) (hx : 1 ≤ x)
  (ha : a ≤ m' c) {mid : List (TangleLayer r)}
  (hlayers : T'.layers = (T.layers.take j₀).flatMap
      (laneBlock (pushOffStrands i (some c) side false)) ++ mid ++
    (T.layers.drop j₀).flatMap (laneBlock (pushOffStrands i (some c) side false)))
  {qf : ℕ → ℤ}
  (hinside : ∀ l L, T.layers[l]? = some L → ∀ k, 0 < k →
    k < (laneBlock (pushOffStrands i (some c) side false) L).length →
    qf (pushedBottom (pushOffStrands i (some c) side false) T.layers j₀ mid.length l + k) = 0)

include hst hx ha hlayers hinside

/-- **The states of the first phase**, with their junctions. -/
theorem exists_markState :
    ∃ Ml Mu, ∃ hs : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ (cableBase m)
        (cableBase m')
        (grownMultiplicity T'.layers m' (markPieces M i c side j₀ d path x e)) a qf
        (laneMultiplicity (pushOffStrands i (some c) side false) T.layers path
          (grownMultiplicity T'.layers m' (markPieces M i c side j₀ d path x e)))
        (M.reachedMultiplicity m c x) (fun l => qf ((blockBottom (pushOffStrands i (some c) side
            false) T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
            T.layers) l + 2)) Ml Mu,
      Ml.map List.sum = M.straddleMid m c x e ∧ Mu = Ml ∧
      (∀ l ≤ j₀, hs.lowerBundles l = M.straddleLower m c a x e l) ∧
      ∀ l, j₀ ≤ l → l ≤ T.layers.length → hs.upperBundles l = M.straddleUpper m c a x e l := by
  have hR := F.isSlidReach_mark M hst
  have hne := F.slid_ne'
  obtain ⟨Ml, Mu, hs, hM⟩ := hR.exists_state hcol ha hlayers hinside
    (ν := M.reachedMultiplicity m c x) (fun s σ hσ => by
      have hin : s ∈ (M.path c).take x → σ.strand.1 = some c := fun h => by
        obtain ⟨σ', hσ', hc⟩ := (M.isCircuit c).1.2.2.1 _ (List.mem_of_mem_take h)
        rw [Option.some.inj (hσ.symm.trans hσ'), hc]
      simp only [TangleMarking.reachedMultiplicity, segmentBase, hσ, Option.elim_some]
      by_cases h : s ∈ (M.path c).take x <;> simp [h]
      exact fun h' => absurd (hin h) h')
  have hlen := hs.above_lower.1.length_eq
  have hmidlen : (M.straddleMid m c x e).length = (levelWord u T.layers j₀).length := by
    cases h : M.runsUp (M.point c) <;>
      simp only [TangleMarking.straddleMid, h, cond_true, cond_false] <;>
      simp [TangleMarking.midBelow, TangleMarking.midAbove, hJ]
  have hsum : Ml.map List.sum = M.straddleMid m c x e := by
    refine List.ext_getElem? fun P => ?_
    rcases hy : (levelWord u T.layers j₀)[P]? with _ | y
    · rw [List.getElem?_eq_none_iff] at hy
      simp [List.getElem?_eq_none (show Ml.length ≤ P by omega),
        List.getElem?_eq_none (show (M.straddleMid m c x e).length ≤ P by omega)]
    · rw [(hM P y hy).1, getElem?_straddleMid M (by rw [hJ]; exact hy), hJ,
        TangleMarking.midMultiplicity]
      have pts : (j₀, P) ∈ M.reachedPoints c x e →
          P ≠ posZ ∧ P ≠ posW ∧ y.1 = some c := by
        intro h
        obtain ⟨q, hq, eq⟩ := List.mem_map.1 h
        rw [List.mem_range'_1] at hq
        have hqL : q < (M.path c).length ∨ q = (M.path c).length ∧ e = true := by
          unfold IsPassState at hst
          cases e <;> simp at hst hq ⊢ <;> omega
        have hq' : q < (M.path c).length := by
          unfold IsPassState at hst
          cases e <;> simp at hst hq ⊢ <;> omega
        obtain ⟨τ, hτ, hc, et, -⟩ := M.exists_pathSegment c hq'
        have ey : y.1 = some c := by
          rw [eq] at et
          rw [Option.some.inj (hy.symm.trans (strand_of_end T.isPath hτ (.inl et))), hc]
        refine ⟨fun e' => ?_, fun e' => ?_, ey⟩
        · subst e'
          have := (M.pathPoint_inj c hq' (i' := c) (y := 0) (by omega)
            (by rw [eq, ← hJ, M.pathPoint_zero])).2
          omega
        · subst e'
          rw [Option.some.inj (hy.symm.trans F.w_at), F.w_eq] at ey
          exact hne (Option.some.inj ey).symm
      refine congrArg some (congrArg (cableBase m y.1 + ·) (if_congr ?_ rfl rfl))
      constructor
      · rintro ⟨-, h⟩
        split_ifs at h
        exact h
      · intro h
        obtain ⟨hz, hw, hc⟩ := pts h
        exact ⟨.inl hc, by rw [if_neg (not_or.2 ⟨hz, hw⟩)]; exact h⟩
  obtain ⟨mid₂, h2, -, hT'⟩ := F.layers
  obtain rfl : mid = mid₂ := List.append_cancel_left
    (List.append_cancel_right (hlayers.symm.trans hT'))
  obtain ⟨N, hN⟩ : ∃ N, (Ml.map List.sum)[posW]? = some N := ⟨_, (hM posW w F.w_at).1⟩
  obtain ⟨-, -, -, -, hMu⟩ := F.isStageBlock_turns hs (fun t ht => hR.grown_band m' ht) M hi hN
  obtain ⟨k₁, k₂⟩ := hR.grown_turns m'
  have hMu := hMu (by rw [k₁, k₂])
  subst Mu
  have hsite := F.isBandSite_slid M hi hJ (m₁ := m) (a₁ := a) (by rwa [F.colour_slid hcol])
  have hcfg := hsite.isCutConfig_straddle hst
  have hname : ∀ t ∈ markPieces M i c side j₀ d path x e, ∀ τ, segmentAt T'.layers t = some τ →
      τ.strand.1 = some c := fun t ht τ hτ => by
    obtain ⟨τ', hτ', e'⟩ := hR.name t ht
    rwa [Option.some.inj (hτ.symm.trans hτ')]
  have hshape : ∀ {y : TangleStrand r} {W : List PlanarPiece},
      (W = [] ∨ y.1 = some c ∧ (W = [.cap a] ∨ W = [.cup a])) →
      W = [] ∨ (y.1 = some c ∨ y.1 = some i) ∧
        (W = [.cap (carriedPlace m' i side a y)] ∨ W = [.cup (carriedPlace m' i side a y)]) := by
    rintro y W (h | ⟨hy, h⟩)
    · exact .inl h
    · exact .inr ⟨.inl hy, by simpa [carriedPlace, hy, hne] using h⟩
  refine ⟨Ml, Ml, hs, hsum, rfl, fun l hl => ?_, fun l hl hlT => ?_⟩
  · rw [hs.lowerBundles_carried (isSlidDoubling_pushOffStrands hne side) hcol hname
      (W := M.straddleBelow c a x e) ha hl fun P y A B hy hA hB => ⟨?_,
        hshape (straddle_word M hx hst hy a).1⟩, hsum]
    · simp only [TangleMarking.straddleLower, hJ]
    · exact (hcfg.lower l (by rw [hJ]; exact hl)).2.2 P y A B hy hA
        (by rw [hJ, ← hsum]; exact hB)
  · rw [hs.upperBundles_carried (isSlidDoubling_pushOffStrands hne side) hcol hname
      (W := M.straddleAbove c a x e) ha hl hlT fun P y A B hy hA hB => ⟨?_,
        hshape (straddle_word M hx hst hy a).2⟩, hsum]
    · simp only [TangleMarking.straddleUpper, hJ]
    · exact (hcfg.upper l (by rw [hJ]; exact hl) hlT).2.2 P y A B hy
        (by rw [hJ, ← hsum]; exact hA) hB

omit F hi hJ hcol hst hx ha hinside hlayers in
/-- A tower of a state of the first phase has one block. -/
theorem markState_unique {Ml Mu Ml' Mu' : List (List ℕ)} {qf : ℕ → ℤ}
    {f f' : ℕ × ℕ → ℕ → ℕ} {ν ν' : ℕ × ℕ → ℕ}
    (hs : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ (cableBase m)
        (cableBase m')
      (grownMultiplicity T'.layers m' (markPieces M i c side j₀ d path x e)) a qf f ν
      (fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers) l)) (fun l => qf
          ((blockBottom (pushOffStrands i (some c) side false) T.layers) l + 2)) Ml Mu)
    (hs' : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ (cableBase m)
        (cableBase m')
      (grownMultiplicity T'.layers m' (markPieces M i c side j₀ d path x e)) a qf f' ν'
      (fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers) l)) (fun l => qf
          ((blockBottom (pushOffStrands i (some c) side false) T.layers) l + 2)) Ml' Mu') :
    Ml = Ml' ∧ Mu = Mu' :=
  ⟨split_rows_unique hs.above_lower.1 hs'.above_lower.1
      (hs.above_lower.2.symm.trans hs'.above_lower.2),
    split_rows_unique hs.below_upper.1 hs'.below_upper.1
      (hs.below_upper.2.symm.trans hs'.below_upper.2)⟩

omit hinside in
/-- **A state of the first phase**: its junctions, and the band in its middle. -/
theorem markState_spec {Ml Mu : List (List ℕ)}
    (hs : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ (cableBase m)
        (cableBase m')
      (grownMultiplicity T'.layers m' (markPieces M i c side j₀ d path x e)) a qf
      (laneMultiplicity (pushOffStrands i (some c) side false) T.layers path
        (grownMultiplicity T'.layers m' (markPieces M i c side j₀ d path x e)))
      (M.reachedMultiplicity m c x) (fun l => qf ((blockBottom (pushOffStrands i (some c) side
          false) T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
          T.layers) l + 2)) Ml Mu)
    (hB : qf ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 1) = 0) :
    let β := M.levelBand i (min posZ posW) (m i) (m c) (m c)
    let γ : TowerStage := (0, 0, (M.passRows m c a (min posZ posW) x e).middle β)
    Ml.map List.sum = M.straddleMid m c x e ∧ Mu = Ml ∧
    (∀ l ≤ j₀, hs.lowerBundles l = M.straddleLower m c a x e l) ∧
    (∀ l, j₀ ≤ l → l ≤ T.layers.length → hs.upperBundles l = M.straddleUpper m c a x e l) ∧
    IsStageBlock (sideTops (hs.lowerBundles j₀)).sum (sideBottoms (hs.upperBundles j₀)).sum
      [γ] hs.middle ∧ blockShift [γ] hs.middle = 0 ∧
    middleTower T.layers (cableBase m) (M.reachedMultiplicity m c x) hs.lowerBundles
        (fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers) l)) γ
            hs.upperBundles (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
            T.layers) l + 2)) j₀ =
      M.straddledTower m c a (min posZ posW) x e (fun l => qf ((blockBottom (pushOffStrands i
          (some c) side false) T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c)
          side false) T.layers) l + 2)) 0 β := by
  intro β γ
  obtain ⟨Ml₀, Mu₀, hs₀, hsum, hMu, hlow, hupp⟩ :=
    F.exists_markState M hi hJ hcol hst hx ha hlayers hs.inside
  obtain ⟨rfl, rfl⟩ := markState_unique M hs hs₀
  have hR := F.isSlidReach_mark M hst
  have hW := F.colour_slid hcol
  have hsite := F.isBandSite_slid M hi hJ (m₁ := m) (a₁ := a) (by rwa [hW])
  obtain ⟨k₁, k₂⟩ := hR.grown_turns m'
  have hμ : ∀ t, grownMultiplicity T'.layers m' (markPieces M i c side j₀ d path x e)
      ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 1, t) =
      grownMultiplicity T'.layers m' (markPieces M i c side j₀ d path x e) ((blockBottom
          (pushOffStrands i (some c) side false) T.layers) j₀, t) := fun t => by
    rcases eq_or_ne t d with rfl | ht
    · rw [k₁, k₂]
    · exact hR.grown_band m' ht
  have hpos : posW = (min posZ posW) ∨ posW = (min posZ posW) + 1 := by
    have := F.positions
    omega
  have hN : (Ml.map List.sum)[posW]? = some (m i) := by
    rw [hsum, getElem?_straddleMid M (by rw [hJ]; exact F.w_at), hJ]
    have := hsite.midMultiplicity_site hst hpos w.1
    rw [hJ] at this
    rw [this, F.w_eq]
    rfl
  obtain ⟨hblock, hd, -, -⟩ := F.isStageBlock_band hs hμ M hi hN
  obtain ⟨el, -⟩ := hsite.midBelow_eq_midAbove (x := x) (e := e)
  have eo : ((Ml.map List.sum).take (min posZ posW)).sum =
      (sideTops (M.passRows m c a (min posZ posW) x e).lowLeft).sum := by
    rw [show (sideTops (M.passRows m c a (min posZ posW) x e).lowLeft).sum =
      ((M.midBelow m c x e).take (min posZ posW)).sum by
        rw [← hsite.tops_passLower hst]
        simp [TangleMarking.passRows, List.map_take], hsum]
    cases hu : M.runsUp (M.point c) <;> simp [TangleMarking.straddleMid, hu, el]
  have eγ : γ = ((0, qf ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 1),
      (M.levelBand i (min posZ posW) (m i)
      (grownMultiplicity T'.layers m' (markPieces M i c side j₀ d path x e) ((blockBottom
          (pushOffStrands i (some c) side false) T.layers) j₀, d))
      (grownMultiplicity T'.layers m' (markPieces M i c side j₀ d path x e) ((blockBottom
          (pushOffStrands i (some c) side false) T.layers) j₀, d))).map
        (PlanarPiece.move ((Ml.map List.sum).take (min posZ posW)).sum)) : TowerStage) := by
    simp only [γ, β, hB, k₁, eo, PassRows.middle, hW]
    simp [cableBase]
  refine ⟨hsum, hMu, hlow, hupp, eγ ▸ hblock, eγ ▸ hd, ?_⟩
  have hlt := hs.lt
  simp only [TangleMarking.straddledTower, middleTower, hJ]
  congr 1
  · exact take_stateTower_congr hlt.le (fun l hl => hlow l hl) (fun _ _ => rfl) fun _ _ _ => rfl
  · congr 1
    rw [drop_stateTower hlt.le, drop_stateTower hlt.le]
    refine List.flatMap_congr fun l hl => stateLevel_congr ?_ rfl fun _ => rfl
    obtain ⟨h₁, h₂⟩ := List.mem_range'_1.1 hl
    exact hupp l h₁ (by omega)

end BandFrame

/-! ### Refinements -/

namespace BandFrame

variable {k : Type} [Field k] {T T' : FramedTangle r u v} {i c : Fin r} {side : Bool} {j₀ d : ℕ}
  {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r} {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i (some c) side false j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW)) (hJ : M.point c = (j₀, posZ))
  {m m' : Fin r → ℕ}
  (hcol : ∀ y : TangleStrand r,
    cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i (some c) side false y))
  {a : ℕ} (ha : a ≤ m' c)

/-- **The refinement of a state of the first phase**: from the state with the cup at the mark of
the slid component to the cable of the band sum with the segments passed grown. -/
def IsMarkCut (_ : BandFrame T T' i (some c) side false j₀ d path z w posZ posW placeZ placeY)
    (qf : ℕ → ℤ) (m' : Fin r → ℕ) (a : ℕ) (x : ℕ) (e : Bool) (h : M.IsBandSite m c a (min posZ
        posW))
    (hst : IsPassState (M.path c).length x e)
    {hβ : IsPlanarWord (M.siteOffset m c ((min posZ posW) + 2) - M.siteOffset m c (min posZ posW))
      (M.siteOffset m c ((min posZ posW) + 2) - M.siteOffset m c (min posZ posW)) (M.levelBand i
          (min posZ posW) (m i) (m c) (m c))}
    {S : List TowerStage} {hS : towerAfter u.length S = v.length}
    (θ : h.straddledArrow k hst (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
        T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers)
        l + 2)) 0 hβ ⟶
      towerArrow k u.length S hS) : Prop :=
  ∃ mid Ml Mu, ∃ hs : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ (cableBase
      m) (cableBase m')
      (grownMultiplicity T'.layers m' (markPieces M i c side j₀ d path x e)) a qf
      (laneMultiplicity (pushOffStrands i (some c) side false) T.layers path
        (grownMultiplicity T'.layers m' (markPieces M i c side j₀ d path x e)))
      (M.reachedMultiplicity m c x) (fun l => qf ((blockBottom (pushOffStrands i (some c) side
          false) T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
          T.layers) l + 2)) Ml Mu,
    IsRefinement u.length (stateStage T.layers (cableBase m) hs.lowerBundles
        (fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers) l)) 0) []
      (hs.items ((0, 0, (M.passRows m c a (min posZ posW) x e).middle
        (M.levelBand i (min posZ posW) (m i) (m c) (m c))) : TowerStage)) θ

include F hi hJ hcol ha

/-- **The refinements exist.** -/
theorem exists_isMarkCut {x : ℕ} {e : Bool} (hx : 1 ≤ x)
    (hst : IsPassState (M.path c).length x e) {qf : ℕ → ℤ}
    (hinside : ∀ l L, T.layers[l]? = some L → ∀ k, 0 < k → k < (laneBlock (pushOffStrands i (some
        c) side false) L).length →
      qf (pushedBottom (pushOffStrands i (some c) side false) T.layers j₀ 2 l + k) = 0)
    (hB : qf ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 1) = 0) (h :
        M.IsBandSite m c a (min posZ posW))
    (hβ : IsPlanarWord (M.siteOffset m c ((min posZ posW) + 2) - M.siteOffset m c (min posZ posW))
      (M.siteOffset m c ((min posZ posW) + 2) - M.siteOffset m c (min posZ posW)) (M.levelBand i
          (min posZ posW) (m i) (m c) (m c)))
    {S : List TowerStage} {hS : towerAfter u.length S = v.length}
    (hSeq : S = levelTower u T'.layers (cableBase m')
      (grownMultiplicity T'.layers m' (markPieces M i c side j₀ d path x e)) a qf) :
    ∃ θ : h.straddledArrow k hst (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
        T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers)
        l + 2)) 0 hβ ⟶
      towerArrow k u.length S hS, IsIso θ ∧ F.IsMarkCut M qf m' a x e h hst θ := by
  subst hSeq
  obtain ⟨mid, hmid, -, hlayers⟩ := F.layers
  rw [← hmid] at hinside
  obtain ⟨Ml, Mu, hs, -⟩ := F.exists_markState M hi hJ hcol hst hx ha hlayers hinside
  obtain ⟨-, -, -, -, hγ, hd, et⟩ := F.markState_spec M hi hJ hcol hst hx ha hlayers hs hB
  obtain ⟨θ, hθ⟩ := hs.exists_isRefinement (k := k) hγ hd
    (et.symm ▸ h.towerAfter_straddledTower hst hβ _ _ _) hS
  obtain ⟨θ', h₁, h₂⟩ := hθ.exists_of_eq (hS' := h.towerAfter_straddledTower hst hβ _ _ _)
    (hT' := hS) et rfl
  exact ⟨θ', h₁, mid, Ml, Mu, hs, h₂⟩

variable {qf : ℕ → ℤ} (hB : qf (blockBottom (pushOffStrands i (some c) side false) T.layers j₀
    + 1) = 0) {h : M.IsBandSite m c a (min posZ posW)}
  {hβ : IsPlanarWord (M.siteOffset m c (min posZ posW + 2) - M.siteOffset m c (min posZ posW))
    (M.siteOffset m c (min posZ posW + 2) - M.siteOffset m c (min posZ posW))
    (M.levelBand i (min posZ posW) (m i) (m c) (m c))}
  {x : ℕ}

include hB

/-- **Moves along a chain** of the slid component are a scalar times the slide. -/
theorem exists_eq_smul_markChain (hx : 1 ≤ x) (hxL : x < (M.path c).length)
    {hst : IsPassState (M.path c).length x true}
    {hst' : IsPassState (M.path c).length (x + 1) false}
    {P : ℕ → List TowerStage} {hP : ∀ p, towerAfter u.length (P p) = v.length}
    {G : ∀ p, towerArrow k u.length (P p) (hP p) ⟶ towerArrow k u.length (P (p + 1)) (hP (p + 1))}
    {n : ℕ} {lev : ℕ → ℕ}
    (hG : ∀ p < n, IsStageMove (2 * lev p) (P p) (P (p + 1)) (hP p) (hP (p + 1)) (G p) ∧
      ∃ t ∈ path ((M.path c)[x]) 0, lev p = t.1)
    {θ : h.straddledArrow k hst (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
        T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers)
        l + 2)) 0 hβ ⟶
      towerArrow k u.length (P 0) (hP 0)}
    {θ' : h.straddledArrow k hst' (fun l => qf ((blockBottom (pushOffStrands i (some c) side
        false) T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
        T.layers) l + 2)) 0 hβ ⟶
      towerArrow k u.length (P n) (hP n)}
    (hθ : F.IsMarkCut M qf m' a x true h hst θ)
    (hθ' : F.IsMarkCut M qf m' a (x + 1) false h hst' θ')
    {f : h.straddledArrow k hst (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
        T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers)
        l + 2)) 0 hβ ⟶
      h.straddledArrow k hst' (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
          T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
          T.layers) l + 2)) 0 hβ}
    (hf : IsFreeLift (if M.stepLevel c x < (M.point c).1 then 2 * M.stepLevel c x
      else 2 * M.stepLevel c x + 2) 3 f) :
    ∃ c' : k, θ ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
      c' • (f ≫ θ') := by
  obtain ⟨mid, Ml, Mu, hs, hr⟩ := hθ
  obtain ⟨mid', Ml', Mu', hs', hr'⟩ := hθ'
  obtain rfl : mid = mid' := List.append_cancel_left
    (List.append_cancel_right (hs.layers.symm.trans hs'.layers))
  obtain ⟨hmid, -⟩ := F.mid_spec hs.layers
  obtain ⟨-, -, -, -, hγ, -, -⟩ := F.markState_spec M hi hJ hcol hst hx ha hs.layers hs hB
  have hP' : IsPushedLanes (pushOffStrands i (some c) side false) u T.layers T'.layers j₀
      mid.length path := hmid ▸ F.lanes
  have hne := F.slid_ne'
  obtain ⟨σ, hσ, hc, -, -⟩ := M.exists_pathSegment c hxL
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 hσ
  rw [M.stepLevel_eq hxL] at hf
  simp only [hJ] at hf
  set i₀ := ((M.path c)[x]).1
  have hit : i₀ < T.layers.length := (List.getElem?_eq_some_iff.1 hl).1
  obtain ⟨-, -, -, eγ⟩ := TangleMarking.IsBandSite.middle_slide (M := M) (m := m) (a := a)
    (P₀ := min posZ posW) hxL (M.levelBand i (min posZ posW) (m i) (m c) (m c))
  rw [eγ h] at hr'
  have hcarry : ∀ {y : ℕ} {e : Bool}, IsPassState (M.path c).length y e →
      CarriesPairs T'.layers m' a (markPieces M i c side j₀ d path y e) := fun hy =>
    carriesPairs_of_name ha fun t ht τ hτ => by
      obtain ⟨τ', hτ', e'⟩ := (F.isSlidReach_mark M hy).name t ht
      rwa [Option.some.inj (hτ.symm.trans hτ')]
  have hlev : ∀ t ∈ path ((M.path c)[x]) 0,
      pushedBottom (pushOffStrands i (some c) side false) T.layers j₀ mid.length i₀ ≤ t.1 ∧
        t.1 < (blockBottom (pushOffStrands i (some c) side false) T.layers) (i₀ + 1) + if i₀ < j₀
            then 0 else mid.length :=
    fun t ht => hP'.level _ σ 0 hσ (by simp [pushOffStrands, hc, hne]) t ht
  have hν : ∀ b t, b ≠ i₀ → M.reachedMultiplicity m c x (b, t) =
      M.reachedMultiplicity m c (x + 1) (b, t) := fun b t hb => by
    simp only [TangleMarking.reachedMultiplicity,
      TangleMarking.mem_take_succ_iff hxL (show ((b, t) : ℕ × ℕ).1 ≠ i₀ from hb)]
  have hC : ∀ b t, ((b, t) ∉ path ((M.path c)[x]) 0) →
      ((b, t) ∈ markPieces M i c side j₀ d path x true ↔
        (b, t) ∈ markPieces M i c side j₀ d path (x + 1) false) := fun b t hb => by
    simp only [markPieces, (passedPieces_succ hxL).1, List.mem_append]
    exact ⟨.inl, fun h' => h'.resolve_right hb⟩
  rcases Nat.lt_or_ge i₀ j₀ with g | g
  · rw [if_pos (show ((M.path c)[x]).1 < j₀ from g)] at hf
    exact IsPushedState.exists_eq_smul_grownLower hP' hs hs' (lev := lev) (hcarry hst)
      (hcarry hst') g
      (fun b t hb => hC b t fun ht => by
        have := hlev _ ht
        simp only [pushedBottom, g, if_true] at this
        omega)
      hν (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl rfl hγ hr hr' hf fun p hp => by
        obtain ⟨hm, t, ht, et⟩ := hG p hp
        have := hlev _ ht
        simp only [pushedBottom, g, if_true] at this
        exact ⟨by omega, by omega, hm⟩
  · rw [if_neg (show ¬ ((M.path c)[x]).1 < j₀ from g.not_gt)] at hf
    exact IsPushedState.exists_eq_smul_grownUpper hP' hs hs' (lev := lev) g hit
      (fun b t hb => hC b t fun ht => by
        have := hlev _ ht
        simp only [pushedBottom, g.not_gt, if_false] at this
        omega)
      hν (fun _ _ _ => rfl) rfl (fun _ _ _ => rfl) hγ hr hr' hf fun p hp => by
        obtain ⟨hm, t, ht, et⟩ := hG p hp
        have := hlev _ ht
        simp only [pushedBottom, g.not_gt, if_false] at this
        exact ⟨by omega, by omega, hm⟩

/-- **Moves over a bridge** of the slid component are a scalar times the step across the cut. -/
theorem exists_eq_smul_markBridge (hx : 1 ≤ x) (hxL : x ≤ (M.path c).length)
    {hst : IsPassState (M.path c).length x false} {hst' : IsPassState (M.path c).length x true}
    {P : ℕ → List TowerStage} {hP : ∀ p, towerAfter u.length (P p) = v.length}
    {G : ∀ p, towerArrow k u.length (P p) (hP p) ⟶ towerArrow k u.length (P (p + 1)) (hP (p + 1))}
    {n : ℕ} {lev : ℕ → ℕ}
    (hG : ∀ p < n, IsStageMove (2 * lev p) (P p) (P (p + 1)) (hP p) (hP (p + 1)) (G p) ∧
      (lev p = (blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ ∨ lev p =
          (blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 1))
    {θ : h.straddledArrow k hst (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
        T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers)
        l + 2)) 0 hβ ⟶
      towerArrow k u.length (P 0) (hP 0)}
    {θ' : h.straddledArrow k hst' (fun l => qf ((blockBottom (pushOffStrands i (some c) side
        false) T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
        T.layers) l + 2)) 0 hβ ⟶
      towerArrow k u.length (P n) (hP n)}
    (hθ : F.IsMarkCut M qf m' a x false h hst θ) (hθ' : F.IsMarkCut M qf m' a x true h hst' θ')
    {f : h.straddledArrow k hst (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
        T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers)
        l + 2)) 0 hβ ⟶
      h.straddledArrow k hst' (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
          T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
          T.layers) l + 2)) 0 hβ}
    (hf : IsFreeLift (2 * (M.point c).1) 3 f) :
    ∃ c' : k, θ ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
      c' • (f ≫ θ') := by
  obtain ⟨mid, Ml, Mu, hs, hr⟩ := hθ
  obtain ⟨mid', Ml', Mu', hs', hr'⟩ := hθ'
  obtain rfl : mid = mid' := List.append_cancel_left
    (List.append_cancel_right (hs.layers.symm.trans hs'.layers))
  obtain ⟨hmid, -⟩ := F.mid_spec hs.layers
  obtain ⟨-, -, -, -, hγ, hd, -⟩ := F.markState_spec M hi hJ hcol hst hx ha hs.layers hs hB
  obtain ⟨-, -, -, -, hγ', hd', -⟩ := F.markState_spec M hi hJ hcol hst' hx ha hs.layers hs' hB
  simp only [hJ] at hf
  have hP' : IsPushedLanes (pushOffStrands i (some c) side false) u T.layers T'.layers j₀
      mid.length path := hmid ▸ F.lanes
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  refine IsPushedState.exists_eq_smul_grownCut hP' hs hs' (lev := lev) ?_ rfl (fun _ _ => rfl)
    (fun _ _ => rfl) hγ hγ' (hd.trans hd'.symm) hr hr' hf fun p hp => ?_
  · intro b t hb
    simp only [markPieces, (passedPieces_succ (show y < (M.path c).length by omega)).2,
      List.mem_append]
    refine ⟨.inl, fun h' => h'.resolve_right fun ht => ?_⟩
    obtain ⟨τ, -, -, hcol'⟩ := mem_laneBridge ht
    have := (mem_bandColumn hcol').2.2.1
    omega
  · obtain ⟨hm, hb⟩ := hG p hp
    exact ⟨by omega, by omega, hm⟩

/-- **The first phase**: the moves between the state after the first chain and the one after a
later chain are a scalar times the chain of slides and steps. -/
theorem exists_eq_smul_markWay
    (hinside : ∀ l L, T.layers[l]? = some L → ∀ k, 0 < k → k < (laneBlock (pushOffStrands i (some
        c) side false) L).length →
      qf (pushedBottom (pushOffStrands i (some c) side false) T.layers j₀ 2 l + k) = 0)
    {hst : IsPassState (M.path c).length 1 false} :
    ∀ {y : ℕ} {hst' : IsPassState (M.path c).length y false}
      {χ : h.straddledArrow k hst (fun l => qf ((blockBottom (pushOffStrands i (some c) side
          false) T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
          T.layers) l + 2)) 0 hβ ⟶
        h.straddledArrow k hst' (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
            T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
            T.layers) l + 2)) 0 hβ},
      h.IsStraddledChain k hβ y χ →
      ∀ {Wy : List (ℕ × ℕ)}, markPieces M i c side j₀ d path y false <+: Wy →
      ∀ {P : ℕ → List TowerStage} {hP : ∀ p, towerAfter u.length (P p) = v.length}
        {G : ∀ p, towerArrow k u.length (P p) (hP p) ⟶
          towerArrow k u.length (P (p + 1)) (hP (p + 1))} {n : ℕ},
      (markPieces M i c side j₀ d path 1 false).length + n =
        (markPieces M i c side j₀ d path y false).length →
      (∀ p ≤ n, P p = levelTower u T'.layers (cableBase m') (grownMultiplicity T'.layers m'
        (Wy.take ((markPieces M i c side j₀ d path 1 false).length + p))) a qf) →
      (∀ p < n, IsStageMove (2 * ((Wy[(markPieces M i c side j₀ d path 1 false).length
        + p]?).getD (0, 0)).1) _ _ (hP p) (hP (p + 1)) (G p)) →
      ∀ {θ : h.straddledArrow k hst (fun l => qf ((blockBottom (pushOffStrands i (some c) side
          false) T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
          T.layers) l + 2)) 0 hβ ⟶
          towerArrow k u.length (P 0) (hP 0)}
        {θ' : h.straddledArrow k hst' (fun l => qf ((blockBottom (pushOffStrands i (some c) side
            false) T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
            T.layers) l + 2)) 0 hβ ⟶
          towerArrow k u.length (P n) (hP n)},
      F.IsMarkCut M qf m' a 1 false h hst θ → F.IsMarkCut M qf m' a y false h hst' θ' →
      ∃ c' : k, θ ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
        c' • (χ ≫ θ')
  | 0, _, _, hχ, _, _, _, _, _, _, _, _, _, _, _, _, _ => hχ.elim
  | 1, _, _, hχ, _, _, P, hP, G, n, hn, _, _, θ, θ', hθ, hθ' => by
    obtain rfl : n = 0 := by omega
    obtain rfl := hχ
    obtain ⟨mid, Ml, Mu, hs, hr⟩ := hθ
    obtain ⟨mid', Ml', Mu', hs', hr'⟩ := hθ'
    obtain rfl : mid = mid' := List.append_cancel_left
      (List.append_cancel_right (hs.layers.symm.trans hs'.layers))
    obtain ⟨rfl, rfl⟩ := markState_unique M hs hs'
    exact ⟨1, by
      rw [one_smul, seqComp, Category.comp_id, Category.id_comp]
      exact hr.unique hr'⟩
  | y + 2, hst', _, hχ, Wy, hW, P, hP, G, n, hn, hstates, hG, θ, θ', hθ, hθ' => by
    obtain ⟨s₁, s₂, ψ, t, f, hψ, -, ht, -, hf, rfl⟩ := hχ
    have hlt : y + 1 < (M.path c).length := by simpa [IsPassState] using s₂
    have e₂ : markPieces M i c side j₀ d path (y + 1) true =
        markPieces M i c side j₀ d path (y + 1) false ++
          laneBridge T.layers j₀ (bandColumn (pushOffStrands i (some c) side false) u T.layers j₀
              d 0) (M.path c)[y] := by
      simp only [markPieces, (passedPieces_succ (show y < (M.path c).length by omega)).2]
    have e₃ : markPieces M i c side j₀ d path (y + 2) false =
        markPieces M i c side j₀ d path (y + 1) true ++ path (M.path c)[y + 1] 0 := by
      simp only [markPieces, (passedPieces_succ hlt).1]
    set A := (markPieces M i c side j₀ d path 1 false).length
    set L₁ := (markPieces M i c side j₀ d path (y + 1) false).length
    have hW₂ : markPieces M i c side j₀ d path (y + 1) true <+: Wy :=
      (List.IsPrefix.trans ⟨_, e₃.symm⟩ hW)
    have hW₁ : markPieces M i c side j₀ d path (y + 1) false <+: Wy :=
      (List.IsPrefix.trans ⟨_, e₂.symm⟩ hW₂)
    have hA : A ≤ L₁ := by
      exact (markPieces_one_prefix (M := M) (i := i) (side := side) (j₀ := j₀)
        (d := d) (path := path) (y := y + 1) (by omega) hlt.le).length_le
    obtain ⟨n₁, hn₁⟩ := Nat.exists_eq_add_of_le hA
    obtain ⟨n₂, hn₂⟩ : ∃ n₂, n₂ =
        (laneBridge T.layers j₀ (bandColumn (pushOffStrands i (some c) side false) u T.layers j₀ d
            0) (M.path c)[y]).length := ⟨_, rfl⟩
    obtain ⟨n₃, hn₃⟩ : ∃ n₃, n₃ = (path (M.path c)[y + 1] 0).length := ⟨_, rfl⟩
    obtain rfl : n = n₁ + (n₂ + n₃) := by
      simp only [e₃, e₂, List.length_append] at hn
      omega
    have elem : ∀ {Q C : List (ℕ × ℕ)}, Q ++ C <+: Wy → ∀ p, p < C.length →
        ((Wy[Q.length + p]?).getD (0, 0)) ∈ C := by
      rintro Q C ⟨D, rfl⟩ p hp
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem hp, Option.getD_some]
      exact List.getElem_mem _
    have hin := hinside
    obtain ⟨θ₁, -, hθ₁⟩ := F.exists_isMarkCut (k := k) M hi hJ hcol ha (by omega) s₁ hin hB h hβ
      (hS := hP n₁) (by
        rw [hstates n₁ (by omega), ← hn₁, ← List.prefix_iff_eq_take.1 hW₁])
    obtain ⟨θ₂, -, hθ₂⟩ := F.exists_isMarkCut (k := k) M hi hJ hcol ha (by omega) s₂ hin hB h hβ
      (hS := hP (n₁ + n₂)) (by
        rw [hstates (n₁ + n₂) (by omega), show A + (n₁ + n₂) =
          (markPieces M i c side j₀ d path (y + 1) true).length by
            simp only [e₂, List.length_append]; omega,
          ← List.prefix_iff_eq_take.1 hW₂])
    obtain ⟨c₁, q₁⟩ := exists_eq_smul_markWay hinside (y := y + 1) hψ hW₁ hn₁.symm
      (fun p hp => hstates p (by omega)) (fun p hp => hG p (by omega)) hθ hθ₁
    obtain ⟨c₂, q₂⟩ := F.exists_eq_smul_markBridge M hi hJ hcol ha hB (by omega) hlt.le
      (P := fun p => P (n₁ + p)) (hP := fun p => hP (n₁ + p)) (G := fun p => G (n₁ + p))
      (n := n₂) (lev := fun p => ((Wy[L₁ + p]?).getD (0, 0)).1)
      (fun p hp => by
        refine ⟨?_, ?_⟩
        · rw [show L₁ + p = A + (n₁ + p) by omega]
          exact hG (n₁ + p) (by omega)
        · obtain ⟨τ, -, -, hcol'⟩ := mem_laneBridge (elem (e₂ ▸ hW₂) p (by omega))
          exact (mem_bandColumn hcol').2.2.1)
      (θ := θ₁) (θ' := θ₂) hθ₁ hθ₂ ht
    obtain ⟨c₃, q₃⟩ := F.exists_eq_smul_markChain M hi hJ hcol ha hB (by omega) hlt
      (P := fun p => P (n₁ + (n₂ + p))) (hP := fun p => hP (n₁ + (n₂ + p)))
      (G := fun p => G (n₁ + (n₂ + p))) (n := n₃)
      (lev := fun p => ((Wy[(markPieces M i c side j₀ d path (y + 1) true).length
        + p]?).getD (0, 0)).1)
      (fun p hp => by
        refine ⟨?_, _, elem (e₃ ▸ hW) p (by omega), rfl⟩
        rw [show (markPieces M i c side j₀ d path (y + 1) true).length + p = A + (n₁ + (n₂ + p)) by
          simp only [e₂, List.length_append]; omega]
        exact hG (n₁ + (n₂ + p)) (by omega))
      (θ := θ₂) (θ' := θ') hθ₂ hθ' hf
    refine ⟨c₁ * c₂ * c₃, ?_⟩
    rw [seqComp_add (X := fun p => towerArrow k u.length (P p) (hP p)) G n₁,
      seqComp_add (X := fun p => towerArrow k u.length (P (n₁ + p)) (hP (n₁ + p)))
        (fun p => G (n₁ + p)) n₂, ← Category.assoc θ, q₁, Linear.smul_comp, Category.assoc,
      ← Category.assoc θ₁, q₂, Linear.smul_comp, Linear.comp_smul, Category.assoc,
      q₃, Linear.comp_smul, Linear.comp_smul, smul_smul, smul_smul, Category.assoc, Category.assoc,
      mul_assoc]

end BandFrame

end FoamCat

end
