/-
The entries to the two phases of an annulus of the slid component.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.MarkTransport
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.TopCut
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StraightItems

/-!
# Entries to the phases of an annulus of the slid component

Along the first chain of the slid component the moves of its annulus are a scalar times a map
from the straight state to the first state with the cup at the mark.  Over the turn of the band
they are a scalar times a map from the last such state to the first state on the detour.

## Main results

* `FoamCat.BandFrame.exists_eq_smul_markStarts`: **the first chain**, either way.
* `FoamCat.BandFrame.exists_eq_smul_markStart`: **into the first phase**.
* `FoamCat.BandFrame.exists_eq_smul_slidEntry`: **into the detour**.
* `FoamCat.BandFrame.exists_eq_smul_slidEntryBack`: **out of the detour**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

namespace BandFrame

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v}
  {i c : Fin r} {side : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)}
  {z w : TangleStrand r} {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i (some c) side false j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW)) (hJ : M.point c = (j₀, posZ))
  {m m' : Fin r → ℕ}
  (hcol : ∀ y : TangleStrand r, cableBase m y.1 = cabledWidth (cableBase m') ((pushOffStrands i
      (some c) side false) y))
  {a : ℕ} (ha : a ≤ m' c) {qf : ℕ → ℤ} (hB : qf ((blockBottom (pushOffStrands i (some c) side
      false) T.layers) j₀ + 1) = 0)
  {h : M.IsBandSite m c a (min posZ posW)}
  {hβ : IsPlanarWord (M.siteOffset m c (min posZ posW + 2) - M.siteOffset m c (min posZ posW))
    (M.siteOffset m c (min posZ posW + 2) - M.siteOffset m c (min posZ posW))
    (M.levelBand i (min posZ posW) (m i) (m c) (m c))}
  {P : ℕ → List TowerStage} {hP : ∀ p, towerAfter u.length (P p) = v.length}
  {G : ∀ p, towerArrow k u.length (P p) (hP p) ⟶ towerArrow k u.length (P (p + 1)) (hP (p + 1))}
  {n : ℕ} {lev : ℕ → ℕ} {S : List TowerStage} {hS : towerAfter u.length S = v.length}

include F hi hJ hcol ha hB

/-- **The first chain of the slid component**, either way: its moves, between a straight state
with the shifts `qg` and that after the first segment with the shifts `qf`, are a scalar times a
map in the window of that segment. -/
theorem exists_eq_smul_markStarts {qg : ℕ → ℤ}
    (hqg : ∀ y, y ≠ (blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + (if
        (((M.path c)[0]?).getD (0, 0)).1 < j₀ then 0 else 2) →
      qg y = qf y)
    {mid : List (TangleLayer r)} {a₁ : ℕ} {f₁ : ℕ × ℕ → ℕ → ℕ} {ν₁ : ℕ × ℕ → ℕ}
    {Ml₁ Mu₁ : List (List ℕ)}
    (hA : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ (cableBase m)
        (cableBase m')
      (grownMultiplicity T'.layers m' []) a₁ qg f₁ ν₁ (fun l => qg ((blockBottom (pushOffStrands i
          (some c) side false) T.layers) l))
      (fun l => qg ((blockBottom (pushOffStrands i (some c) side false) T.layers) l + 2)) Ml₁ Mu₁)
    (hf₁ : ∀ s σ, segmentAt T.layers s = some σ → ∀ l z₀, l < ((pushOffStrands i (some c) side
        false) σ.strand).length →
      ((pushOffStrands i (some c) side false) σ.strand)[laneIndex ((pushOffStrands i (some c) side
          false) σ.strand).length σ.strand.2 l]? = some z₀ →
      f₁ s l = cableBase m' z₀.1)
    (hG : ∀ p < n, IsStageMove (2 * lev p) (P p) (P (p + 1)) (hP p) (hP (p + 1)) (G p) ∧
      ∃ t ∈ path (((M.path c)[0]?).getD (0, 0)) 0, lev p = t.1)
    {hst : IsPassState (M.path c).length 1 false} :
    (∀ {θA : towerArrow k u.length S hS ⟶ towerArrow k u.length (P 0) (hP 0)},
      IsRefinement u.length (stateStage T.layers (cableBase m) hA.lowerBundles
          (fun l => qg ((blockBottom (pushOffStrands i (some c) side false) T.layers) l)) 0) []
        (hA.items ((0, 0, (M.passRows m c a (min posZ posW) 1 false).middle
          (M.levelBand i (min posZ posW) (m i) (m c) (m c))) : TowerStage)) θA →
      ∀ {θ' : h.straddledArrow k hst (fun l => qf ((blockBottom (pushOffStrands i (some c) side
          false) T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
          T.layers) l + 2)) 0 hβ ⟶
          towerArrow k u.length (P n) (hP n)}, F.IsMarkCut M qf m' a 1 false h hst θ' →
      ∀ {f : towerArrow k u.length S hS ⟶
          h.straddledArrow k hst (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
              T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
              T.layers) l + 2)) 0 hβ},
        IsFreeLift (if M.stepLevel c 0 < (M.point c).1 then 2 * M.stepLevel c 0
          else 2 * M.stepLevel c 0 + 2) 3 f →
        ∃ c' : k, θA ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
          c' • (f ≫ θ')) ∧
    (∀ {θA : towerArrow k u.length S hS ⟶ towerArrow k u.length (P n) (hP n)},
      IsRefinement u.length (stateStage T.layers (cableBase m) hA.lowerBundles
          (fun l => qg ((blockBottom (pushOffStrands i (some c) side false) T.layers) l)) 0) []
        (hA.items ((0, 0, (M.passRows m c a (min posZ posW) 1 false).middle
          (M.levelBand i (min posZ posW) (m i) (m c) (m c))) : TowerStage)) θA →
      ∀ {θ' : h.straddledArrow k hst (fun l => qf ((blockBottom (pushOffStrands i (some c) side
          false) T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
          T.layers) l + 2)) 0 hβ ⟶
          towerArrow k u.length (P 0) (hP 0)}, F.IsMarkCut M qf m' a 1 false h hst θ' →
      ∀ {f : h.straddledArrow k hst (fun l => qf ((blockBottom (pushOffStrands i (some c) side
          false) T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
          T.layers) l + 2)) 0 hβ ⟶
          towerArrow k u.length S hS},
        IsFreeLift (if M.stepLevel c 0 < (M.point c).1 then 2 * M.stepLevel c 0
          else 2 * M.stepLevel c 0 + 2) 3 f →
        ∃ c' : k, θ' ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
          c' • (f ≫ θA)) := by
  obtain ⟨hmid, hev⟩ := F.mid_spec hA.layers
  have hP' : IsPushedLanes (pushOffStrands i (some c) side false) u T.layers T'.layers j₀
      mid.length path := hmid ▸ F.lanes
  have hne := F.slid_ne'
  have h0 : 0 < (M.path c).length := Nat.lt_of_succ_lt (M.one_lt_length_path c)
  obtain ⟨σ, hσ, hc, -, -⟩ := M.exists_pathSegment c h0
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 hσ
  obtain ⟨-, -, -, -, hup, hdown⟩ := M.mark_side c
  simp only [hJ] at hup hdown
  rw [M.stepLevel_eq h0] at hup hdown ⊢
  simp only [List.getElem?_eq_getElem h0, Option.getD_some] at hqg hG
  simp only [hJ]
  set i₀ := ((M.path c)[0]).1
  have hit : i₀ < T.layers.length := (List.getElem?_eq_some_iff.1 hl).1
  have hadj : i₀ + 1 = j₀ ∨ i₀ = j₀ := by
    cases hu : M.runsUp (j₀, posZ)
    exacts [Or.inl (hdown hu).symm, Or.inr (hup hu).symm]
  have hlt := hA.lt
  set qL : ℕ → ℤ := if i₀ < j₀ then fun l => qg ((blockBottom (pushOffStrands i (some c) side
      false) T.layers) l) else fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
      T.layers) l) with hqL
  set qU : ℕ → ℤ := if i₀ < j₀ then fun l => qf ((blockBottom (pushOffStrands i (some c) side
      false) T.layers) l + 2) else fun l => qg ((blockBottom (pushOffStrands i (some c) side
      false) T.layers) l + 2) with hqU
  have eL : ∀ l ≤ j₀, qg ((blockBottom (pushOffStrands i (some c) side false) T.layers) l) = qL l
      := fun l hl => by
    simp only [hqL]
    split_ifs with g
    · rfl
    · refine hqg _ ?_
      have := blockBottom_mono (D := (pushOffStrands i (some c) side false)) T.layers hl
      simp only [g, if_false]
      omega
  have eU : ∀ l, j₀ ≤ l → l ≤ T.layers.length → qg ((blockBottom (pushOffStrands i (some c) side
      false) T.layers) l + 2) = qU l := fun l hl _ => by
    simp only [hqU]
    split_ifs with g
    · refine hqg _ ?_
      have := blockBottom_mono (D := (pushOffStrands i (some c) side false)) T.layers hl
      simp only [g, if_true]
      omega
    · rfl
  obtain ⟨Ml, Mu, hs⟩ := hP'.exists_laneState (T := T) (T' := T') (m := m) (m' := m') (Js := [])
    (a := a) (qf := qg) (q := qL) (q' := qU) (ν := M.reachedMultiplicity m c 0) hA.doubling
    hA.ends hA.layers hA.mid_ne (hev _) hA.pos hlt (fun y => by rw [hcol]) (by simp [CarriesPairs])
    (fun _ _ _ _ _ _ _ _ _ => by simp) hA.inside eL
    (fun l hl hlT => by rw [hmid]; exact eU l hl hlT)
    fun s σ' hσ' => by rw [M.reachedMultiplicity_start, F.chainTotal_straight hcol]
  obtain ⟨-, -, eS, eI⟩ := hA.items_congr (m := m') (funext fun s => by simp) hs (fun _ => .rfl)
    (fun s σ' hσ' l hl => by
      have hz := List.getElem?_eq_getElem (laneIndex_lt σ'.strand.2 hl)
      rw [hf₁ s σ' hσ' l _ hl hz]
      simp [laneMultiplicity, hσ', hl, F.chainMultiplicity_straight m' hσ' rfl hl hz])
    eL eU ((0, 0, (M.passRows m c a (min posZ posW) 1 false).middle
      (M.levelBand i (min posZ posW) (m i) (m c) (m c))) : TowerStage)
  rw [eS, eI]
  have hlev : ∀ t ∈ path ((M.path c)[0]) 0,
      pushedBottom (pushOffStrands i (some c) side false) T.layers j₀ mid.length i₀ ≤ t.1 ∧
        t.1 < (blockBottom (pushOffStrands i (some c) side false) T.layers) (i₀ + 1) + if i₀ < j₀
            then 0 else mid.length :=
    fun t ht => hP'.level _ σ 0 hσ (by simp [pushOffStrands, hc, hne]) t ht
  have hν : ∀ b t, b ≠ i₀ → M.reachedMultiplicity m c 0 (b, t) =
      M.reachedMultiplicity m c 1 (b, t) := fun b t hb => by
    simp only [TangleMarking.reachedMultiplicity,
      TangleMarking.mem_take_succ_iff h0 (show ((b, t) : ℕ × ℕ).1 ≠ i₀ from hb)]
  have hC : ∀ b t, ((b, t) ∉ path ((M.path c)[0]) 0) →
      ((b, t) ∈ ([] : List (ℕ × ℕ)) ↔ (b, t) ∈ markPieces M i c side j₀ d path 1 false) :=
    fun b t hb => by simpa [markPieces, passedPieces, List.getElem?_eq_getElem h0] using hb
  have hcarry : CarriesPairs T'.layers m' a (markPieces M i c side j₀ d path 1 false) :=
    carriesPairs_of_name ha fun t ht τ hτ => by
      obtain ⟨τ', hτ', e'⟩ := (F.isSlidReach_mark M hst).name t ht
      rwa [Option.some.inj (hτ.symm.trans hτ')]
  have hjb := blockBottom_mono (D := (pushOffStrands i (some c) side false)) T.layers hlt.le
  have hlen := hs.length_layers
  rcases hadj with g | g
  · have g' : i₀ < j₀ := by omega
    have hb := blockBottom_mono (D := (pushOffStrands i (some c) side false)) T.layers (show i₀ +
        1 ≤ j₀ from g')
    rw [if_pos g']
    have hqf : ∀ y, y ≠ (blockBottom (pushOffStrands i (some c) side false) T.layers) i₀ → y ≠
        (blockBottom (pushOffStrands i (some c) side false) T.layers) (i₀ + 1) → qg y = qf y :=
        fun y _ hy => by
      refine hqg y ?_
      simp only [g', if_true]
      rw [← g]
      simpa using hy
    have hC' : ∀ b t, (b < (blockBottom (pushOffStrands i (some c) side false) T.layers) i₀ ∨
        (blockBottom (pushOffStrands i (some c) side false) T.layers) (i₀ + 1) ≤ b) →
        ((b, t) ∈ ([] : List (ℕ × ℕ)) ↔ (b, t) ∈ markPieces M i c side j₀ d path 1 false) :=
      fun b t hb => hC b t fun ht => by
        have := hlev _ ht
        simp only [pushedBottom, g', if_true] at this
        omega
    have hq : ∀ l, l ≠ i₀ → l ≠ i₀ + 1 →
        qL l = qf ((blockBottom (pushOffStrands i (some c) side false) T.layers) l) := by
      intro l hl hl'
      simp only [hqL, g', if_true]
      refine hqg _ ?_
      simp only [g', if_true, Nat.add_zero]
      rcases le_or_gt l T.layers.length with hlT | hlT
      · rcases Nat.lt_or_gt_of_ne (show l ≠ j₀ by omega) with e | e
        · exact (blockBottom_lt hA.doubling _ e hlt.le).ne
        · exact (blockBottom_lt hA.doubling _ e hlT).ne'
      · have := blockBottom_lt (D := (pushOffStrands i (some c) side false)) hA.doubling _ hlt
          le_rfl
        simp only [blockBottom, List.take_of_length_le hlT.le]
        simp only [blockBottom, List.take_of_length_le le_rfl] at this
        omega
    have hq0 : qL 0 = qf ((blockBottom (pushOffStrands i (some c) side false) T.layers) 0) := by
      simp only [hqL, g', if_true]
      refine hqg _ ?_
      simp only [g', if_true, Nat.add_zero]
      exact (blockBottom_lt hA.doubling _ hA.pos hlt.le).ne
    have hq' : qU = fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers) l +
        2) := by
      simp only [hqU, g', if_true]
    have hmoves : ∀ p < n, (blockBottom (pushOffStrands i (some c) side false) T.layers) i₀ ≤ lev
        p ∧
        lev p < (blockBottom (pushOffStrands i (some c) side false) T.layers) (i₀ + 1) ∧
        IsStageMove (2 * lev p) (P p) (P (p + 1)) (hP p) (hP (p + 1)) (G p) := by
      intro p hp
      obtain ⟨hm, t, ht, et⟩ := hG p hp
      have := hlev _ ht
      simp only [pushedBottom, g', if_true] at this
      exact ⟨by omega, by omega, hm⟩
    refine ⟨?_, ?_⟩
    · intro θA hθA θ' hθ' f hf
      obtain ⟨mid', Ml', Mu', hs', hr'⟩ := hθ'
      obtain rfl : mid = mid' := List.append_cancel_left
        (List.append_cancel_right (hA.layers.symm.trans hs'.layers))
      obtain ⟨-, -, -, -, hγ, -, -⟩ :=
        F.markState_spec M hi hJ hcol hst le_rfl ha hA.layers hs' hB
      obtain ⟨rfl, rfl⟩ := IsPushedState.middle_eq_of_grown hs hs'
        (fun t => hC' _ t (.inr (by omega))) fun b t hb' => hC' b t (.inr (by omega))
      have hmidle : hs.middle = hs'.middle := innerPairs_congr (by omega)
        (fun q hq t => grownMultiplicity_congr (hC' _ t (.inr (by omega))))
        fun q h₀ _ => hqf _ (by
          have := blockBottom_mono (D := (pushOffStrands i (some c) side false)) T.layers (show i₀
              ≤ j₀ by omega)
          omega) (by omega)
      refine IsPushedState.exists_eq_smul_grownLower hP' hs hs' (lev := lev) (by simp
          [CarriesPairs])
        hcarry g' hC' hν hqf hq hq0 hq' ?_ hθA hr' hf hmoves
      rw [(hs.lowerBundles_spec le_rfl).2.2.2.1, (hs.upperBundles_spec le_rfl hlt.le).2.2.1,
        hmidle]
      rw [(hs'.lowerBundles_spec le_rfl).2.2.2.1,
        (hs'.upperBundles_spec le_rfl hlt.le).2.2.1] at hγ
      simpa only [if_true] using hγ
    · intro θA hθA θ' hθ' f hf
      obtain ⟨mid', Ml', Mu', hs', hr'⟩ := hθ'
      obtain rfl : mid = mid' := List.append_cancel_left
        (List.append_cancel_right (hA.layers.symm.trans hs'.layers))
      obtain ⟨-, -, -, -, hγ, -, -⟩ :=
        F.markState_spec M hi hJ hcol hst le_rfl ha hA.layers hs' hB
      obtain ⟨rfl, rfl⟩ := IsPushedState.middle_eq_of_grown hs hs'
        (fun t => hC' _ t (.inr (by omega))) fun b t hb' => hC' b t (.inr (by omega))
      exact IsPushedState.exists_eq_smul_grownLower hP' hs' hs (lev := lev) hcarry
        (by simp [CarriesPairs]) g' (fun b t hb => (hC' b t hb).symm)
        (fun b t hb => (hν b t hb).symm) (fun y hy hy' => (hqf y hy hy').symm)
        (fun l hl hl' => (hq l hl hl').symm) hq0.symm hq'.symm hγ hr' hθA hf hmoves
  · have g' : ¬ i₀ < j₀ := by omega
    rw [if_neg g']
    have hb := blockBottom_mono (D := (pushOffStrands i (some c) side false)) T.layers (show j₀ ≤
        i₀ + 1 by omega)
    have eb : (blockBottom (pushOffStrands i (some c) side false) T.layers) i₀ = (blockBottom
        (pushOffStrands i (some c) side false) T.layers) j₀ := by rw [g]
    have hqf : ∀ y, y ≠ (blockBottom (pushOffStrands i (some c) side false) T.layers) i₀ +
        mid.length → y ≠ (blockBottom (pushOffStrands i (some c) side false) T.layers) (i₀ + 1) +
        mid.length → qg y = qf y :=
      fun y hy _ => by
        refine hqg y ?_
        simp only [g', if_false]
        rw [hmid, g] at hy
        exact hy
    have hC' : ∀ b t, (b < (blockBottom (pushOffStrands i (some c) side false) T.layers) i₀ +
        mid.length ∨ (blockBottom (pushOffStrands i (some c) side false) T.layers) (i₀ + 1) +
        mid.length ≤ b) →
        ((b, t) ∈ ([] : List (ℕ × ℕ)) ↔ (b, t) ∈ markPieces M i c side j₀ d path 1 false) :=
      fun b t hb => hC b t fun ht => by
        have := hlev _ ht
        simp only [pushedBottom, g', if_false] at this
        omega
    have hq : qL = fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers) l)
        := by
      simp only [hqL, g', if_false]
    have hq' : ∀ l, l ≠ i₀ → l ≠ i₀ + 1 →
        qU l = qf ((blockBottom (pushOffStrands i (some c) side false) T.layers) l + 2) := by
      intro l hl hl'
      simp only [hqU, g', if_false]
      refine hqg _ ?_
      simp only [g', if_false]
      rcases le_or_gt l T.layers.length with hlT | hlT
      · rcases Nat.lt_or_gt_of_ne (show l ≠ j₀ by omega) with e | e
        · have := blockBottom_lt (D := (pushOffStrands i (some c) side false)) hA.doubling _ e
            hlt.le
          omega
        · have := blockBottom_lt (D := (pushOffStrands i (some c) side false)) hA.doubling _ e hlT
          omega
      · have := blockBottom_lt (D := (pushOffStrands i (some c) side false)) hA.doubling _ hlt
          le_rfl
        simp only [blockBottom, List.take_of_length_le hlT.le]
        simp only [blockBottom, List.take_of_length_le le_rfl] at this
        omega
    have hmoves : ∀ p < n, (blockBottom (pushOffStrands i (some c) side false) T.layers) i₀ +
        mid.length ≤ lev p ∧
        lev p < (blockBottom (pushOffStrands i (some c) side false) T.layers) (i₀ + 1) +
            mid.length ∧
        IsStageMove (2 * lev p) (P p) (P (p + 1)) (hP p) (hP (p + 1)) (G p) := by
      intro p hp
      obtain ⟨hm, t, ht, et⟩ := hG p hp
      have := hlev _ ht
      simp only [pushedBottom, g', if_false] at this
      exact ⟨by omega, by omega, hm⟩
    refine ⟨?_, ?_⟩
    · intro θA hθA θ' hθ' f hf
      obtain ⟨mid', Ml', Mu', hs', hr'⟩ := hθ'
      obtain rfl : mid = mid' := List.append_cancel_left
        (List.append_cancel_right (hA.layers.symm.trans hs'.layers))
      obtain ⟨-, -, -, -, hγ, -, -⟩ :=
        F.markState_spec M hi hJ hcol hst le_rfl ha hA.layers hs' hB
      obtain ⟨rfl, rfl⟩ := IsPushedState.middle_eq_of_grown hs hs'
        (fun t => hC' _ t (.inl (by omega))) fun b t hb' => hC' b t (.inl (by omega))
      have hmidle : hs.middle = hs'.middle := innerPairs_congr (by omega)
        (fun q hq t => grownMultiplicity_congr (hC' _ t (.inl (by omega))))
        fun q h₀ _ => hqf _ (by omega) (by omega)
      refine IsPushedState.exists_eq_smul_grownUpper hP' hs hs' (lev := lev) (by omega) hit
        hC' hν hqf hq hq' ?_ hθA hr' hf hmoves
      rw [(hs.lowerBundles_spec le_rfl).2.2.2.1, (hs.upperBundles_spec le_rfl hlt.le).2.2.1,
        hmidle]
      rw [(hs'.lowerBundles_spec le_rfl).2.2.2.1,
        (hs'.upperBundles_spec le_rfl hlt.le).2.2.1] at hγ
      simpa only [if_true] using hγ
    · intro θA hθA θ' hθ' f hf
      obtain ⟨mid', Ml', Mu', hs', hr'⟩ := hθ'
      obtain rfl : mid = mid' := List.append_cancel_left
        (List.append_cancel_right (hA.layers.symm.trans hs'.layers))
      obtain ⟨-, -, -, -, hγ, -, -⟩ :=
        F.markState_spec M hi hJ hcol hst le_rfl ha hA.layers hs' hB
      obtain ⟨rfl, rfl⟩ := IsPushedState.middle_eq_of_grown hs hs'
        (fun t => hC' _ t (.inl (by omega))) fun b t hb' => hC' b t (.inl (by omega))
      exact IsPushedState.exists_eq_smul_grownUpper hP' hs' hs (lev := lev) (by omega) hit
        (fun b t hb => (hC' b t hb).symm) (fun b t hb => (hν b t hb).symm)
        (fun y hy hy' => (hqf y hy hy').symm) hq.symm (fun l hl hl' => (hq' l hl hl').symm)
        hγ hr' hθA hf hmoves

/-- **Into the first phase**: the moves along the first chain of the slid component, from a
straight state with the shifts `qg` to that after the first segment with the shifts `qf`, are a
scalar times a map in the window of that segment. -/
theorem exists_eq_smul_markStart {qg : ℕ → ℤ}
    (hqg : ∀ y, y ≠ (blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + (if
        (((M.path c)[0]?).getD (0, 0)).1 < j₀ then 0 else 2) →
      qg y = qf y)
    {mid : List (TangleLayer r)} {a₁ : ℕ} {f₁ : ℕ × ℕ → ℕ → ℕ} {ν₁ : ℕ × ℕ → ℕ}
    {Ml₁ Mu₁ : List (List ℕ)}
    (hA : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ (cableBase m)
        (cableBase m')
      (grownMultiplicity T'.layers m' []) a₁ qg f₁ ν₁ (fun l => qg ((blockBottom (pushOffStrands i
          (some c) side false) T.layers) l))
      (fun l => qg ((blockBottom (pushOffStrands i (some c) side false) T.layers) l + 2)) Ml₁ Mu₁)
    (hf₁ : ∀ s σ, segmentAt T.layers s = some σ → ∀ l z₀, l < ((pushOffStrands i (some c) side
        false) σ.strand).length →
      ((pushOffStrands i (some c) side false) σ.strand)[laneIndex ((pushOffStrands i (some c) side
          false) σ.strand).length σ.strand.2 l]? = some z₀ →
      f₁ s l = cableBase m' z₀.1)
    (hG : ∀ p < n, IsStageMove (2 * lev p) (P p) (P (p + 1)) (hP p) (hP (p + 1)) (G p) ∧
      ∃ t ∈ path (((M.path c)[0]?).getD (0, 0)) 0, lev p = t.1)
    {hst : IsPassState (M.path c).length 1 false}
    {θA : towerArrow k u.length S hS ⟶ towerArrow k u.length (P 0) (hP 0)}
    (hθA : IsRefinement u.length (stateStage T.layers (cableBase m) hA.lowerBundles
        (fun l => qg ((blockBottom (pushOffStrands i (some c) side false) T.layers) l)) 0) []
      (hA.items ((0, 0, (M.passRows m c a (min posZ posW) 1 false).middle
        (M.levelBand i (min posZ posW) (m i) (m c) (m c))) : TowerStage)) θA)
    {θ' : h.straddledArrow k hst (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
        T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers)
        l + 2)) 0 hβ ⟶
      towerArrow k u.length (P n) (hP n)}
    (hθ' : F.IsMarkCut M qf m' a 1 false h hst θ')
    {f : towerArrow k u.length S hS ⟶
      h.straddledArrow k hst (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
          T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
          T.layers) l + 2)) 0 hβ}
    (hf : IsFreeLift (if M.stepLevel c 0 < (M.point c).1 then 2 * M.stepLevel c 0
      else 2 * M.stepLevel c 0 + 2) 3 f) :
    ∃ c' : k, θA ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
      c' • (f ≫ θ') :=
  (F.exists_eq_smul_markStarts M hi hJ hcol ha hB hqg hA hf₁ hG).1 hθA hθ' hf

/-- **Into the detour**: the moves over the turn of the band, from the last state with the cup
at the mark to a state with all of the slid component passed and that turn, are a scalar times a
map at the cut. -/
theorem exists_eq_smul_slidEntry
    (hG : ∀ p < n, IsStageMove (2 * lev p) (P p) (P (p + 1)) (hP p) (hP (p + 1)) (G p) ∧
      (lev p = (blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ ∨ lev p =
          (blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 1))
    {hst : IsPassState (M.path c).length (M.path c).length false}
    {θ : h.straddledArrow k hst (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
        T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers)
        l + 2)) 0 hβ ⟶
      towerArrow k u.length (P 0) (hP 0)}
    (hθ : F.IsMarkCut M qf m' a (M.path c).length false h hst θ)
    {mid : List (TangleLayer r)} {Ml Mu : List (List ℕ)} {a' : ℕ}
    (ha' : a' = (bif side then 0 else m' i) + a)
    (hs' : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ (cableBase m)
        (cableBase m')
      (grownMultiplicity T'.layers m' (detourPieces M i c side j₀ d path z 0 true)) a qf
      (laneMultiplicity (pushOffStrands i (some c) side false) T.layers path
        (grownMultiplicity T'.layers m' (detourPieces M i c side j₀ d path z 0 true)))
      (M.reachedMultiplicity (addTwo m c) i 0) (fun l => qf ((blockBottom (pushOffStrands i (some
          c) side false) T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side
          false) T.layers) l + 2)) Ml Mu)
    (hMl : Ml.map List.sum = M.foreignLow m i c 0 true)
    {θ' : towerArrow k u.length S hS ⟶ towerArrow k u.length (P n) (hP n)}
    (hθ' : IsRefinement u.length (stateStage T.layers (cableBase m) hs'.lowerBundles
        (fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers) l)) 0) []
      (hs'.items ((0, 0, (M.passRows (addTwo m c) i a' (min posZ posW) 0 true).middle
        (M.detourBand m i c (min posZ posW))) : TowerStage)) θ')
    {f : h.straddledArrow k hst (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
        T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers)
        l + 2)) 0 hβ ⟶
      towerArrow k u.length S hS}
    (hf : IsFreeLift (2 * (M.point c).1) 3 f) :
    ∃ c' : k, θ ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
      c' • (f ≫ θ') := by
  obtain ⟨mid₀, Ml₀, Mu₀, hs, hr⟩ := hθ
  obtain rfl : mid₀ = mid := List.append_cancel_left
    (List.append_cancel_right (hs.layers.symm.trans hs'.layers))
  obtain ⟨hmid, -⟩ := F.mid_spec hs.layers
  have hP' : IsPushedLanes (pushOffStrands i (some c) side false) u T.layers T'.layers j₀
      mid₀.length path := hmid ▸ F.lanes
  have hL := M.one_lt_length_path c
  obtain ⟨-, -, -, -, hγ, hd, -⟩ :=
    F.markState_spec M hi hJ hcol hst (by omega) ha hs.layers hs hB
  have hne := F.slid_ne'
  have hstd : IsPassState (M.path i).length 0 true := by
    have := M.one_lt_length_path i
    simp [IsPassState]
    omega
  have hR := F.isSlidReach_detour M hstd
  have hW := F.colour_slid hcol
  obtain ⟨k₁, k₂⟩ := hR.grown_turns m'
  obtain ⟨hγ', hd'⟩ := F.isStageBlock_detour M hi hJ hcol ha ha' hs' hstd hMl
    (fun t ht => hR.grown_band m' ht) (by rw [k₁, hW]; simp [cableBase])
    (by rw [k₂, hW]; cases z.2 <;> simp [cableBase]) hB
  simp only [hJ] at hf
  refine IsPushedState.exists_eq_smul_grownCut hP' hs hs' (lev := lev) ?_ ?_ (fun _ _ => rfl)
    (fun _ _ => rfl) hγ hγ' (hd.trans hd'.symm) hr hθ' hf fun p hp => ?_
  · intro b t hb
    simp only [detourPieces, passedPieces, if_true, List.take_zero, List.flatMap_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    refine ⟨.inl, fun h' => h'.resolve_right fun ⟨e, _⟩ => ?_⟩
    split_ifs at e <;> omega
  · funext s
    rcases hσ : segmentAt T.layers s with _ | σ
    · have : ∀ x, ¬ s ∈ (M.path c).take x := fun x hs₀ => by
        obtain ⟨σ', hσ', -⟩ := (M.isCircuit c).1.2.2.1 _ (List.mem_of_mem_take hs₀)
        rw [hσ] at hσ'
        cases hσ'
      simp [TangleMarking.reachedMultiplicity, segmentBase, hσ, List.take_zero]
      exact fun hs₀ => this (M.path c).length (by rwa [List.take_length])
    · rw [BandFrame.reachedMultiplicity_addTwo M 0 hσ]
      have hiff : s ∈ M.path c ↔ σ.strand.1 = some c := by
        refine ⟨fun hs₀ => ?_, (M.isCircuit c).2 s σ hσ⟩
        obtain ⟨σ', hσ', hn⟩ := (M.isCircuit c).1.2.2.1 _ hs₀
        rw [Option.some.inj (hσ.symm.trans hσ'), hn]
      simp [TangleMarking.reachedMultiplicity, segmentBase, hσ, hiff]
  · obtain ⟨hm, hb⟩ := hG p hp
    exact ⟨by omega, by omega, hm⟩

/-- **Out of the detour**: the moves over the turn of the band the other way are a scalar times a
map at the cut. -/
theorem exists_eq_smul_slidEntryBack
    (hG : ∀ p < n, IsStageMove (2 * lev p) (P p) (P (p + 1)) (hP p) (hP (p + 1)) (G p) ∧
      (lev p = (blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ ∨ lev p =
          (blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 1))
    {hst : IsPassState (M.path c).length (M.path c).length false}
    {θ : h.straddledArrow k hst (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
        T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers)
        l + 2)) 0 hβ ⟶
      towerArrow k u.length (P n) (hP n)}
    (hθ : F.IsMarkCut M qf m' a (M.path c).length false h hst θ)
    {mid : List (TangleLayer r)} {Ml Mu : List (List ℕ)} {a' : ℕ}
    (ha' : a' = (bif side then 0 else m' i) + a)
    (hs' : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ (cableBase m)
        (cableBase m')
      (grownMultiplicity T'.layers m' (detourPieces M i c side j₀ d path z 0 true)) a qf
      (laneMultiplicity (pushOffStrands i (some c) side false) T.layers path
        (grownMultiplicity T'.layers m' (detourPieces M i c side j₀ d path z 0 true)))
      (M.reachedMultiplicity (addTwo m c) i 0) (fun l => qf ((blockBottom (pushOffStrands i (some
          c) side false) T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side
          false) T.layers) l + 2)) Ml Mu)
    (hMl : Ml.map List.sum = M.foreignLow m i c 0 true)
    {θ' : towerArrow k u.length S hS ⟶ towerArrow k u.length (P 0) (hP 0)}
    (hθ' : IsRefinement u.length (stateStage T.layers (cableBase m) hs'.lowerBundles
        (fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers) l)) 0) []
      (hs'.items ((0, 0, (M.passRows (addTwo m c) i a' (min posZ posW) 0 true).middle
        (M.detourBand m i c (min posZ posW))) : TowerStage)) θ')
    {f : towerArrow k u.length S hS ⟶
      h.straddledArrow k hst (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
          T.layers) l)) (fun l => qf ((blockBottom (pushOffStrands i (some c) side false)
          T.layers) l + 2)) 0 hβ}
    (hf : IsFreeLift (2 * (M.point c).1) 3 f) :
    ∃ c' : k, θ' ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
      c' • (f ≫ θ) := by
  obtain ⟨mid₀, Ml₀, Mu₀, hs, hr⟩ := hθ
  obtain rfl : mid₀ = mid := List.append_cancel_left
    (List.append_cancel_right (hs.layers.symm.trans hs'.layers))
  obtain ⟨hmid, -⟩ := F.mid_spec hs.layers
  have hP' : IsPushedLanes (pushOffStrands i (some c) side false) u T.layers T'.layers j₀
      mid₀.length path := hmid ▸ F.lanes
  have hL := M.one_lt_length_path c
  obtain ⟨-, -, -, -, hγ, hd, -⟩ :=
    F.markState_spec M hi hJ hcol hst (by omega) ha hs.layers hs hB
  have hne := F.slid_ne'
  have hstd : IsPassState (M.path i).length 0 true := by
    have := M.one_lt_length_path i
    simp [IsPassState]
    omega
  have hR := F.isSlidReach_detour M hstd
  have hW := F.colour_slid hcol
  obtain ⟨k₁, k₂⟩ := hR.grown_turns m'
  obtain ⟨hγ', hd'⟩ := F.isStageBlock_detour M hi hJ hcol ha ha' hs' hstd hMl
    (fun t ht => hR.grown_band m' ht) (by rw [k₁, hW]; simp [cableBase])
    (by rw [k₂, hW]; cases z.2 <;> simp [cableBase]) hB
  simp only [hJ] at hf
  refine IsPushedState.exists_eq_smul_grownCut hP' hs' hs (lev := lev) ?_ ?_ (fun _ _ => rfl)
    (fun _ _ => rfl) hγ' hγ (hd'.trans hd.symm) hθ' hr hf fun p hp => ?_
  · intro b t hb
    simp only [detourPieces, passedPieces, if_true, List.take_zero, List.flatMap_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    refine ⟨fun h' => h'.resolve_right fun ⟨e, _⟩ => ?_, .inl⟩
    split_ifs at e <;> omega
  · symm
    funext s
    rcases hσ : segmentAt T.layers s with _ | σ
    · have : ∀ x, ¬ s ∈ (M.path c).take x := fun x hs₀ => by
        obtain ⟨σ', hσ', -⟩ := (M.isCircuit c).1.2.2.1 _ (List.mem_of_mem_take hs₀)
        rw [hσ] at hσ'
        cases hσ'
      simp [TangleMarking.reachedMultiplicity, segmentBase, hσ, List.take_zero]
      exact fun hs₀ => this (M.path c).length (by rwa [List.take_length])
    · rw [BandFrame.reachedMultiplicity_addTwo M 0 hσ]
      have hiff : s ∈ M.path c ↔ σ.strand.1 = some c := by
        refine ⟨fun hs₀ => ?_, (M.isCircuit c).2 s σ hσ⟩
        obtain ⟨σ', hσ', hn⟩ := (M.isCircuit c).1.2.2.1 _ hs₀
        rw [Option.some.inj (hσ.symm.trans hσ'), hn]
      simp [TangleMarking.reachedMultiplicity, segmentBase, hσ, hiff]
  · obtain ⟨hm, hb⟩ := hG p hp
    exact ⟨by omega, by omega, hm⟩

end BandFrame

end FoamCat

end
