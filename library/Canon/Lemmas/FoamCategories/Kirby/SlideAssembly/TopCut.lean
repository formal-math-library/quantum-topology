/-
The cable of a band sum as the level of the site with all caps of the band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandSetup
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandBlock
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.RefinedDots
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteShares
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StraddledBundles

/-!
# The top cut

The cable of a band sum at the pushed marking is a state of the diagram cut at the band without
turnbacks: a segment of the component carries the parallels of the slid one beside its own, and
the two layers of the band stand between straight bundles.  The shifts at the marks sit at the
ends of the blocks, on the side of the first segment of their way.  So the cable is the tower of
the site with the band of all caps, through the refinement of that state and a sharing of the
shifts at the level.

## Main definitions

* `FoamCat.BandFrame.IsTopCut`: such an identification.

## Main results

* `FoamCat.BandFrame.levelShift_pushedMarking_lower`,
  `FoamCat.BandFrame.levelShift_pushedMarking_upper`,
  `FoamCat.BandFrame.levelShift_pushedMarking_cut`,
  `FoamCat.BandFrame.levelShift_pushedMarking_zero`: the shifts of the band sum.
* `FoamCat.BandFrame.chainTotal_straight`, `FoamCat.BandFrame.lowerBundles_straight`,
  `FoamCat.BandFrame.upperBundles_straight`: the state without turnbacks.
* `FoamCat.BandFrame.isStageBlock_topStage`: its band.
* `FoamCat.BandFrame.exists_isTopCut`: **the identification exists**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- A refinement between towers given by other names. -/
theorem IsRefinement.exists_of_eq {k : Type} [CommRing k] {n b : ℕ} {s : TowerStage}
    {pre : List TowerStage} {R : List RefinedItem} {S S' T T' : List TowerStage}
    {hS : towerAfter n S = b} {hT : towerAfter n T = b} {hS' : towerAfter n S' = b}
    {hT' : towerAfter n T' = b} {θ : towerArrow k n S hS ⟶ towerArrow k n T hT} [IsIso θ]
    (hθ : IsRefinement n s pre R θ) (eS : S = S') (eT : T = T') :
    ∃ θ' : towerArrow k n S' hS' ⟶ towerArrow k n T' hT', IsIso θ' ∧
      IsRefinement n s pre R θ' := by
  subst eS eT
  exact ⟨θ, inferInstance, hθ⟩

namespace BandFrame

variable {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)} {side flip : Bool}
  {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ c, J = some c → M.point c = (j₀, posZ))

include F hi hJ

/-- **The level of a mark of the band sum**: the end of a block, on the side of the first segment
of its way. -/
theorem level_pushedMarking (c : Fin r) :
    (M.point c).1 ≤ T.layers.length ∧
      ((M.point c).1 ≤ j₀ ∧
          ((F.pushedMarking M hi hJ).point c).1 =
            blockBottom (pushOffStrands i J side flip) T.layers (M.point c).1 ∨
          j₀ ≤ (M.point c).1 ∧
          ((F.pushedMarking M hi hJ).point c).1 =
            blockBottom (pushOffStrands i J side flip) T.layers (M.point c).1 + 2) := by
  obtain ⟨y, hy, hyc, -⟩ := M.exists_markStrand c
  obtain ⟨-, hlt⟩ := levelWord_name_inner T hy hyc
  refine ⟨hlt.le, ?_⟩
  have h0 : 0 < (M.path c).length := Nat.lt_of_succ_lt (M.one_lt_length_path c)
  obtain ⟨σ, hσ, -, et, -⟩ := M.exists_pathSegment c h0
  obtain ⟨⟨b, -, hb⟩, -⟩ := endStrand_level T.isPath hσ
  rw [et, M.pathPoint_zero] at hb
  rw [F.point_pushedMarking M hi hJ c, lanePoint]
  cases b <;> simp at hb <;> by_cases hk : ((M.path c)[0]'h0).1 < j₀ <;> simp [hk] <;> omega

/-- The ends of the blocks are apart from the inner levels. -/
theorem levelShift_pushedMarking_zero (f : Fin r → ℤ) {x : ℕ}
    (hx : ∀ l ≤ T.layers.length,
      (l ≤ j₀ → x ≠ blockBottom (pushOffStrands i J side flip) T.layers l) ∧
      (j₀ ≤ l → x ≠ blockBottom (pushOffStrands i J side flip) T.layers l + 2)) :
    (F.pushedMarking M hi hJ).levelShift f x = 0 :=
  TangleMarking.levelShift_eq_zero _ f fun c hc => by
    obtain ⟨hl, ⟨h, e⟩ | ⟨h, e⟩⟩ := F.level_pushedMarking M hi hJ c
    · exact (hx _ hl).1 h (hc.symm.trans e)
    · exact (hx _ hl).2 h (hc.symm.trans e)

/-- **The shifts below the band.** -/
theorem levelShift_pushedMarking_lower (f : Fin r → ℤ) {l : ℕ} (hl : l < j₀) :
    (F.pushedMarking M hi hJ).levelShift f (
        blockBottom (pushOffStrands i J side flip) T.layers l) =
      M.levelShift f l := by
  obtain ⟨-, hlt⟩ := levelWord_name_inner T F.w_at F.w_eq
  refine ((F.pushedMarking M hi hJ).levelShift_moved M f fun c => ⟨fun h => ?_, fun h => ?_⟩)
  · obtain ⟨hlc, ⟨hc, e⟩ | ⟨hc, e⟩⟩ := F.level_pushedMarking M hi hJ c
    · rw [e] at h
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with g | g
      · exact (blockBottom_lt (isDoubling_pushOffStrands i J side flip) _ g (by omega)).ne h
      · exact (blockBottom_lt (isDoubling_pushOffStrands i J side flip) _ g hlc).ne' h
    · have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers (hl.le.trans hc)
      omega
  · obtain ⟨-, ⟨-, e⟩ | ⟨hc, -⟩⟩ := F.level_pushedMarking M hi hJ c
    · rw [e, h]
    · omega

/-- **The shifts above the band.** -/
theorem levelShift_pushedMarking_upper (f : Fin r → ℤ) {l : ℕ} (hl : j₀ < l) :
    (F.pushedMarking M hi hJ).levelShift f (
        blockBottom (pushOffStrands i J side flip) T.layers l + 2) =
      M.levelShift f l := by
  obtain ⟨-, hlt⟩ := levelWord_name_inner T F.w_at F.w_eq
  by_cases hlT : l ≤ T.layers.length
  · refine ((F.pushedMarking M hi hJ).levelShift_moved M f fun c => ⟨fun h => ?_, fun h => ?_⟩)
    · obtain ⟨hlc, ⟨hc, e⟩ | ⟨hc, e⟩⟩ := F.level_pushedMarking M hi hJ c
      · have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers (hc.trans hl.le)
        omega
      · rw [e] at h
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with g | g
        · have := blockBottom_lt (isDoubling_pushOffStrands i J side flip) T.layers g hlT
          omega
        · have := blockBottom_lt (isDoubling_pushOffStrands i J side flip) T.layers g hlc
          omega
    · obtain ⟨-, ⟨hc, -⟩ | ⟨-, e⟩⟩ := F.level_pushedMarking M hi hJ c
      · omega
      · rw [e, h]
  · have top : ∀ c, (M.point c).1 < T.layers.length := fun c => by
      obtain ⟨y, hy, hyc, -⟩ := M.exists_markStrand c
      exact (levelWord_name_inner T hy hyc).2
    have eB : blockBottom (pushOffStrands i J side flip) T.layers l =
        blockBottom (pushOffStrands i J side flip) T.layers T.layers.length := by
      simp [blockBottom, List.take_of_length_le (show T.layers.length ≤ l by omega)]
    rw [eB, TangleMarking.levelShift_eq_zero, TangleMarking.levelShift_eq_zero]
    · intro c
      have := top c
      omega
    · intro c h
      have hlt' := blockBottom_lt (isDoubling_pushOffStrands i J side flip) T.layers (top c) le_rfl
      obtain ⟨-, ⟨-, e⟩ | ⟨-, e⟩⟩ := F.level_pushedMarking M hi hJ c <;> omega

/-- **The shifts at the band.** -/
theorem levelShift_pushedMarking_cut (f : Fin r → ℤ) :
    (F.pushedMarking M hi hJ).levelShift f (
        blockBottom (pushOffStrands i J side flip) T.layers j₀) +
      (F.pushedMarking M hi hJ).levelShift f (
        blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2) =
      M.levelShift f j₀ := by
  obtain ⟨-, hlt⟩ := levelWord_name_inner T F.w_at F.w_eq
  simp only [TangleMarking.levelShift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨hlc, hc⟩ := F.level_pushedMarking M hi hJ c
  have hlow : (M.point c).1 < j₀ →
      blockBottom (pushOffStrands i J side flip) T.layers (M.point c).1 <
        blockBottom (pushOffStrands i J side flip) T.layers j₀ := fun g =>
    blockBottom_lt (isDoubling_pushOffStrands i J side flip) _ g hlt.le
  have hupp : j₀ < (M.point c).1 →
      blockBottom (pushOffStrands i J side flip) T.layers j₀ <
        blockBottom (pushOffStrands i J side flip) T.layers (M.point c).1 := fun g =>
    blockBottom_lt (isDoubling_pushOffStrands i J side flip) _ g hlc
  rcases Nat.lt_trichotomy (M.point c).1 j₀ with g | g | g
  · rw [if_neg g.ne, if_neg, if_neg, add_zero] <;> rcases hc with ⟨-, e⟩ | ⟨hh, -⟩ <;>
      have := hlow g <;> omega
  · rw [g] at hc ⊢
    rcases hc with ⟨-, e⟩ | ⟨-, e⟩ <;> simp [e]
  · rw [if_neg g.ne', if_neg, if_neg, add_zero] <;> rcases hc with ⟨hh, -⟩ | ⟨-, e⟩ <;>
      have := hupp g <;> omega

omit hi hJ in
/-- **The parallels without turnbacks** carry the colours of their components. -/
theorem chainMultiplicity_straight (m' : Fin r → ℕ) {s : ℕ × ℕ} {σ : Segment r}
    {y : TangleStrand r} (hσ : segmentAt T.layers s = some σ) (hy : y.1 = σ.strand.1) {k : ℕ}
    {z₀ : TangleStrand r} (hk : k < (pushOffStrands i J side flip y).length)
    (hz : (pushOffStrands i J side flip y)[laneIndex
       (pushOffStrands i J side flip y).length y.2 k]? = some z₀) :
    chainMultiplicity path (grownMultiplicity T'.layers m' []) s k = cableBase m' z₀.1 := by
  obtain ⟨z', hk', hz', ez⟩ := pushOff_lane_name hy hz hk
  have hj := F.lanes.joins s σ hσ k z' hk' hz'
  obtain ⟨t, q, et⟩ := List.exists_cons_of_ne_nil hj.ne_nil
  obtain ⟨τ, hτ, hc⟩ := hj.exists_segmentAt (show t ∈ path s k by simp [et])
  simp [chainMultiplicity, et, grownMultiplicity_eq hτ, hc, ez]

omit hi hJ in
/-- The parallels of a point without turnbacks. -/
theorem laneRow_straight (m' : Fin r → ℕ) {s : ℕ × ℕ} {σ : Segment r} {y : TangleStrand r}
    (hσ : segmentAt T.layers s = some σ) (hy : y.1 = σ.strand.1) :
    laneRow (pushOffStrands i J side flip)
        (chainMultiplicity path (grownMultiplicity T'.layers m' []) s) y =
      (pushOffStrands i J side flip y).map fun z₀ => cableBase m' z₀.1 := by
  refine List.ext_getElem (by simp [laneRow]) fun k h₁ h₂ => ?_
  have hk : k < (pushOffStrands i J side flip y).length := by simpa using h₂
  simp only [laneRow, List.getElem_map, List.getElem_range]
  exact F.chainMultiplicity_straight m' hσ hy (laneIndex_lt y.2 hk)
    (by rw [laneIndex_laneIndex _ hk]; exact List.getElem?_eq_getElem hk)

omit hi hJ in
/-- **A segment carries the parallels of its chains together.** -/
theorem chainTotal_straight {m m' : Fin r → ℕ}
    (hcol : ∀ y : TangleStrand r, cableBase m y.1 = cabledWidth (cableBase m')
      (pushOffStrands i J side flip y)) :
    chainTotal (pushOffStrands i J side flip) T.layers path (grownMultiplicity T'.layers m' []) =
      segmentBase T.layers m := by
  funext s
  rcases hσ : segmentAt T.layers s with _ | σ
  · simp [chainTotal, segmentBase, hσ]
  · rw [chainTotal, segmentBase, hσ, Option.elim_some, Option.elim_some, ← laneRow_sum,
      F.laneRow_straight m' hσ rfl, hcol]
    rfl

omit hi hJ in
/-- The rows at the points of a level without turnbacks. -/
theorem rows_straight (m' : Fin r → ℕ) {l : ℕ} (hl : l ≤ T.layers.length) :
    let f := chainMultiplicity path (grownMultiplicity T'.layers m' [])
    let row := fun y : TangleStrand r =>
        (pushOffStrands i J side flip y).map fun z₀ => cableBase m' z₀.1
    belowRows (pushOffStrands i J side flip) u T.layers (cableBase m') f l =
        (levelWord u T.layers l).map row ∧
      aboveRows (pushOffStrands i J side flip) u T.layers (cableBase m') f l =
        (levelWord u T.layers l).map row := by
  intro f row
  constructor
  · rcases l with _ | l
    · rfl
    have hll := List.getElem?_eq_getElem (show l < T.layers.length from hl)
    refine List.ext_getElem? fun P => ?_
    simp only [belowRows, hll, Option.elim_some, List.getElem?_zipWith, List.getElem?_map]
    rcases hy : (levelWord u T.layers (l + 1))[P]? with _ | y
    · rfl
    obtain ⟨t, σ, ht, hσ, ec, -⟩ := (exists_segment_of_slots (k := P) hll).2 _ rfl y
      (by simpa [levelWord, hll] using hy)
    simp [ht, row, f, ← F.laneRow_straight m' hσ ec.symm]
  · rcases hl.lt_or_eq with hlt | rfl
    · have hll := List.getElem?_eq_getElem hlt
      refine List.ext_getElem? fun P => ?_
      simp only [aboveRows, hll, Option.elim_some, List.getElem?_zipWith, List.getElem?_map]
      rcases hy : (levelWord u T.layers l)[P]? with _ | y
      · rfl
      obtain ⟨t, σ, ht, hσ, ec, -⟩ := (exists_segment_of_slots (k := P) hll).1 _ rfl y
        (by rw [← (levelWord_eq T.isPath).1 l _ hll]; exact hy)
      simp [ht, row, f, ← F.laneRow_straight m' hσ ec.symm]
    · simp [aboveRows, row]

omit F hi hJ in
/-- The colours of the diagram of which the band sum has `n` parallels of `i`. -/
theorem cabledWidth_update (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
    (m : Fin r → ℕ) (n : ℕ) (y : TangleStrand r) :
    cableBase (Function.update m i (n + cableBase m J)) y.1 =
      cabledWidth (cableBase (Function.update m i n)) (pushOffStrands i J side flip y) := by
  have hJi : cableBase (Function.update m i n) J = cableBase m J := by
    rcases hJ₀ : J with _ | c
    · rfl
    · simp [cableBase, show c ≠ i from fun e => F.slid_ne (by rw [hJ₀, e])]
  obtain ⟨c, b⟩ := y
  by_cases h : c = some i
  · subst h
    have e : cableBase (Function.update m i (n + cableBase m J)) (some i) =
        cableBase (Function.update m i n) (some i) + cableBase (Function.update m i n) J := by
      rw [hJi]
      simp [cableBase]
    cases b <;> cases side <;>
      simp [pushOffStrands, cabledWidth, e, Nat.add_comm]
  · rcases c with _ | c
    · simp [pushOffStrands, cabledWidth, cableBase]
    · have hc : c ≠ i := fun e => h (by rw [e])
      simp [pushOffStrands, cabledWidth, cableBase, hc]

omit F hi hJ in
/-- Straight parallels meet in no piece. -/
theorem rowWord_straight (a : ℕ) (m' : Fin r → ℕ) (L : List (TangleStrand r)) :
    rowWord a L (L.map fun z₀ => cableBase m' z₀.1) (L.map fun z₀ => cableBase m' z₀.1) = [] := by
  suffices h : ∀ off, junctionWord a off (L.zip ((L.map fun z₀ => cableBase m' z₀.1).zip
      (L.map fun z₀ => cableBase m' z₀.1))) = [] from h 0
  induction L with
  | nil => simp [junctionWord]
  | cons y L ih => intro off; simp [junctionWord, ih]

section State

variable {m : Fin r → ℕ} {n a : ℕ} {mid : List (TangleLayer r)} {qf q q' : ℕ → ℤ}
  {Ml Mu : List (List ℕ)}
  (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
    (cableBase (Function.update m i (n + cableBase m J)))
    (cableBase (Function.update m i n)) (grownMultiplicity T'.layers (Function.update m i n) [])
    a qf (chainMultiplicity path (grownMultiplicity T'.layers (Function.update m i n) []))
    (chainTotal (pushOffStrands i J side flip) T.layers path
      (grownMultiplicity T'.layers (Function.update m i n) []))
    q q' Ml Mu)

include hs

omit F hi hJ in
/-- **Next to the band the parallels are straight.** -/
theorem middle_straight :
    Ml = (levelWord u T.layers j₀).map (fun y => (pushOffStrands i J side flip y).map fun z₀ =>
        cableBase (Function.update m i n) z₀.1) ∧
      Mu = Ml := by
  set m' := Function.update m i n
  set μ := grownMultiplicity T'.layers m' []
  have hμ : μ = segmentBase T'.layers m' := funext fun s => by simp [μ]
  obtain ⟨lev₀, lev₂⟩ := levelWord_pushedLevels hs.doubling hs.ends hs.layers hs.lt (l := j₀)
  have straight : ∀ j ≤ T'.layers.length,
      belowMultiplicities u T'.layers (cableBase m') μ j =
          (levelWord u T'.layers j).map (fun y => cableBase m' y.1) ∧
        aboveMultiplicities u T'.layers (cableBase m') μ j =
          (levelWord u T'.layers j).map fun y => cableBase m' y.1 :=
    fun j hj => hμ ▸ multiplicities_straight T' rfl m' hj
  have hrows : List.Forall₂ (fun x A => A.length = (pushOffStrands i J side flip x).length)
      (levelWord u T.layers j₀)
      ((levelWord u T.layers j₀).map fun y =>
        (pushOffStrands i J side flip y).map fun z₀ => cableBase m' z₀.1) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => by simp)
  have hflat : ∀ L : List (TangleStrand r),
      (L.map fun y => (pushOffStrands i J side flip y).map fun z₀ => cableBase m' z₀.1).flatten =
        (L.flatMap (pushOffStrands i J side flip)).map fun z₀ => cableBase m' z₀.1 := fun L => by
    simp [List.flatMap, Function.comp_def]
  have hlen := hs.length_layers
  have hmono := blockBottom_mono (D := pushOffStrands i J side flip) T.layers hs.lt.le
  have el := hs.above_lower
  have eu := hs.below_upper
  rw [(straight _ (by omega)).2, lev₀ le_rfl, ← hflat] at el
  rw [(straight _ (by omega)).1, lev₂ le_rfl hs.lt.le, ← hflat] at eu
  obtain rfl := split_rows_unique el.1 hrows el.2.symm
  exact ⟨rfl, split_rows_unique eu.1 hrows eu.2.symm⟩

/-- **The junctions below the band are straight.** -/
theorem lowerBundles_straight {l : ℕ} (hl : l ≤ j₀) :
    hs.lowerBundles l = lowerPieces u T.layers (cableBase (Function.update m i (n + cableBase m J)))
      (segmentBase T.layers (Function.update m i (n + cableBase m J))) (fun _ => [])
      (M.siteLevel (Function.update m i (n + cableBase m J)) i) j₀ l := by
  obtain ⟨hMl, -⟩ := middle_straight hs
  obtain ⟨hb, ha⟩ := F.rows_straight (Function.update m i n) (hl.trans hs.lt.le)
  have hcol := F.cabledWidth_update m n
  have hsum : Ml.map List.sum = M.siteLevel (Function.update m i (n + cableBase m J)) i := by
    simp only [hMl, TangleMarking.siteLevel, hi, List.map_map]
    exact List.map_congr_left fun y _ => (hcol y).symm
  rw [hs.lowerBundles_eq_lowerPieces (W := fun _ => []) hl fun P x A B hx hA hB => ?_, hsum,
    F.chainTotal_straight hcol]
  have e : A = (pushOffStrands i J side flip x).map
      (fun z₀ => cableBase (Function.update m i n) z₀.1) ∧
      B = A := by
    rw [hb] at hA
    have hA' : A = (pushOffStrands i J side flip x).map fun z₀ =>
        cableBase (Function.update m i n) z₀.1 := by
      simpa [hx] using hA.symm
    refine ⟨hA', ?_⟩
    split at hB
    · next e => subst e; rw [hMl] at hB; simpa [hx, hA'] using hB.symm
    · rw [ha] at hB; simpa [hx, hA'] using hB.symm
  obtain ⟨rfl, rfl⟩ := e
  rw [rowWord_straight]
  cases x.2 <;> simp [pointPiece, turnWord]

/-- **The junctions above the band are straight.** -/
theorem upperBundles_straight {l : ℕ} (hl : j₀ ≤ l) (hlT : l ≤ T.layers.length) :
    hs.upperBundles l = upperPieces u T.layers (cableBase (Function.update m i (n + cableBase m J)))
      (segmentBase T.layers (Function.update m i (n + cableBase m J))) (fun _ => [])
      (M.siteLevel (Function.update m i (n + cableBase m J)) i) j₀ l := by
  obtain ⟨hMl, hMu⟩ := middle_straight hs
  obtain ⟨hb, ha⟩ := F.rows_straight (Function.update m i n) hlT
  have hcol := F.cabledWidth_update m n
  have hsum : Mu.map List.sum = M.siteLevel (Function.update m i (n + cableBase m J)) i := by
    simp only [hMu, hMl, TangleMarking.siteLevel, hi, List.map_map]
    exact List.map_congr_left fun y _ => (hcol y).symm
  rw [hs.upperBundles_eq_upperPieces (W := fun _ => []) hlT fun P x A B hx hA hB => ?_, hsum,
    F.chainTotal_straight hcol]
  have e : B = (pushOffStrands i J side flip x).map
      (fun z₀ => cableBase (Function.update m i n) z₀.1) ∧
      A = B := by
    rw [ha] at hB
    have hB' : B = (pushOffStrands i J side flip x).map fun z₀ =>
        cableBase (Function.update m i n) z₀.1 := by
      simpa [hx] using hB.symm
    refine ⟨hB', ?_⟩
    split at hA
    · next e => subst e; rw [hMu, hMl] at hA; simpa [hx, hB'] using hA.symm
    · rw [hb] at hA; simpa [hx, hB'] using hA.symm
  obtain ⟨rfl, rfl⟩ := e
  rw [rowWord_straight]
  cases x.2 <;> simp [pointPiece, turnWord]

end State

/-- **The band of the straight state is the band of all caps**, without shifts. -/
theorem isStageBlock_topStage {τ : Fin r → ℤ} {m : Fin r → ℕ} {n : ℕ}
    {mid : List (TangleLayer r)} {q q' : ℕ → ℤ} {Ml Mu : List (List ℕ)}
    (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
      (cableBase (Function.update m i (n + cableBase m J))) (cableBase (Function.update m i n))
      (grownMultiplicity T'.layers (Function.update m i n) []) 0
      ((F.pushedMarking M hi hJ).levelShift fun c => -τ c)
      (chainMultiplicity path (grownMultiplicity T'.layers (Function.update m i n) []))
      (chainTotal (pushOffStrands i J side flip) T.layers path
        (grownMultiplicity T'.layers (Function.update m i n) [])) q q' Ml Mu) :
    let γ : TowerStage := (0, 0, (M.levelBand i (min posZ posW) (n + cableBase m J)
      (cableBase m J) (cableBase m J)).map (PlanarPiece.move
        (M.siteOffset (Function.update m i (n + cableBase m J)) i (min posZ posW))))
    IsStageBlock (sideTops (hs.lowerBundles j₀)).sum (sideBottoms (hs.upperBundles j₀)).sum
        [γ] hs.middle ∧ blockShift [γ] hs.middle = 0 := by
  have hJ' : cableBase (Function.update m i n) J = cableBase m J := by
    rcases J with _ | c
    · rfl
    · simp [cableBase, show c ≠ i from fun e => F.slid_ne (by rw [e])]
  have hcol := F.cabledWidth_update m n
  obtain ⟨hγ, hd, -⟩ := F.isStageBlock_band_offSite hs (by simp) (by simp) M hi
  obtain ⟨eMl, -⟩ := middle_straight hs
  have hz : (F.pushedMarking M hi hJ).levelShift (fun c => -τ c)
      (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) = 0 :=
    F.levelShift_pushedMarking_zero M hi hJ _ fun l _ => by
      constructor <;> intro g₀
      all_goals
        have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers g₀
        omega
  rw [hz] at hγ hd
  rw [hJ', Function.update_self, show ((Ml.map List.sum).take (min posZ posW)).sum =
      M.siteOffset (Function.update m i (n + cableBase m J)) i (min posZ posW) by
    simp only [eMl, TangleMarking.siteOffset, hi, List.map_map, ← List.map_take]
    exact congrArg List.sum (List.map_congr_left fun y _ => (hcol y).symm)] at hγ hd
  exact ⟨hγ, hd⟩

section Cut

variable {m : Fin r → ℕ} {a W : ℕ} (h : M.IsBandSite m i a (min posZ posW))
  (hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W) {k : Type} [Field k]

include h hw

/-- **The cable of the band sum is the level of all caps**: through the refinement of its state
without turnbacks and a sharing of the shifts at the band. -/
def IsTopCut (τ : Fin r → ℤ) (n : ℕ) {p p' : ℕ → ℤ} {g : ℤ}
    (θ : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i n) ⟶
      h.bandArrow hw k p p' (n + W) W g) : Prop :=
  ∃ (mid : List (TangleLayer r)) (Ml Mu : List (List ℕ))
    (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
        (cableBase (Function.update m i (n + W)))
      (cableBase (Function.update m i n))
      (grownMultiplicity T'.layers (Function.update m i n) []) 0
      ((F.pushedMarking M hi hJ).levelShift fun c => -τ c)
      (chainMultiplicity path (grownMultiplicity T'.layers (Function.update m i n) []))
      (chainTotal (pushOffStrands i J side flip) T.layers path
          (grownMultiplicity T'.layers (Function.update m i n) []))
      (fun l => (F.pushedMarking M hi hJ).levelShift (fun c => -τ c)
          (blockBottom (pushOffStrands i J side flip) T.layers l))
      (fun l => (F.pushedMarking M hi hJ).levelShift (fun c => -τ c)
          (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) Ml Mu)
    (θA : h.bandArrow hw k
        (fun l => (F.pushedMarking M hi hJ).levelShift (fun c => -τ c)
          (blockBottom (pushOffStrands i J side flip) T.layers l))
        (fun l => (F.pushedMarking M hi hJ).levelShift (fun c => -τ c)
          (blockBottom (pushOffStrands i J side flip) T.layers l + 2))
        (n + W) W 0 ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i n))
    (Φ : h.bandArrow hw k
        (fun l => (F.pushedMarking M hi hJ).levelShift (fun c => -τ c)
          (blockBottom (pushOffStrands i J side flip) T.layers l))
        (fun l => (F.pushedMarking M hi hJ).levelShift (fun c => -τ c)
          (blockBottom (pushOffStrands i J side flip) T.layers l + 2))
        (n + W) W 0 ⟶
      h.bandArrow hw k p p' (n + W) W g),
    mid.length = 2 ∧
    IsRefinement u.length (stateStage T.layers (cableBase (Function.update m i (n + W)))
        hs.lowerBundles
        (fun l => (F.pushedMarking M hi hJ).levelShift (fun c => -τ c)
          (blockBottom (pushOffStrands i J side flip) T.layers l)) 0) []
      (hs.items ((0, 0, (M.levelBand i (min posZ posW) (n + W) W W).map (PlanarPiece.move
        (M.siteOffset (Function.update m i (n + W)) i (min posZ posW)))) : TowerStage)) θA ∧
    (h.colour (n + W)).IsSiteShare Φ ∧ θA ≫ θ = Φ

omit hJ h in
/-- The slid component has the width beside the mark. -/
theorem width_eq : cableBase m J = W := by
  rw [F.siteLevel_beside M hi] at hw
  exact Option.some.inj hw

/-- **The identification exists**, at all shifts of the site that match those of the cables. -/
theorem exists_isTopCut (τ : Fin r → ℤ) (n : ℕ)
    {p p' : ℕ → ℤ} {g : ℤ} (hcut : M.IsCutShift i τ p p' g) :
    ∃ θ : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i n) ⟶
        h.bandArrow hw k p p' (n + W) W g,
      IsIso θ ∧ F.IsTopCut M hi hJ h hw τ n θ := by
  obtain rfl := F.width_eq M hi hw
  set m' := Function.update m i n
  set mT := Function.update m i (n + cableBase m J)
  set qP := (F.pushedMarking M hi hJ).levelShift fun c => -τ c
  obtain ⟨mid, hmid, heven, hlayers⟩ := F.layers
  obtain ⟨hpos, hlt⟩ := levelWord_name_inner T F.w_at F.w_eq
  have hD := isDoubling_pushOffStrands i J side flip
  have hcol := F.cabledWidth_update m n
  have hP : IsPushedLanes (pushOffStrands i J side flip) u
      T.layers T'.layers j₀ mid.length path := hmid ▸ F.lanes
  have inside : ∀ l L, T.layers[l]? = some L →
      ∀ x, 0 < x → x < (laneBlock (pushOffStrands i J side flip) L).length →
      qP (pushedBottom (pushOffStrands i J side flip) T.layers j₀ mid.length l + x) = 0 := by
    intro l L hL x hx₀ hx
    refine F.levelShift_pushedMarking_zero M hi hJ _ fun l' hl' => ?_
    have hb := blockBottom_succ (D := pushOffStrands i J side flip) hL
    have hl : l < T.layers.length := (List.getElem?_eq_some_iff.1 hL).1
    have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers hlt.le
    rcases Nat.lt_or_ge l l' with g | g
    · have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers (show l + 1 ≤ l' from g)
      constructor <;> intro <;> simp only [pushedBottom, hmid] <;> split <;> omega
    · have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers g
      constructor <;> intro <;> simp only [pushedBottom, hmid] <;> split <;> omega
  obtain ⟨Ml, Mu, hs⟩ := hP.exists_isPushedState (T := T) (T' := T') (a := 0) (qf := qP)
    (q := fun l => qP (blockBottom (pushOffStrands i J side flip) T.layers l))
    (q' := fun l => qP (blockBottom (pushOffStrands i J side flip) T.layers l + 2))
    (m := mT) (m' := m') (J := []) hD
    (fun b => by simp [pushOffStrands]) hlayers (List.ne_nil_of_length_pos (by omega))
    (heven _) hpos hlt (fun y => by rw [hcol]) (by simp [CarriesPairs])
    (fun _ _ _ _ _ _ _ _ _ => by simp) inside (fun _ _ => rfl) fun l hl hlT => by rw [hmid]
  obtain ⟨hγ, hd⟩ := F.isStageBlock_topStage M hi hJ hs
  set γ : TowerStage := (0, 0, (M.levelBand i (min posZ posW) (n + cableBase m J) (cableBase m J)
    (cableBase m J)).map (PlanarPiece.move (M.siteOffset mT i (min posZ posW))))
  obtain ⟨eS, eT⟩ := hs.levelTower_eq_items hγ hd
  have eν := F.chainTotal_straight hcol
  have eSite : middleTower T.layers (cableBase mT)
      (chainTotal (pushOffStrands i J side flip) T.layers path
          (grownMultiplicity T'.layers m' [])) hs.lowerBundles
      (fun l => qP (blockBottom (pushOffStrands i J side flip) T.layers l)) γ hs.upperBundles
      (fun l => qP (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) j₀ =
      M.siteTower mT i (min posZ posW)
        (fun l => qP (blockBottom (pushOffStrands i J side flip) T.layers l))
        (fun l => qP (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0
        (M.levelBand i (min posZ posW) (n + cableBase m J) (cableBase m J) (cableBase m J)) := by
    simp only [TangleMarking.siteTower, middleTower, hi]
    congr 1
    · exact take_stateTower_congr hlt.le (fun l hl => F.lowerBundles_straight M hi hJ hs hl)
        (fun _ _ => rfl) fun l t _ => congrFun eν (l, t)
    · congr 1
      rw [drop_stateTower hlt.le, drop_stateTower hlt.le]
      refine List.flatMap_congr fun l hl => stateLevel_congr ?_ rfl fun t => congrFun eν (l, t)
      obtain ⟨h₁, h₂⟩ := List.mem_range'_1.1 hl
      exact F.upperBundles_straight M hi hJ hs h₁ (by omega)
  have eCab : levelTower u T'.layers (cableBase m') (grownMultiplicity T'.layers m' []) 0 qP =
      (F.pushedMarking M hi hJ).colourTower τ m' :=
    ((F.pushedMarking M hi hJ).colourTower_eq τ m').symm
  have hS := (h.colour (n + cableBase m J)).towerAfter_siteTower
    (fun l => qP (blockBottom (pushOffStrands i J side flip) T.layers l))
    (fun l => qP (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0
    (h.isSiteWord_levelBand hw (n + cableBase m J) (cableBase m J))
  have hT := (F.pushedMarking M hi hJ).towerAfter_colourTower τ m'
  obtain ⟨θA₀, hθA₀⟩ := hs.exists_isRefinement (k := k) hγ hd
    (eSite.symm ▸ hS) (eCab.symm ▸ hT)
  obtain ⟨θA, hiso, hθA⟩ := hθA₀.exists_of_eq (hS' := hS) (hT' := hT) eSite eCab
  obtain ⟨Φ, hΦ⟩ := (h.colour (n + cableBase m J)).exists_isSiteShare (k := k)
    (q := fun l => qP (blockBottom (pushOffStrands i J side flip) T.layers l))
    (q' := fun l => qP (blockBottom (pushOffStrands i J side flip) T.layers l + 2))
    (p := p) (p' := p') (g := 0) (g' := g)
    (hβ := h.isSiteWord_levelBand hw (n + cableBase m J) (cableBase m J))
    (fun l hl => by
      rw [hi] at hl
      rw [hcut.1 l (by rw [hi]; exact hl)]
      exact F.levelShift_pushedMarking_lower M hi hJ _ hl)
    (fun l hl => by
      rw [hi] at hl
      rw [hcut.2.1 l (by rw [hi]; exact hl)]
      exact F.levelShift_pushedMarking_upper M hi hJ _ hl)
    (by
      have := F.levelShift_pushedMarking_cut M hi hJ fun c => -τ c
      have := hcut.2.2
      simp only [hi] at this ⊢
      simp only [qP]
      omega)
  have := hΦ.isIso
  exact ⟨CategoryTheory.inv θA ≫ Φ, inferInstance, mid, Ml, Mu, hs, θA, Φ, hmid, hθA, hΦ,
    IsIso.hom_inv_id_assoc θA Φ⟩

end Cut

end BandFrame

end FoamCat

end
