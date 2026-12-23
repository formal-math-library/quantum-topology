/-
The states of a band sum in which an annulus of a component off the band has passed some pieces.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandBlock
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherCuts
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PushedSteps
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.TopCut

/-!
# States of annuli off the band

A component that is neither the one slid over nor the slid one has one chain over each of its
segments, and a column over each of its points at the band.  When an annulus of it has passed
whole chains, and each column as the segment on one side of its point, the state of the band sum
is a state over the cut diagram: the turnbacks of the annulus are those of the state of the
diagram, with the word of the band on that side of the junctions at the level.

## Main definitions

* `FoamCat.BandFrame.IsOffState`: the segments of such a state.
* `FoamCat.lowerShift`, `FoamCat.upperShift`, `FoamCat.sideShift`, `FoamCat.sideGap`: its shifts.
* `FoamCat.BandFrame.IsOffCut`: its refinement from the tower with the word.

## Main results

* `FoamCat.IsOffSite.middleTower_eq_offSiteTower`: cut towers straight on one side of the
  junction.
* `FoamCat.BandFrame.middle_offState`: **the multiplicities next to the band**.
* `FoamCat.BandFrame.lowerBundles_offState`, `FoamCat.BandFrame.upperBundles_offState`: **the
  junctions**.
* `FoamCat.BandFrame.exists_isOffCut`: **the refinement exists**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- The shifts of the levels up to the cut, read at the bottoms of their blocks. -/
abbrev lowerShift (D : TangleStrand r → List (TangleStrand r)) (ls : List (TangleLayer r)) (j₀ : ℕ)
    (qf : ℕ → ℤ) (l : ℕ) : ℤ :=
  if l ≤ j₀ then qf (blockBottom D ls l) else 0

/-- The shifts of the levels from the cut on, two further layers between. -/
abbrev upperShift (D : TangleStrand r → List (TangleStrand r)) (ls : List (TangleLayer r)) (j₀ : ℕ)
    (qf : ℕ → ℤ) (l : ℕ) : ℤ :=
  if j₀ ≤ l then qf (blockBottom D ls l + 2) else 0

/-- The shifts of the tower with the word on one side: at the cut those away from the word. -/
abbrev sideShift (D : TangleStrand r → List (TangleStrand r)) (ls : List (TangleLayer r)) (j₀ : ℕ)
    (above : Bool) (qf : ℕ → ℤ) (l : ℕ) : ℤ :=
  if l < j₀ then qf (blockBottom D ls l) else if j₀ < l then qf (blockBottom D ls l + 2)
  else bif above then qf (blockBottom D ls l + 2) else qf (blockBottom D ls l)

/-- The shift of the empty stage beside the word. -/
abbrev sideGap (D : TangleStrand r → List (TangleStrand r)) (ls : List (TangleLayer r)) (j₀ : ℕ)
    (above : Bool) (qf : ℕ → ℤ) : ℤ :=
  bif above then qf (blockBottom D ls j₀) else qf (blockBottom D ls j₀ + 2)

namespace IsOffSite

variable {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ} {j P₀ n₁ n₂ : ℕ} {ν : ℕ × ℕ → ℕ}
  {W : ℕ × ℕ → List PlanarPiece} (h : IsOffSite u ls base j P₀ n₁ n₂ ν W)

include h

/-- **A cut tower with straight junctions on the side of the word** is a tower off the site. -/
theorem middleTower_eq_offSiteTower (above : Bool) {lo hi : ℕ → List (ℕ × List PlanarPiece)}
    {q q' Q : ℕ → ℤ} {g g₀ : ℤ} {β : List PlanarPiece}
    (hlo : ∀ l ≤ j, lo l = if l = j ∧ above = true then
      (offSiteMid u ls base ν j above).map (fun n => (n, [])) else configPieces u ls base ν W l)
    (hhi : ∀ l, j ≤ l → l ≤ ls.length → hi l = if l = j ∧ above = false then
      (offSiteMid u ls base ν j above).map (fun n => (n, [])) else configPieces u ls base ν W l)
    (hq : ∀ l < j, Q l = q l) (hq' : ∀ l, j < l → l ≤ ls.length → Q l = q' l)
    (hQ : (bif above then q' j else q j) = Q j) (hg : (bif above then q j else q' j) = g₀) :
    middleTower ls base ν lo q
        (0, g, β.map (PlanarPiece.move (offSiteShift u ls base ν j P₀ above))) hi q' j =
      offSiteTower u ls base j P₀ ν W above Q g g₀ β := by
  set P := configPieces u ls base ν W
  set straight := (offSiteMid u ls base ν j above).map fun n => (n, ([] : List PlanarPiece))
  obtain ⟨pre, post, hl, epre, eS, eL⟩ := stateTower_surgery_junction (μ := ν) (base := base)
    (P := P) (P' := fun l => if l = j then lo j else P l) (q := Q)
    (q' := fun l => if l = j then q j else Q l) h.lt.le (fun l hl => by simp [hl])
    (fun l hl => by simp [hl])
  obtain ⟨pre', post', -, epre', eS', eH⟩ := stateTower_surgery_junction (μ := ν) (base := base)
    (P := P) (P' := fun l => if l = j then hi j else P l) (q := Q)
    (q' := fun l => if l = j then q' j else Q l) h.lt.le (fun l hl => by simp [hl])
    (fun l hl => by simp [hl])
  obtain rfl : pre' = pre := epre'.trans epre.symm
  obtain ⟨-, rfl⟩ : stateStage ls base P Q j = stateStage ls base P Q j ∧ post' = post :=
    ⟨rfl, (List.cons.inj (List.append_cancel_left (eS'.symm.trans eS))).2⟩
  have e₁ : (stateTower ls base ν lo q).take (2 * j + 1) = (stateTower ls base ν
      (fun l => if l = j then lo j else P l) fun l => if l = j then q j else Q l).take
        (2 * j + 1) := by
    refine take_stateTower_congr h.lt.le (fun l hl => ?_) (fun l hl => ?_) fun _ _ _ => rfl
    · split_ifs with e
      · rw [e]
      · rw [hlo l hl, if_neg fun H => e H.1]
    · split_ifs with e
      · rw [e]
      · exact (hq l (lt_of_le_of_ne hl e)).symm
  have e₂ : (stateTower ls base ν hi q').drop (2 * j) = (stateTower ls base ν
      (fun l => if l = j then hi j else P l) fun l => if l = j then q' j else Q l).drop
        (2 * j) := by
    rw [drop_stateTower h.lt.le, drop_stateTower h.lt.le]
    refine List.flatMap_congr fun l hl => stateLevel_congr ?_ ?_ fun _ => rfl
    all_goals obtain ⟨h₁, h₂⟩ := List.mem_range'_1.1 hl
    all_goals split_ifs with e
    · rw [e]
    · rw [hhi l h₁ (by omega), if_neg fun H => e H.1]
    · rw [e]
    · exact (hq' l (lt_of_le_of_ne h₁ (Ne.symm e)) (by omega)).symm
  have est : ∀ (R : ℕ → List (ℕ × List PlanarPiece)) (x : ℕ → ℤ), R j = straight →
      stateStage ls base R x j = (0, x j, []) := fun R x e => by
    simp [stateStage, junctionBalance, h.pos.ne', e, straight, sideWord_straight]
  unfold middleTower offSiteTower
  rw [e₁, e₂, eL, eH, ← hl, List.take_append, List.drop_left, eS]
  simp only [List.take_of_length_le (show pre'.length ≤ pre'.length + 1 by omega),
    Nat.add_sub_cancel_left, List.take_succ_cons, List.take_zero]
  cases above
  · rw [est (fun l => if l = j then hi j else P l) _ (by
      rw [if_pos rfl, hhi j le_rfl h.lt.le, if_pos ⟨rfl, rfl⟩])]
    have e : stateStage ls base (fun l => if l = j then lo j else P l)
        (fun l => if l = j then q j else Q l) j = stateStage ls base P Q j := by
      simp only [stateStage, if_true, hlo j le_rfl]
      simp only [cond_false] at hQ
      simp [hQ, P]
    rw [e]
    simp only [cond_false] at hg
    simp [List.take_append, List.drop_append, hg, P,
      List.take_of_length_le (show pre'.length ≤ pre'.length + 1 by omega),
      List.drop_of_length_le (show pre'.length ≤ pre'.length + 1 by omega)]
  · rw [est (fun l => if l = j then lo j else P l) _ (by
      rw [if_pos rfl, hlo j le_rfl, if_pos ⟨rfl, rfl⟩])]
    have e : stateStage ls base (fun l => if l = j then hi j else P l)
        (fun l => if l = j then q' j else Q l) j = stateStage ls base P Q j := by
      simp only [stateStage, if_true, hhi j le_rfl h.lt.le]
      simp only [cond_true] at hQ
      simp [hQ, P]
    rw [e]
    simp only [cond_true] at hg
    simp [List.take_append, List.drop_append, hg, P]

end IsOffSite

namespace BandFrame

variable {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)} {side flip : Bool}
  {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}

variable (T T') (i J side flip j₀ d path) in
/-- **A state of an annulus of `c`**: `Jc` carries it along the chains of the segments `S`, and a
column as the segment on one side of its point, below the level if `above`. -/
structure IsOffState (c : Fin r) (above : Bool) (S Jc : List (ℕ × ℕ)) : Prop where
  /-- The segments of the diagram are of `c`. -/
  base_name : ∀ s ∈ S, ∃ σ, segmentAt T.layers s = some σ ∧ σ.strand.1 = some c
  /-- The segments of the band sum are of `c`. -/
  name : ∀ t ∈ Jc, ∀ τ, segmentAt T'.layers t = some τ → τ.strand.1 = some c
  /-- Chains are carried together. -/
  chain : ∀ s σ, segmentAt T.layers s = some σ → σ.strand.1 = some c →
    ∀ t ∈ path s 0, (t ∈ Jc ↔ s ∈ S)
  /-- The two layers of the band are carried alike. -/
  band : ∀ t, (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1, t) ∈ Jc ↔
    (blockBottom (pushOffStrands i J side flip) T.layers j₀, t) ∈ Jc
  /-- A column is carried as the segment on that side of its point. -/
  column : ∀ P s σ, segmentAt T.layers s = some σ → σ.strand.1 = some c →
    (σ.tail = (j₀, P) ∨ σ.head = (j₀, P)) → decide (j₀ ≤ s.1) = !above →
    ∀ t ∈ bandColumn (pushOffStrands i J side flip) u T.layers j₀ d 0 (j₀, P),
      (t ∈ Jc ↔ s ∈ S)

variable (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  {c : Fin r} {above : Bool} {S Jc : List (ℕ × ℕ)}
  (hS : IsOffState T T' i J side flip j₀ d path c above S Jc)
  (hci : c ≠ i) (hcJ : some c ≠ J)
  {mT m' : Fin r → ℕ}
  (hcol : ∀ y : TangleStrand r,
    cableBase mT y.1 = cabledWidth (cableBase m') (pushOffStrands i J side flip y))

include hci

/-- The strands of `c` stay single. -/
theorem pushOff_single {y : TangleStrand r} (hy : y.1 = some c) :
    pushOffStrands i J side flip y = [y] := by
  simp [pushOffStrands, hy, hci]

omit hci in
include hcJ in
/-- The parallels of the other strands are of other components. -/
theorem pushOff_name_ne {y x : TangleStrand r} (hy : y.1 ≠ some c)
    (hx : x ∈ pushOffStrands i J side flip y) : x.1 ≠ some c := by
  simp only [pushOffStrands] at hx
  split_ifs at hx <;> simp at hx
  all_goals rcases hx with rfl | rfl <;> first | exact hy | exact fun e => hcJ e.symm

include hcol in
/-- The two colours agree on `c`. -/
theorem cableBase_off : cableBase mT (some c) = cableBase m' (some c) := by
  rw [show cableBase mT (some c) = cableBase mT ((some c, true) : TangleStrand r).1 from rfl,
    hcol, pushOff_single hci rfl]
  simp [cabledWidth]

variable {a : ℕ} (ha : a ≤ m' c)

omit hci in
include hS ha in
/-- The segments carried have room. -/
theorem IsOffState.carriesPairs : CarriesPairs T'.layers m' a Jc :=
  carriesPairs_of_name ha hS.name

/-- The bundle at a point: at `c` the parallels, elsewhere those of the colours. -/
abbrev offRow (m' : Fin r → ℕ) (c : Fin r) (D : TangleStrand r → List (TangleStrand r))
    (y : TangleStrand r) (N : ℕ) : List ℕ :=
  if y.1 = some c then [N] else (D y).map fun x => cableBase m' x.1

include F hS hcJ

omit hci in
/-- The chains of another component carry nothing. -/
theorem IsOffState.chain_off {s t : ℕ × ℕ} {σ : Segment r} {k : ℕ}
    (hσ : segmentAt T.layers s = some σ) (hc : σ.strand.1 ≠ some c)
    (hk : k < (pushOffStrands i J side flip σ.strand).length) (ht : t ∈ path s k) :
    t ∉ Jc := fun hJ => by
  have hz := List.getElem?_eq_getElem (laneIndex_lt σ.strand.2 hk)
  obtain ⟨τ, hτ, e⟩ := (F.lanes.joins s σ hσ k _ hk hz).exists_segmentAt ht
  exact pushOff_name_ne hcJ hc (List.getElem_mem _) (e.symm.trans (hS.name t hJ τ hτ))

/-- The multiplicity of a chain. -/
theorem IsOffState.chainMultiplicity_eq {s : ℕ × ℕ} {σ : Segment r} {k : ℕ}
    (hσ : segmentAt T.layers s = some σ) (hk : k < (pushOffStrands i J side flip σ.strand).length) :
    laneMultiplicity (pushOffStrands i J side flip) T.layers path
      (grownMultiplicity T'.layers m' Jc) s k =
      cableBase m' ((pushOffStrands i J side flip σ.strand)[laneIndex (pushOffStrands i J side flip
          σ.strand).length σ.strand.2 k]'(laneIndex_lt _ hk)).1
        + if σ.strand.1 = some c ∧ s ∈ S then 2 else 0 := by
  have hz := List.getElem?_eq_getElem (laneIndex_lt σ.strand.2 hk)
  have hj := F.lanes.joins s σ hσ k _ hk hz
  obtain ⟨t, q, et⟩ := List.exists_cons_of_ne_nil hj.ne_nil
  have ht : t ∈ path s k := by simp [et]
  obtain ⟨τ, hτ, e⟩ := hj.exists_segmentAt ht
  simp only [laneMultiplicity, chainMultiplicity, hσ, Option.elim_some, hk, if_true, et,
    List.head?_cons, grownMultiplicity_eq hτ, e]
  by_cases hc : σ.strand.1 = some c
  · obtain rfl : k = 0 := by
      rw [pushOff_single hci hc] at hk
      simpa using hk
    simp [hc, hS.chain s σ hσ hc t ht]
  · simp [hc, hS.chain_off F hcJ hσ hc hk ht]

include hcol

/-- The parallels of a point on one side of it. -/
theorem IsOffState.laneRow_eq {s : ℕ × ℕ} {σ : Segment r} {y : TangleStrand r}
    (hσ : segmentAt T.layers s = some σ) (hy : y.1 = σ.strand.1) :
    laneRow (pushOffStrands i J side flip) (laneMultiplicity (pushOffStrands i J side flip)
        T.layers path (grownMultiplicity T'.layers m' Jc) s) y =
      offRow m' c (pushOffStrands i J side flip) y (grownMultiplicity T.layers mT S s) := by
  refine List.ext_getElem ?_ fun k h₁ h₂ => ?_
  · by_cases hc : y.1 = some c
    · simp [laneRow, offRow, hc, pushOff_single hci hc]
    · simp [laneRow, offRow, hc]
  have hk : k < (pushOffStrands i J side flip y).length := by simpa [laneRow] using h₁
  have hk' := laneIndex_lt y.2 hk
  obtain ⟨x, hl, hx, ex⟩ := pushOff_lane_name (i := i) (J := J) (side := side) (flip := flip)
    (y' := σ.strand) hy (List.getElem?_eq_getElem (laneIndex_lt y.2 hk')) hk'
  obtain ⟨hl', rfl⟩ := List.getElem?_eq_some_iff.1 hx
  simp only [laneIndex_laneIndex _ hk] at ex
  simp only [laneRow, List.getElem_map, List.getElem_range, hS.chainMultiplicity_eq F hci hcJ hσ hl,
    ex]
  by_cases hc : y.1 = some c
  · have hc' : σ.strand.1 = some c := hy ▸ hc
    simp only [pushOff_single hci hc, List.getElem_singleton, offRow, hc, if_true, hc', true_and,
      grownMultiplicity_eq hσ, cableBase_off hci hcol]
  · have hc' : ¬ σ.strand.1 = some c := fun e => hc (hy.trans e)
    simp [offRow, hc, hc']

/-- **The multiplicities of the segments** are those of the state of the diagram. -/
theorem IsOffState.chainTotal_eq {s : ℕ × ℕ} {σ : Segment r}
    (hσ : segmentAt T.layers s = some σ) :
    chainTotal (pushOffStrands i J side flip) T.layers path (grownMultiplicity T'.layers m' Jc) s =
      grownMultiplicity T.layers mT S s := by
  have e : chainTotal (pushOffStrands i J side flip) T.layers path (grownMultiplicity T'.layers m'
      Jc) s = (laneRow (pushOffStrands i J side flip)
      (laneMultiplicity (pushOffStrands i J side flip) T.layers path (grownMultiplicity T'.layers
          m' Jc) s) σ.strand).sum := by
    rw [chainTotal, hσ, Option.elim_some, laneRow_sum]
    refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
    simp [laneMultiplicity, hσ, List.mem_range.1 hk]
  rw [e, hS.laneRow_eq F hci hcJ hcol hσ rfl, offRow]
  by_cases hc : σ.strand.1 = some c
  · simp [hc]
  · have hs : s ∉ S := fun hs => by
      obtain ⟨σ', hσ', e'⟩ := hS.base_name s hs
      exact hc (by rw [Option.some.inj (hσ.symm.trans hσ'), e'])
    simp [hc, grownMultiplicity_eq hσ, hs, hcol, cabledWidth]

omit F hS hci hcJ hcol in
/-- A turnback between equal multiplicities is none. -/
theorem turnback_eq (a A : ℕ) : turnback a A A = [] := by
  simp [turnback]

omit F hS hcJ hcol in
/-- **A turnback on a bundle** is the turnback of `c`. -/
theorem pointPiece_offRow {y : TangleStrand r} {N₁ N₂ : ℕ}
    (h : if y.1 = some c then IsTurnback a N₁ N₂
      else N₁ = cableBase mT y.1 ∧ N₂ = cableBase mT y.1) :
    pointPiece y.2 N₁ N₂ (if y.2 then turnback a N₁ N₂ else turnback a N₂ N₁) =
      (N₁, rowWord a (pushOffStrands i J side flip y) (offRow m' c (pushOffStrands i J side flip) y
          N₁) (offRow m' c (pushOffStrands i J side flip) y N₂)) := by
  by_cases hc : y.1 = some c
  · rw [if_pos hc] at h
    rw [(pointPiece_turnback (x := y) h).1]
    simp only [offRow, hc, if_true, pushOff_single hci hc, rowWord, List.zip_cons_cons,
      List.zip_nil_right, junctionWord, List.append_nil, Nat.zero_add]
    simp [slotWord, turnback, turnbackPlace]
  · rw [if_neg hc] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [offRow, hc, if_false, turnback_eq, ite_self, rowWord_straight]
    cases y.2 <;> simp [pointPiece, turnWord]

omit F hci hcJ hcol in
/-- The values at a point of the state of the diagram. -/
theorem IsOffState.grown_cases {s : ℕ × ℕ} {σ : Segment r} {y : TangleStrand r}
    (hσ : segmentAt T.layers s = some σ) (hy : y.1 = σ.strand.1) :
    grownMultiplicity T.layers mT S s = cableBase mT y.1 ∨
      y.1 = some c ∧ grownMultiplicity T.layers mT S s = cableBase mT y.1 + 2 := by
  rw [grownMultiplicity_eq hσ, hy]
  split_ifs with h
  · obtain ⟨σ', hσ', e⟩ := hS.base_name s h
    exact Or.inr ⟨Option.some.inj (hσ.symm.trans hσ') ▸ e, rfl⟩
  · exact Or.inl rfl

omit F hS hcJ in
include ha in
/-- Two values at a point fit a turnback. -/
theorem turn_fits {y : TangleStrand r} {N₁ N₂ : ℕ}
    (e₁ : N₁ = cableBase mT y.1 ∨ y.1 = some c ∧ N₁ = cableBase mT y.1 + 2)
    (e₂ : N₂ = cableBase mT y.1 ∨ y.1 = some c ∧ N₂ = cableBase mT y.1 + 2) :
    if y.1 = some c then IsTurnback a N₁ N₂
    else N₁ = cableBase mT y.1 ∧ N₂ = cableBase mT y.1 := by
  split_ifs with hc
  · have e : cableBase mT y.1 = m' c := by
      rw [hc, cableBase_off hci hcol]
      rfl
    simp only [IsTurnback]
    rcases e₁ with e₁ | ⟨-, e₁⟩ <;> rcases e₂ with e₂ | ⟨-, e₂⟩ <;> omega
  · exact ⟨e₁.resolve_right fun h => hc h.1, e₂.resolve_right fun h => hc h.1⟩

omit F hS hci hcJ in
/-- The parallels of a bundle together. -/
theorem sum_offRow {y : TangleStrand r} {N : ℕ}
    (e : N = cableBase mT y.1 ∨ y.1 = some c ∧ N = cableBase mT y.1 + 2) :
    (offRow m' c (pushOffStrands i J side flip) y N).sum = N := by
  by_cases hc : y.1 = some c
  · simp [offRow, hc]
  · rw [e.resolve_right fun h => hc h.1, hcol]
    simp [offRow, hc, cabledWidth]

/-- The bundles below and above a point of the diagram. -/
theorem IsOffState.rows_eq {l P : ℕ} {y : TangleStrand r} (hl : l ≤ T.layers.length)
    (hy : (levelWord u T.layers l)[P]? = some y) :
    let ν := grownMultiplicity T.layers mT S
    let f := laneMultiplicity (pushOffStrands i J side flip) T.layers path (grownMultiplicity
        T'.layers m' Jc)
    (∃ A, (belowMultiplicities u T.layers (cableBase mT) ν l)[P]? = some A ∧
        (belowRows (pushOffStrands i J side flip) u T.layers (cableBase m') f l)[P]? = some (offRow
            m' c (pushOffStrands i J side flip) y A) ∧
        (A = cableBase mT y.1 ∨ y.1 = some c ∧ A = cableBase mT y.1 + 2)) ∧
      ∃ B, (aboveMultiplicities u T.layers (cableBase mT) ν l)[P]? = some B ∧
        (aboveRows (pushOffStrands i J side flip) u T.layers (cableBase m') f l)[P]? = some (offRow
            m' c (pushOffStrands i J side flip) y B) ∧
        (B = cableBase mT y.1 ∨ y.1 = some c ∧ B = cableBase mT y.1 + 2) := by
  intro ν f
  have arc : ∀ b : Bool, ((none, b) : TangleStrand r).1 ≠ some c := fun b => by simp
  constructor
  · rcases l with _ | l
    · have hy' : y.1 ≠ some c := by
        simp only [levelWord, List.getElem?_map, Option.map_eq_some_iff] at hy
        obtain ⟨b, -, rfl⟩ := hy
        exact arc b
      exact ⟨cableBase mT y.1, by simp [belowMultiplicities, hy],
        by simp [belowRows, hy, offRow, hy'], Or.inl rfl⟩
    · have hll := List.getElem?_eq_getElem (show l < T.layers.length by omega)
      obtain ⟨t, σ, ht, hσ, ec, -⟩ := (exists_segment_of_slots (k := P) hll).2 _ rfl y
        (by simpa [levelWord, hll] using hy)
      refine ⟨ν (l, t), by simp [belowMultiplicities, hll, ht], ?_,
        hS.grown_cases hσ ec.symm⟩
      simp [belowRows, hll, List.getElem?_zipWith, hy, ht, f,
        hS.laneRow_eq F hci hcJ hcol hσ ec.symm, ν]
  · rcases hl.lt_or_eq with hlt | rfl
    · have hll := List.getElem?_eq_getElem hlt
      obtain ⟨t, σ, ht, hσ, ec, -⟩ := (exists_segment_of_slots (k := P) hll).1 _ rfl y
        (by rw [← (levelWord_eq T.isPath).1 l _ hll]; exact hy)
      refine ⟨ν (l, t), by simp [aboveMultiplicities, hll, ht], ?_,
        hS.grown_cases hσ ec.symm⟩
      simp [aboveRows, hll, List.getElem?_zipWith, hy, ht, f,
        hS.laneRow_eq F hci hcJ hcol hσ ec.symm, ν]
    · have hy' : y.1 ≠ some c := by
        rw [(levelWord_eq T.isPath).2, List.getElem?_map, Option.map_eq_some_iff] at hy
        obtain ⟨b, -, rfl⟩ := hy
        exact arc b
      exact ⟨cableBase mT y.1, by simp [aboveMultiplicities, hy],
        by simp [aboveRows, hy, offRow, hy'], Or.inl rfl⟩

variable {mid : List (TangleLayer r)} {qf q q' : ℕ → ℤ} {Ml Mu : List (List ℕ)}
  (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ (cableBase mT) (cableBase m')
    (grownMultiplicity T'.layers m' Jc) a qf
    (laneMultiplicity (pushOffStrands i J side flip) T.layers path
      (grownMultiplicity T'.layers m' Jc))
    (grownMultiplicity T.layers mT S) q q' Ml Mu)

include hs

/-- **The bundles next to the band**: those of the side of the word. -/
theorem middleRows_offState {P : ℕ} {y : TangleStrand r}
    (hy : (levelWord u T.layers j₀)[P]? = some y) :
    ∃ (s : ℕ × ℕ) (σ : Segment r), segmentAt T.layers s = some σ ∧ y.1 = σ.strand.1 ∧
      (offSiteMid u T.layers (cableBase mT) (grownMultiplicity T.layers mT S) j₀ above)[P]? =
        some (grownMultiplicity T.layers mT S s) ∧
      Ml[P]? = some (offRow m' c (pushOffStrands i J side flip) y (grownMultiplicity T.layers mT S
          s)) := by
  obtain ⟨j', rfl⟩ : ∃ j', j₀ = j' + 1 := ⟨j₀ - 1, by have := hs.pos; omega⟩
  obtain ⟨t, t', σ, σ', g, g', c₁, c₂, E, E', -, -, hν⟩ := exists_pointSegments T.isPath hs.lt hy
  obtain ⟨t₀, σ₀, g₀, hn₀, e₀, E₀, hside⟩ : ∃ (s : ℕ × ℕ) (σ₀ : Segment r),
      segmentAt T.layers s = some σ₀ ∧ y.1 = σ₀.strand.1 ∧
      (offSiteMid u T.layers (cableBase mT) (grownMultiplicity T.layers mT S) (j' + 1) above)[P]? =
        some (grownMultiplicity T.layers mT S s) ∧
      (σ₀.tail = (j' + 1, P) ∨ σ₀.head = (j' + 1, P)) ∧ decide (j' + 1 ≤ s.1) = !above := by
    cases above
    · exact ⟨_, _, g', c₂.symm, (hν (cableBase mT) _).2, E', by simp⟩
    · exact ⟨_, _, g, c₁.symm, (hν (cableBase mT) _).1, E, by simp⟩
  refine ⟨t₀, σ₀, g₀, hn₀, e₀, ?_⟩
  obtain ⟨hMl, eMl⟩ := hs.above_lower
  set B := blockBottom (pushOffStrands i J side flip) T.layers (j' + 1)
  obtain ⟨l₀, hl₀⟩ : ∃ l, T'.layers[B]? = some l := by
    obtain ⟨_, _, _, _, -, -, -, h₁, -⟩ := F.exists_bandLayers
    exact ⟨_, h₁⟩
  -- the multiplicities at the parallels of the point
  have value : ∀ o (ho : o < (pushOffStrands i J side flip y).length),
      (aboveMultiplicities u T'.layers (cableBase m') (grownMultiplicity T'.layers m' Jc) B)[
          flatPlace (pushOffStrands i J side flip) (levelWord u T.layers (j' + 1)) P o]? =
        some (cableBase m' (pushOffStrands i J side flip y)[o].1 +
          if y.1 = some c ∧ t₀ ∈ S then 2 else 0) := by
    intro o ho
    set n := flatPlace (pushOffStrands i J side flip) (levelWord u T.layers (j' + 1)) P o with hn
    have hx : ((levelWord u T.layers (j' + 1)).flatMap (pushOffStrands i J side flip))[n]? = some
        (pushOffStrands i J side flip y)[o] := by
      rw [hn, getElem?_flatMap_flatPlace hy ho, List.getElem?_eq_getElem ho]
    obtain ⟨b, τ, hb, hτ, ec, -⟩ := (exists_segment_of_slots (k := n) hl₀).1 _ rfl
        ((pushOffStrands i J side flip y)[o]'ho) (by
      rw [← (levelWord_eq T'.isPath).1 B _ hl₀, show levelWord u T'.layers B = _ from
        hs.levelWord_boundary.1 le_rfl]
      exact hx)
    rw [aboveMultiplicities, hl₀, Option.elim_some, List.getElem?_map, hb, Option.map_some,
      grownMultiplicity_eq hτ, ec]
    by_cases hc : y.1 = some c
    · have hlen : (pushOffStrands i J side flip y).length = 1 := by simp [pushOff_single hci hc]
      obtain rfl : o = 0 := by omega
      have hn' : n = lanePlace (pushOffStrands i J side flip) (levelWord u T.layers (j' + 1)) P 0
          := by
        rw [hn, lanePlace_eq hy, hlen]
        cases y.2 <;> rfl
      obtain ⟨n₁, n₂⟩ := F.lanePlace_ne (a := 0) (c₀ := some c) (c := some c) (f := false)
        (fun _ h => pushOff_other (fun e => hci (Option.some.inj e)) h) (p := P) (b := y.2)
        (by rw [hy]; obtain ⟨y₁, y₂⟩ := y; obtain rfl : y₁ = some c := hc; rfl)
        (fun h => by
          obtain rfl := Option.some.inj ((h.1 ▸ hy).symm.trans F.z_at)
          exact hcJ (hc.symm.trans F.z_eq))
        (fun h => by
          obtain rfl := Option.some.inj ((h.1 ▸ hy).symm.trans F.w_at)
          exact hci (Option.some.inj (hc.symm.trans F.w_eq)))
      rw [← hn'] at n₁ n₂
      obtain ⟨τ', hτ', E'⟩ := Joins.exists_first (F.columns n _ hx n₁ n₂)
      obtain ⟨l', hl', hm'⟩ := segmentAt_eq_some.1 hτ'
      obtain rfl := Option.some.inj (hl₀.symm.trans hl')
      have hb' : (if n < d then n else n - 1) = b := by
        rcases ((isEnd_layerSegments hm').1 (B, n)).1 E' with h | h
        · exact Option.some.inj (h.2.symm.trans hb)
        · exact absurd h.1 (by omega)
      have hmem : (B, b) ∈ bandColumn (pushOffStrands i J side flip) u T.layers (j' + 1) d 0 (j' +
          1, P) := by
        rw [bandColumn, ← hn', if_neg (not_or.2 ⟨n₁, n₂⟩), hb']
        exact List.mem_cons_self
      simp [hc, hS.column P t₀ σ₀ g₀ (hn₀.symm.trans hc) E₀ hside _ hmem]
    · have hJ : (B, b) ∉ Jc := fun hJ =>
        pushOff_name_ne hcJ hc (List.getElem_mem ho) (ec.symm.trans (hS.name _ hJ τ hτ))
      simp [hc, hJ]
  obtain ⟨L, gL, lL, fL⟩ := getElem?_flatten_flatPlace hMl hy
  rw [gL, Option.some.injEq]
  refine List.ext_getElem ?_ fun o ho ho' => ?_
  · by_cases hc : y.1 = some c <;> simp [offRow, hc, lL, pushOff_single hci]
  have hoD : o < (pushOffStrands i J side flip y).length := lL ▸ ho
  have := (fL o hoD).1
  rw [← eMl, value o hoD, List.getElem?_eq_getElem ho, Option.some.injEq] at this
  rw [← this]
  by_cases hc : y.1 = some c
  · simp [offRow, hc, pushOff_single hci hc, grownMultiplicity_eq g₀, ← hn₀,
      cableBase_off hci hcol]
  · simp [offRow, hc]

/-- **The multiplicities next to the band** are those of the side of the word. -/
theorem middle_offState :
    Ml.map List.sum =
      offSiteMid u T.layers (cableBase mT) (grownMultiplicity T.layers mT S) j₀ above := by
  obtain ⟨e₁, e₂⟩ := length_levelMultiplicities (u := u) (base := cableBase mT)
    (μ := grownMultiplicity T.layers mT S) T.isPath hs.lt.le
  have hlen := hs.above_lower.1.length_eq
  have hmid : (offSiteMid u T.layers (cableBase mT) (grownMultiplicity T.layers mT S) j₀
      above).length = (levelWord u T.layers j₀).length := by
    cases above <;> simp [offSiteMid, e₁, e₂]
  refine List.ext_getElem? fun P => ?_
  rcases hy : (levelWord u T.layers j₀)[P]? with _ | y
  · rw [List.getElem?_eq_none_iff] at hy
    simp [List.getElem?_eq_none (show Ml.length ≤ P by omega),
      List.getElem?_eq_none (show _ ≤ P from hmid.trans_le hy)]
  · obtain ⟨s, σ, hσ, hn, e, eM⟩ := F.middleRows_offState hS hci hcJ hcol hs hy
    rw [List.getElem?_map, eM, Option.map_some, e, sum_offRow hcol (hS.grown_cases hσ hn)]

omit F hS hci hcJ hcol hs in
/-- A level of equal multiplicities without words is straight. -/
theorem levelPieces_straight {w : List (TangleStrand r)} {A : List ℕ}
    {W : ℕ × ℕ → List PlanarPiece} {l : ℕ} (hA : A.length = w.length)
    (hW : ∀ P, W (l, P) = []) : levelPieces w A A W l = A.map fun n => (n, []) := by
  refine List.ext_getElem (by simp [levelPieces, hA]) fun P h₁ h₂ => ?_
  simp only [levelPieces, List.getElem_mapIdx, List.getElem_zip, hW, List.getElem_map]
  cases (w[P]'(by simp at h₂; omega)).2 <;> simp [pointPiece, turnWord]

include ha

omit F hS hcJ hs in
/-- The words of a bundle on one side. -/
theorem offBundle {l P : ℕ} {y : TangleStrand r} {A B : ℕ}
    (hy : (levelWord u T.layers l)[P]? = some y)
    (hA : A = cableBase mT y.1 ∨ y.1 = some c ∧ A = cableBase mT y.1 + 2)
    (hB : B = cableBase mT y.1 ∨ y.1 = some c ∧ B = cableBase mT y.1 + 2)
    {W : List PlanarPiece}
    (hW : (belowMultiplicities u T.layers (cableBase mT) (grownMultiplicity T.layers mT S) l)[P]? =
          some A ∧
        (aboveMultiplicities u T.layers (cableBase mT) (grownMultiplicity T.layers mT S) l)[P]? =
          some B ∧
        W = turnbackWords u T.layers (cableBase mT) (grownMultiplicity T.layers mT S) a (l, P) ∨
      A = B ∧ W = []) :
    pointPiece y.2 A B W =
      (A, rowWord a (pushOffStrands i J side flip y) (offRow m' c (pushOffStrands i J side flip) y
          A) (offRow m' c (pushOffStrands i J side flip) y B)) := by
  have h := turn_fits hci hcol ha hA hB
  rw [← pointPiece_offRow hci h]
  rcases hW with ⟨hA', hB', rfl⟩ | ⟨rfl, rfl⟩
  · simp [turnbackWords, hy, hA', hB']
  · simp [turnback_eq]

/-- **The junctions below the band.** -/
theorem lowerBundles_offState {l : ℕ} (hl : l ≤ j₀) :
    hs.lowerBundles l =
      if l = j₀ ∧ above = true then
        (offSiteMid u T.layers (cableBase mT) (grownMultiplicity T.layers mT S) j₀ above).map
          fun n => (n, [])
      else configPieces u T.layers (cableBase mT) (grownMultiplicity T.layers mT S)
        (turnbackWords u T.layers (cableBase mT) (grownMultiplicity T.layers mT S) a) l := by
  set ν := grownMultiplicity T.layers mT S
  set W := turnbackWords u T.layers (cableBase mT) ν a
  have hlT := hl.trans hs.lt.le
  have eM := F.middle_offState hS hci hcJ hcol hs
  obtain ⟨eA, -⟩ := length_levelMultiplicities (u := u) (base := cableBase mT) (μ := ν) T.isPath hlT
  rw [hs.lowerBundles_eq_lowerPieces
    (W := fun Q => if Q.1 = j₀ ∧ above = true then [] else W Q) hl fun P y A B hy hA hB => ?_]
  · simp only [lowerPieces, eM]
    split_ifs with h₁ h₂ h₃
    · obtain ⟨-, rfl⟩ := h₂
      rw [h₁] at eA ⊢
      exact levelPieces_straight eA fun P => by simp
    · obtain rfl : above = false := by simpa [h₁] using h₂
      simp [configPieces, levelPieces, offSiteMid, h₁, ν]
    · exact absurd h₃.1 h₁
    · simp [configPieces, levelPieces, h₁, ν]
  obtain ⟨⟨NA, bA, rA, vA⟩, NB', bB', rB', vB'⟩ := hS.rows_eq F hci hcJ hcol hlT hy
  obtain rfl := Option.some.inj (hA.symm.trans rA)
  rw [sum_offRow hcol vA]
  by_cases hl₀ : l = j₀
  · subst hl₀
    rw [if_pos rfl] at hB
    obtain ⟨s, σ, hσ, hn, e, eR⟩ := F.middleRows_offState hS hci hcJ hcol hs hy
    obtain rfl := Option.some.inj (hB.symm.trans eR)
    have vB := hS.grown_cases (mT := mT) hσ hn
    rw [sum_offRow hcol vB]
    refine offBundle (S := S) hci hcol ha hy vA vB ?_
    cases above <;> simp only [offSiteMid, cond_true, cond_false] at e
    · exact Or.inl ⟨bA, e, by simp [W, ν]⟩
    · exact Or.inr ⟨Option.some.inj (bA.symm.trans e), by simp⟩
  · rw [if_neg hl₀] at hB
    obtain rfl := Option.some.inj (hB.symm.trans rB')
    rw [sum_offRow hcol vB']
    exact offBundle (S := S) hci hcol ha hy vA vB' (Or.inl ⟨bA, bB', by simp [hl₀, W, ν]⟩)

/-- **The junctions above the band.** -/
theorem upperBundles_offState (hMu : Mu = Ml) {l : ℕ} (hl : j₀ ≤ l) (hlT : l ≤ T.layers.length) :
    hs.upperBundles l =
      if l = j₀ ∧ above = false then
        (offSiteMid u T.layers (cableBase mT) (grownMultiplicity T.layers mT S) j₀ above).map
          fun n => (n, [])
      else configPieces u T.layers (cableBase mT) (grownMultiplicity T.layers mT S)
        (turnbackWords u T.layers (cableBase mT) (grownMultiplicity T.layers mT S) a) l := by
  set ν := grownMultiplicity T.layers mT S
  set W := turnbackWords u T.layers (cableBase mT) ν a
  have eM := F.middle_offState hS hci hcJ hcol hs
  obtain ⟨-, eB⟩ := length_levelMultiplicities (u := u) (base := cableBase mT) (μ := ν) T.isPath hlT
  rw [hs.upperBundles_eq_upperPieces
    (W := fun Q => if Q.1 = j₀ ∧ above = false then [] else W Q) hlT fun P y A B hy hA hB => ?_]
  · simp only [upperPieces, hMu, eM]
    split_ifs with h₁ h₂ h₃
    · obtain ⟨-, rfl⟩ := h₂
      rw [h₁] at eB ⊢
      exact levelPieces_straight eB fun P => by simp
    · obtain rfl : above = true := by simpa [h₁] using h₂
      simp [configPieces, levelPieces, offSiteMid, h₁, ν]
    · exact absurd h₃.1 h₁
    · simp [configPieces, levelPieces, h₁, ν]
  obtain ⟨⟨NA', bA', rA', vA'⟩, NB, bB, rB, vB⟩ := hS.rows_eq F hci hcJ hcol hlT hy
  obtain rfl := Option.some.inj (hB.symm.trans rB)
  rw [sum_offRow hcol vB]
  by_cases hl₀ : l = j₀
  · subst hl₀
    rw [if_pos rfl, hMu] at hA
    obtain ⟨s, σ, hσ, hn, e, eR⟩ := F.middleRows_offState hS hci hcJ hcol hs hy
    obtain rfl := Option.some.inj (hA.symm.trans eR)
    have vA := hS.grown_cases (mT := mT) hσ hn
    rw [sum_offRow hcol vA]
    refine offBundle (S := S) hci hcol ha hy vA vB ?_
    cases above <;> simp only [offSiteMid, cond_true, cond_false] at e
    · exact Or.inr ⟨Option.some.inj (e.symm.trans bB), by simp⟩
    · exact Or.inl ⟨e, bB, by simp [W, ν]⟩
  · rw [if_neg hl₀] at hA
    obtain rfl := Option.some.inj (hA.symm.trans rA')
    rw [sum_offRow hcol vA']
    exact offBundle (S := S) hci hcol ha hy vA' vB (Or.inl ⟨bA', bB, by simp [hl₀, W, ν]⟩)

omit hs ha

variable (M : TangleMarking T) (hi : M.point i = (j₀, posW)) {k : Type} [Field k]

/-- The word of the band between the two bundles. -/
abbrev offBand (m' : Fin r → ℕ) (J : Option (Fin r)) (M : TangleMarking T) (i : Fin r)
    (P₀ : ℕ) : List PlanarPiece :=
  M.levelBand i P₀ (m' i + cableBase m' J) (cableBase m' J) (cableBase m' J)

variable {n₁ n₂ : ℕ} (K : IsOffSite u T.layers (cableBase mT) j₀ (min posZ posW) n₁ n₂
  (grownMultiplicity T.layers mT S)
  (turnbackWords u T.layers (cableBase mT) (grownMultiplicity T.layers mT S) a))
  (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) (offBand m' J M i (min posZ posW)))

omit hS hci hcJ hcol in
/-- **The refinement of a state from the tower with the band**, on the side of the state. -/
def IsOffCut (_ : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY) (Jc : List
    (ℕ × ℕ)) (qf : ℕ → ℤ)
    {q : ℕ → ℤ} {g₀ : ℤ} {P : List TowerStage} {hP : towerAfter u.length P = v.length}
    (θ : K.offArrow k above q 0 g₀ hβ ⟶ towerArrow k u.length P hP) : Prop :=
  ∃ (mid : List (TangleLayer r)) (Ml Mu : List (List ℕ))
    (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ (cableBase mT) (cableBase m')
      (grownMultiplicity T'.layers m' Jc) a qf
      (laneMultiplicity (pushOffStrands i J side flip) T.layers path
        (grownMultiplicity T'.layers m' Jc))
      (grownMultiplicity T.layers mT S)
      (lowerShift (pushOffStrands i J side flip) T.layers j₀ qf)
      (upperShift (pushOffStrands i J side flip) T.layers j₀ qf) Ml Mu),
    mid.length = 2 ∧
    IsRefinement u.length (stateStage T.layers (cableBase mT) hs.lowerBundles
        (lowerShift (pushOffStrands i J side flip) T.layers j₀ qf) 0) []
      (hs.items ((0, 0, (offBand m' J M i (min posZ posW)).map (PlanarPiece.move (offSiteShift u
        T.layers (cableBase mT) (grownMultiplicity T.layers mT S) j₀ (min posZ posW)
        above))) : TowerStage)) θ

include hi

omit K hβ in
/-- **The block of the band in a state.** -/
theorem isStageBlock_offState {qf q q' : ℕ → ℤ} {mid : List (TangleLayer r)}
    {Ml Mu : List (List ℕ)}
    (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ (cableBase mT) (cableBase m')
      (grownMultiplicity T'.layers m' Jc) a qf
      (laneMultiplicity (pushOffStrands i J side flip) T.layers path
        (grownMultiplicity T'.layers m' Jc))
      (grownMultiplicity T.layers mT S) q q' Ml Mu)
    (hB : qf (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) = 0) :
    let γ : TowerStage := (0, 0, (offBand m' J M i (min posZ posW)).map (PlanarPiece.move
      (offSiteShift u T.layers (cableBase mT) (grownMultiplicity T.layers mT S) j₀ (min posZ posW)
        above)))
    IsStageBlock (sideTops (hs.lowerBundles j₀)).sum (sideBottoms (hs.upperBundles j₀)).sum
        [γ] hs.middle ∧
      blockShift [γ] hs.middle = 0 ∧ Mu = Ml := by
  obtain ⟨h₁, h₂, h₃, -⟩ := F.isStageBlock_band_offSite hs (fun t ht τ hτ =>
    ⟨fun e => hci (Option.some.inj ((hS.name t ht τ hτ).symm.trans e)),
      fun e => hcJ ((hS.name t ht τ hτ).symm.trans e)⟩) hS.band M hi
  rw [hB, F.middle_offState hS hci hcJ hcol hs] at h₁ h₂
  exact ⟨h₁, h₂, h₃⟩

include ha

/-- **The refinement exists**, where the shifts inside the blocks and the band vanish. -/
theorem exists_isOffCut {qf : ℕ → ℤ}
    (hB : qf (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) = 0)
    (hin : ∀ l L, T.layers[l]? = some L → ∀ x, 0 < x → x < (laneBlock
        (pushOffStrands i J side flip) L).length →
      qf (pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 l + x) = 0)
    {q : ℕ → ℤ} {g₀ : ℤ}
    (eq : q = sideShift (pushOffStrands i J side flip) T.layers j₀ above qf)
    (eg : g₀ = sideGap (pushOffStrands i J side flip) T.layers j₀ above qf)
    {P : List TowerStage}
    (eP : P = levelTower u T'.layers (cableBase m') (grownMultiplicity T'.layers m' Jc) a qf)
    (hT : towerAfter u.length P = v.length) :
    ∃ θ : K.offArrow k above q 0 g₀ hβ ⟶ towerArrow k u.length P hT,
      IsIso θ ∧ F.IsOffCut M K hβ Jc qf θ := by
  subst eq eg eP
  obtain ⟨mid, hmid, heven, hlayers⟩ := F.layers
  have hP : IsPushedLanes (pushOffStrands i J side flip) u T.layers T'.layers j₀ mid.length path :=
      hmid ▸ F.lanes
  obtain ⟨Ml, Mu, hs⟩ := hP.exists_laneState (T := T) (T' := T') (m := mT) (m' := m') (a := a)
    (qf := qf) (q := lowerShift (pushOffStrands i J side flip) T.layers j₀ qf) (q' := upperShift
        (pushOffStrands i J side flip) T.layers j₀ qf)
    (ν := grownMultiplicity T.layers mT S) (Js := Jc)
    (isDoubling_pushOffStrands i J side flip) (fun b => by simp [pushOffStrands]) hlayers
    (List.ne_nil_of_length_pos (by omega)) (heven _) K.pos K.lt (fun y => by rw [hcol])
    (hS.carriesPairs ha)
    (fun s σ x hσ hx t ht t' ht' h => by
      by_cases hc : σ.strand.1 = some c
      · obtain rfl : x = 0 := by simpa [pushOff_single hci hc] using hx
        exact (hS.chain s σ hσ hc t' ht').2 ((hS.chain s σ hσ hc t ht).1 h)
      · exact absurd h (hS.chain_off F hcJ hσ hc hx ht))
    (by rw [hmid]; exact hin) (fun l hl => (if_pos hl).symm)
    (fun l hl _ => by rw [hmid]; exact (if_pos hl).symm)
    (fun s σ hσ => hS.chainTotal_eq F hci hcJ hcol hσ)
  obtain ⟨hγ, hd, hMu⟩ := F.isStageBlock_offState hS hci hcJ hcol M hi hs hB
  have eS : middleTower T.layers (cableBase mT) (grownMultiplicity T.layers mT S) hs.lowerBundles
      (lowerShift (pushOffStrands i J side flip) T.layers j₀ qf) (0, 0, (offBand m' J M i (min posZ
          posW)).map (PlanarPiece.move
        (offSiteShift u T.layers (cableBase mT) (grownMultiplicity T.layers mT S) j₀
          (min posZ posW) above))) hs.upperBundles (upperShift (pushOffStrands i J side flip)
              T.layers j₀ qf) j₀ =
      offSiteTower u T.layers (cableBase mT) j₀ (min posZ posW)
        (grownMultiplicity T.layers mT S)
        (turnbackWords u T.layers (cableBase mT) (grownMultiplicity T.layers mT S) a) above
        (sideShift (pushOffStrands i J side flip) T.layers j₀ above qf) 0 (sideGap
            (pushOffStrands i J side flip) T.layers j₀ above qf)
        (offBand m' J M i (min posZ posW)) := by
    refine K.middleTower_eq_offSiteTower above
      (fun l hl => F.lowerBundles_offState hS hci hcJ hcol ha hs hl)
      (fun l hl hlT => F.upperBundles_offState hS hci hcJ hcol ha hs hMu hl hlT)
      (fun l hl => ?_) (fun l hl _ => ?_) ?_ ?_
    · simp [sideShift, lowerShift, hl, hl.le]
    · simp [sideShift, upperShift, hl, hl.le, hl.not_gt]
    · cases above <;> simp [sideShift, lowerShift, upperShift]
    · cases above <;> simp [sideGap, lowerShift, upperShift]
  obtain ⟨θ₀, hθ₀⟩ := hs.exists_isRefinement (k := k) hγ hd
    (eS.symm ▸ K.towerAfter_offSiteTower above T.isPath hβ _ _ _) hT
  obtain ⟨θ, hiso, hθ⟩ := hθ₀.exists_of_eq
    (hS' := K.towerAfter_offSiteTower above T.isPath hβ _ _ _)
    (hT' := hT) eS rfl
  exact ⟨θ, hiso, mid, Ml, Mu, hs, hmid, hθ⟩

end BandFrame

end FoamCat

end
