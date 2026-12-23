/-
The stations of the way of a component off the band.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkRotation
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OffSiteCarried
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherPieces

/-!
# Stations of annuli off the band

The way of a component that is neither the slid one nor the one slid over is made of a chain for
each segment, followed by a bridge where the segment ends at the band.  At a station the annulus
has passed the chains of the first `n` segments and the bridges of the first `x`, one less at
most; it is then a state off the band, on the side of the segment number `x`.  The shifts of the
band sum there are those of the diagram, the shifts at the level shared between the two sides.

## Main results

* `FoamCat.BandFrame.sides_at_band`, `FoamCat.BandFrame.sides_around`: segments that meet at the
  band lie on opposite sides.
* `FoamCat.BandFrame.isOffState_passed`: states off the band by the bridges passed.
* `FoamCat.BandFrame.isOffState_station`: **the stations are states off the band**.
* `FoamCat.BandFrame.sideShift_pushedMarking`: their shifts.
* `FoamCat.BandFrame.isCarried_offStep`, `FoamCat.BandFrame.isCarried_offFlip`: **the moves
  between two stations are carried**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.BandFrame

variable {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) {c : Fin r}

omit F in
/-- **Two segments that meet at the level lie on opposite sides of it.** -/
theorem sides_at_band (hpos : 0 < j₀) (hlt : j₀ < T.layers.length) {x : ℕ}
    (hx : x + 1 < (M.path c).length) (hj : (M.pathPoint c (x + 1)).1 = j₀) :
    decide (j₀ ≤ (M.path c)[x].1) = !decide (j₀ ≤ (M.path c)[x + 1].1) := by
  obtain ⟨j', rfl⟩ : ∃ j', j₀ = j' + 1 := ⟨j₀ - 1, by omega⟩
  obtain ⟨-, hP'⟩ := M.pathPoint_valid c (x + 1)
  rw [hj] at hP'
  obtain ⟨t, t', σ, σ', g, g', c₁, c₂, E, E', -, -, -⟩ := exists_pointSegments T.isPath hlt
    (List.getElem?_eq_getElem hP')
  obtain ⟨ρ, hρ, cρ, tρ, hdρ⟩ := M.exists_pathSegment c (show x < (M.path c).length by omega)
  have hc : (levelWord u T.layers (j' + 1))[(M.pathPoint c (x + 1)).2].1 = some c := by
    have e := strand_of_end T.isPath hρ (Or.inr hdρ)
    rw [hj, List.getElem?_eq_getElem hP', Option.some.injEq] at e
    rw [e, cρ]
  -- both segments at the point are among the two
  have index : ∀ {s : ℕ × ℕ} {υ : Segment r}, segmentAt T.layers s = some υ →
      υ.strand.1 = some c → (υ.tail = (j' + 1, (M.pathPoint c (x + 1)).2) ∨
        υ.head = (j' + 1, (M.pathPoint c (x + 1)).2)) →
      s = (M.path c)[x] ∨ s = (M.path c)[x + 1] := fun {s υ} hυ cυ e => by
    have eP : M.pathPoint c (x + 1) = (j' + 1, (M.pathPoint c (x + 1)).2) := Prod.ext hj rfl
    obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem ((M.isCircuit c).2 _ _ hυ cυ)
    obtain ⟨τ, hτ, -, tτ, hdτ⟩ := M.exists_pathSegment c hy
    obtain rfl := Option.some.inj (hυ.symm.trans hτ)
    rcases e with e | e
    · obtain rfl : y = x + 1 := (M.pathPoint_inj c hy hx ((tτ.symm.trans e).trans eP.symm)).2
      exact .inr rfl
    · rcases (show y + 1 < (M.path c).length ∨ y + 1 = (M.path c).length by omega) with h | h
      · have := (M.pathPoint_inj c h hx ((hdτ.symm.trans e).trans eP.symm)).2
        obtain rfl : y = x := by omega
        exact .inl rfl
      · rw [h, M.pathPoint_length] at hdτ
        have := (M.pathPoint_inj c (show 0 < (M.path c).length by omega) hx
          ((hdτ.symm.trans e).trans eP.symm)).2
        omega
  have h₀ := index g (c₁.trans hc) E
  have h₁ := index g' (c₂.trans hc) E'
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁ <;> simp [← h₀, ← h₁] at *

omit F in
/-- **Segments that follow one another around at the level lie on opposite sides of it.** -/
theorem sides_around (hpos : 0 < j₀) (hlt : j₀ < T.layers.length) {x : ℕ}
    (hx : x < (M.path c).length) (hj : (M.pathPoint c (x + 1)).1 = j₀) :
    decide (j₀ ≤ (M.path c)[x].1) = !decide (j₀ ≤ ((M.path c)[(x + 1) % (M.path c).length]'
      (Nat.mod_lt _ (by omega))).1) := by
  rcases Nat.lt_or_ge (x + 1) (M.path c).length with h | h
  · simpa [Nat.mod_eq_of_lt h] using sides_at_band M hpos hlt h hj
  · have := M.one_lt_length_path c
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    obtain ⟨M', h', e⟩ := M.exists_isMarkTurn c
    have hy : y + 1 < (M'.path c).length := by rw [h'.length_path]; omega
    have := sides_at_band M' hpos hlt hy (by rw [h'.pathPoint_eq]; exact hj)
    simp only [e, List.getElem_rotate, Nat.mod_eq_of_lt hx] at this
    exact this

variable (hci : c ≠ i) (hcJ : some c ≠ J) (hc₀ : (M.point c).1 ≠ j₀)

omit F in
include hci in
/-- The lane of a strand of `c`. -/
theorem pushOff_offLane {y : TangleStrand r} (hy : y.1 = some c) :
    0 < (pushOffStrands i J side flip y).length ∧
      (pushOffStrands i J side flip y)[laneIndex (pushOffStrands i J side flip y).length y.2 0]? =
        some (some c, y.2 != false) :=
  pushOff_other (fun e => hci (Option.some.inj e)) hy

/-- A bridge lies in the two layers of the band, both segments of it. -/
theorem bridge_layers {s t : ℕ × ℕ} {l : ℕ}
    (h : t ∈ laneBridge T.layers j₀
      (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d 0) s) :
    (t.1 = blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
        t.1 = blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) ∧
      ((l = blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
          l = blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) →
        (l, t.2) ∈ laneBridge T.layers j₀
          (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d 0) s) := by
  obtain ⟨σ, hσ, hj, ht⟩ := mem_laneBridge h
  obtain ⟨n₁, n₂, hl, e⟩ := mem_bandColumn ht
  refine ⟨hl, fun hl' => ?_⟩
  simp only [laneBridge, hσ, Option.elim_some, hj, if_true, bandColumn, n₁, n₂, or_self, if_false]
  rcases hl' with rfl | rfl <;> rw [e] <;> split_ifs <;> simp

include F hci in
/-- A chain of `c` avoids the band. -/
theorem chain_layers {s t : ℕ × ℕ} {σ : Segment r} (hσ : segmentAt T.layers s = some σ)
    (hc : σ.strand.1 = some c) (ht : t ∈ path s 0) :
    t.1 < blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
      blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2 ≤ t.1 := by
  obtain ⟨h₁, h₂⟩ := F.lanes.level s σ 0 hσ (pushOff_offLane hci hc).1 t ht
  by_cases h : s.1 < j₀
  · have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers
      (show s.1 + 1 ≤ j₀ by omega)
    simp only [h, if_true] at h₂
    omega
  · have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers (Nat.le_of_not_lt h)
    simp only [h, if_false] at h₁
    omega

/-- The segments of `T'` of a station. -/
abbrev IsStationList (n x : ℕ) (Jc : List (ℕ × ℕ)) : Prop :=
  ∀ t, t ∈ Jc ↔ ∃ (y : ℕ) (hy : y < (M.path c).length),
    y < n ∧ t ∈ path (M.path c)[y] 0 ∨
      y < x ∧ t ∈ laneBridge T.layers j₀
        (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d 0) (M.path c)[y]

variable (hpos : 0 < j₀) (hlt : j₀ < T.layers.length)

include F hci hpos hlt in
/-- **A state off the band by the bridges passed**: the bridge after each segment that ends at the
band is passed as the segment on the side away from `above` at that point. -/
theorem isOffState_passed {above : Bool} {n : ℕ} {passed : ℕ → Prop} {Jc : List (ℕ × ℕ)}
    (hJ : ∀ t, t ∈ Jc ↔ ∃ (y : ℕ) (hy : y < (M.path c).length),
      y < n ∧ t ∈ path (M.path c)[y] 0 ∨
        passed y ∧ t ∈ laneBridge T.layers j₀
          (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d 0) (M.path c)[y])
    (hname : ∀ t ∈ Jc, ∀ τ, segmentAt T'.layers t = some τ → τ.strand.1 = some c)
    (hside : ∀ (y : ℕ) (hy : y < (M.path c).length), (M.pathPoint c (y + 1)).1 = j₀ →
      (passed y ↔ if decide (j₀ ≤ (M.path c)[y].1) = !above then y < n
        else (y + 1) % (M.path c).length < n)) :
    IsOffState T T' i J side flip j₀ d path c above ((M.path c).take n) Jc := by
  have seg : ∀ y (hy : y < (M.path c).length), ∃ σ, segmentAt T.layers (M.path c)[y] = some σ ∧
      σ.strand.1 = some c := fun y hy => (M.isCircuit c).1.2.2.1 _ (List.getElem_mem hy)
  have mem : ∀ {y} (hy : y < (M.path c).length),
      ((M.path c)[y] ∈ (M.path c).take n ↔ y < n) := fun {y} hy => by
    refine ⟨fun h => ?_, fun h => List.mem_take_iff_getElem.2 ⟨y, by omega, rfl⟩⟩
    obtain ⟨y', hy', e⟩ := List.mem_take_iff_getElem.1 h
    obtain rfl := ((M.isCircuit c).1.2.1.getElem_inj_iff).1 e
    omega
  refine ⟨fun s hs => (M.isCircuit c).1.2.2.1 s (List.mem_of_mem_take hs), hname,
    fun s σ hσ hc t ht => ?_, fun t => ?_, fun P s σ hσ hc hE hd t ht => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem ((M.isCircuit c).2 s σ hσ hc)
    rw [mem hy, hJ]
    refine ⟨fun ⟨y', hy', h⟩ => ?_, fun h => ⟨y, hy, .inl ⟨h, ht⟩⟩⟩
    obtain ⟨σ', hσ', hc'⟩ := seg y' hy'
    rcases h with ⟨h, ht'⟩ | ⟨-, ht'⟩
    · obtain ⟨e, -⟩ := F.lanes.unique _ σ 0 _ σ' 0 hσ (pushOff_offLane hci hc).1 hσ'
        (pushOff_offLane hci hc').1 t ht ht'
      obtain rfl := ((M.isCircuit c).1.2.1.getElem_inj_iff).1 e
      exact h
    · obtain ⟨h₁, -⟩ := bridge_layers (l := 0) ht'
      have := F.chain_layers hci hσ hc ht
      omega
  · have flat : ∀ l, (l = blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
        l = blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) → ∀ l',
        (l' = blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
          l' = blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) →
        (l, t) ∈ Jc → (l', t) ∈ Jc := fun l hl l' hl' h => by
      obtain ⟨y, hy, ⟨-, ht⟩ | ⟨hx, ht⟩⟩ := (hJ _).1 h
      · obtain ⟨σ, hσ, hc⟩ := seg y hy
        have := F.chain_layers hci hσ hc ht
        simp only at this
        omega
      · exact (hJ _).2 ⟨y, hy, .inr ⟨hx, (bridge_layers ht).2 hl'⟩⟩
    exact ⟨flat _ (.inr rfl) _ (.inl rfl), flat _ (.inl rfl) _ (.inr rfl)⟩
  · obtain ⟨x', hx', rfl⟩ := List.getElem_of_mem ((M.isCircuit c).2 s σ hσ hc)
    obtain ⟨ρ, hρ, -, tρ, hdρ⟩ := M.exists_pathSegment c hx'
    obtain rfl := Option.some.inj (hσ.symm.trans hρ)
    -- the bridge at the point follows a segment `y`
    obtain ⟨y, hy, hP, hsy⟩ : ∃ y, y < (M.path c).length ∧ M.pathPoint c (y + 1) = (j₀, P) ∧
        (x' = y ∨ x' = (y + 1) % (M.path c).length) := by
      rcases hE with e | e
      · rcases Nat.eq_zero_or_pos x' with rfl | hx₀
        · refine ⟨(M.path c).length - 1, by omega, ?_, .inr ?_⟩
          · rw [show (M.path c).length - 1 + 1 = (M.path c).length by omega, M.pathPoint_length,
              ← tρ, e]
          · rw [show (M.path c).length - 1 + 1 = (M.path c).length by omega, Nat.mod_self]
        · refine ⟨x' - 1, by omega, ?_, .inr ?_⟩
          · rw [Nat.sub_add_cancel hx₀, ← tρ, e]
          · rw [Nat.sub_add_cancel hx₀, Nat.mod_eq_of_lt hx']
      · exact ⟨x', hx', hdρ.symm.trans e, .inl rfl⟩
    have hj : (M.pathPoint c (y + 1)).1 = j₀ := congrArg Prod.fst hP
    have hsides := sides_around M hpos hlt hy hj
    obtain ⟨ψ, hψ, cψ, -, hdψ⟩ := M.exists_pathSegment c hy
    have hbr : t ∈ laneBridge T.layers j₀
        (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d 0) (M.path c)[y] := by
      simp only [laneBridge, hψ, Option.elim_some, hdψ, hP, if_true]
      split_ifs
      exacts [ht, List.mem_reverse.2 ht]
    have key : t ∈ Jc ↔ passed y := by
      rw [hJ]
      refine ⟨fun ⟨y', hy', h⟩ => ?_, fun h => ⟨y, hy, .inr ⟨h, hbr⟩⟩⟩
      obtain ⟨σ', hσ', hc'⟩ := seg y' hy'
      rcases h with ⟨-, ht'⟩ | ⟨h, ht'⟩
      · obtain ⟨h₁, -⟩ := bridge_layers (l := 0) hbr
        have := F.chain_layers hci hσ' hc' ht'
        omega
      · obtain ⟨e, -⟩ := eq_of_mem_bridges (fun _ => pushOff_offLane hci)
          (fun _ => pushOff_offLane hci) ⟨σ', hσ', hc'⟩ ⟨ψ, hψ, cψ⟩ ht' hbr
        obtain rfl := ((M.isCircuit c).1.2.1.getElem_inj_iff).1 e
        exact h
    rw [key, mem hx', hside y hy hj]
    rcases hsy with rfl | rfl
    · rw [if_pos hd]
    · rw [if_neg]
      rw [hsides, hd]
      simp

include F hci hc₀ hpos hlt in
/-- **A station is a state off the band**, on the side of its segment. -/
theorem isOffState_station {above : Bool} {n x : ℕ} {Jc : List (ℕ × ℕ)}
    (hJ : IsStationList (i := i) (J := J) (side := side) (flip := flip) (j₀ := j₀) (d := d)
      (path := path) M (c := c) n x Jc)
    (hname : ∀ t ∈ Jc, ∀ τ, segmentAt T'.layers t = some τ → τ.strand.1 = some c)
    (hn : x ≤ n ∧ n ≤ x + 1)
    (hside : ∀ hx : x < (M.path c).length, 0 < n → above = decide (j₀ ≤ (M.path c)[x].1)) :
    IsOffState T T' i J side flip j₀ d path c above ((M.path c).take n) Jc := by
  refine F.isOffState_passed M hci hpos hlt hJ hname fun y hy hj => ?_
  have hy' : y + 1 < (M.path c).length := by
    by_contra h
    refine hc₀ ?_
    rw [← M.pathPoint_zero, ← M.pathPoint_length c,
      show (M.path c).length = y + 1 by omega, hj]
  have hsides := sides_at_band M hpos hlt hy' hj
  rw [Nat.mod_eq_of_lt hy']
  split_ifs with hd
  · refine ⟨fun h => by omega, fun h => ?_⟩
    by_contra hle
    obtain rfl : y = x := by omega
    rw [hside hy (by omega)] at hd
    simp at hd
  · refine ⟨fun h => ?_, fun h => by omega⟩
    by_contra hle
    obtain rfl : x = y + 1 := by omega
    rw [hside hy' (by omega), hsides] at hd
    simp at hd

section Shifts

variable (hi : M.point i = (j₀, posW)) (hJ : ∀ k, J = some k → M.point k = (j₀, posZ))

omit hcJ hpos hlt in
include F hi hJ hc₀ in
/-- The shifts at the two layers of the band do not see the mark of a component off the level. -/
theorem levelShift_pushedMarking_band (f : Fin r → ℤ) (δ : ℤ) :
    let qf := (F.pushedMarking M hi hJ).levelShift fun e => f e + if e = c then δ else 0
    let B := blockBottom (pushOffStrands i J side flip) T.layers j₀
    qf B = (F.pushedMarking M hi hJ).levelShift f B ∧
      qf (B + 2) = (F.pushedMarking M hi hJ).levelShift f (B + 2) := by
  intro qf B
  obtain ⟨-, hlt⟩ := levelWord_name_inner T F.w_at F.w_eq
  have hne : ((F.pushedMarking M hi hJ).point c).1 ≠ B ∧
      ((F.pushedMarking M hi hJ).point c).1 ≠ B + 2 := by
    obtain ⟨hl, h⟩ := F.level_pushedMarking M hi hJ c
    have hD := isDoubling_pushOffStrands i J side flip
    rcases Nat.lt_or_gt_of_ne hc₀ with g | g
    · have := blockBottom_lt hD T.layers g hlt.le
      rcases h with ⟨-, e⟩ | ⟨e, -⟩ <;> omega
    · have := blockBottom_lt hD T.layers g hl
      rcases h with ⟨e, -⟩ | ⟨-, e⟩ <;> omega
  constructor <;> simp only [qf, TangleMarking.levelShift] <;>
    refine Finset.sum_congr rfl fun e _ => ?_
  all_goals
    by_cases he : e = c
    · subst he
      simp [hne.1, hne.2]
    · simp [he]

omit F hcJ hc₀ hpos hlt hJ in
include hi in
/-- A shift moved to `i` is taken from the level of the band alone. -/
theorem levelShift_update (τ f : Fin r → ℤ) (g : ℤ) (l : ℕ) :
    M.levelShift (fun e => -(Function.update τ i (τ i + g) e) + f e) l =
      M.levelShift (fun e => -τ e + f e) l - if l = j₀ then g else 0 := by
  have h : (if l = j₀ then g else 0) =
      ∑ e, if (M.point e).1 = l then (if e = i then g else 0) else 0 := by
    rw [Finset.sum_eq_single i (fun e _ he => by simp [he]) (by simp), hi]
    simp [eq_comm]
  simp only [TangleMarking.levelShift, h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e = i
  · subst he
    by_cases h' : (M.point e).1 = l
    · simp [h']
      ring
    · simp [h']
  · by_cases h' : (M.point e).1 = l <;> simp [h', he]

omit hcJ hc₀ hpos hlt in
include F hi hJ in
/-- **The shifts of a station**: those of the diagram with the shift beside the word moved to
`i`. -/
theorem sideShift_pushedMarking (τ : Fin r → ℤ) (δ : ℤ) (above : Bool) :
    let qf := (F.pushedMarking M hi hJ).levelShift fun e => -τ e + if e = c then δ else 0
    sideShift (pushOffStrands i J side flip) T.layers j₀ above qf =
      M.levelShift fun e => -(Function.update τ i
          (τ i + sideGap (pushOffStrands i J side flip) T.layers j₀ above qf) e) +
        if e = c then δ else 0 := by
  intro qf
  funext l
  set gap := sideGap (pushOffStrands i J side flip) T.layers j₀ above qf
  have e : M.levelShift (fun e => -(Function.update τ i (τ i + gap) e) + if e = c then δ else 0) l =
      M.levelShift (fun e => -τ e + if e = c then δ else 0) l - if l = j₀ then gap else 0 :=
    levelShift_update M hi τ _ gap l
  rw [e]
  rcases Nat.lt_trichotomy l j₀ with g | g | g
  · simp only [sideShift, g, if_true, g.ne, if_false, sub_zero]
    exact F.levelShift_pushedMarking_lower M hi hJ _ g
  · subst g
    have := F.levelShift_pushedMarking_cut M hi hJ fun e => -τ e + if e = c then δ else 0
    simp only [sideShift, lt_irrefl, if_false, if_true, gap, sideGap, qf]
    cases above <;> simp only [cond_false, cond_true] <;> linarith
  · simp only [sideShift, g, if_true, g.not_gt, g.ne', if_false, sub_zero]
    exact F.levelShift_pushedMarking_upper M hi hJ _ g

end Shifts

section Steps

variable {mT m' : Fin r → ℕ} {a : ℕ}
  (hcol : ∀ y : TangleStrand r,
    cableBase mT y.1 = cabledWidth (cableBase m') (pushOffStrands i J side flip y))
  (hi : M.point i = (j₀, posW)) {k : Type} [Field k] {n₁ n₂ : ℕ}
  {S S' Jc Jc' : List (ℕ × ℕ)}
  (K : IsOffSite u T.layers (cableBase mT) j₀ (min posZ posW) n₁ n₂
    (grownMultiplicity T.layers mT S)
    (turnbackWords u T.layers (cableBase mT) (grownMultiplicity T.layers mT S) a))
  (K' : IsOffSite u T.layers (cableBase mT) j₀ (min posZ posW) n₁ n₂
    (grownMultiplicity T.layers mT S')
    (turnbackWords u T.layers (cableBase mT) (grownMultiplicity T.layers mT S') a))
  (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) (offBand m' J M i (min posZ posW)))
  {qf qf' : ℕ → ℤ} {q q' : ℕ → ℤ} {g₀ g₀' gS : ℤ}
  {P : ℕ → List TowerStage} {hPs : ∀ x, towerAfter u.length (P x) = v.length}
  {G : ∀ x, towerArrow k u.length (P x) (hPs x) ⟶ towerArrow k u.length (P (x + 1)) (hPs (x + 1))}
  {lev : ℕ → ℕ} {n : ℕ}

omit hpos hlt hc₀ in
include F hci hcJ hcol hi in
/-- **A step at a layer is carried**: the moves of the band sum in the block of the layer and the
move of the diagram. -/
theorem isCarried_offStep (ha : a ≤ m' c) {l : ℕ} (hl : l < T.layers.length)
    (hS : IsOffState T T' i J side flip j₀ d path c (decide (j₀ ≤ l)) S Jc)
    (hS' : IsOffState T T' i J side flip j₀ d path c (decide (j₀ ≤ l)) S' Jc')
    (hν : ∀ y t, y ≠ l → ((y, t) ∈ S ↔ (y, t) ∈ S'))
    (hC : ∀ b t, (b < pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 l ∨
        blockBottom (pushOffStrands i J side flip) T.layers (l + 1) +
          (if l < j₀ then 0 else 2) ≤ b) → ((b, t) ∈ Jc ↔ (b, t) ∈ Jc'))
    (hqf : ∀ x, x ≠ pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 l →
      x ≠ blockBottom (pushOffStrands i J side flip) T.layers (l + 1) +
        (if l < j₀ then 0 else 2) → qf x = qf' x)
    (hends : qf 0 = qf' 0 ∧ qf (blockBottom (pushOffStrands i J side flip) T.layers
        T.layers.length + 2) =
      qf' (blockBottom (pushOffStrands i J side flip) T.layers T.layers.length + 2))
    (hB : qf (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) = 0)
    {θ : K.offArrow k (decide (j₀ ≤ l)) q 0 g₀ hβ ⟶ towerArrow k u.length (P 0) (hPs 0)}
    {θ' : K'.offArrow k (decide (j₀ ≤ l)) q' 0 g₀ hβ ⟶ towerArrow k u.length (P n) (hPs n)}
    (hθ : F.IsOffCut M K hβ Jc qf θ) (hθ' : F.IsOffCut M K' hβ Jc' qf' θ')
    {f : K.stateArrow k q ⟶ K'.stateArrow k q'} (hf : IsFreeLift (2 * l) 3 f)
    {L L' : ℕ → ℤ} {fT : K.stateArrow k L ⟶ K'.stateArrow k L'} (hfT : IsFreeLift (2 * l) 3 fT)
    {C : K.stateArrow k L ⟶ K.offArrow k (decide (j₀ ≤ l)) q gS g₀ (IsOffSite.planar_nil _)}
    {C' : K'.stateArrow k L' ⟶
      K'.offArrow k (decide (j₀ ≤ l)) q' gS g₀ (IsOffSite.planar_nil _)}
    (hCw : IsWindowIso (2 * j₀) 1 3 C) (hCw' : IsWindowIso (2 * j₀) 1 3 C')
    (hG : ∀ x < n, pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 l ≤ lev x ∧
      lev x < blockBottom (pushOffStrands i J side flip) T.layers (l + 1) +
        (if l < j₀ then 0 else 2) ∧
      IsStageMove (2 * lev x) (P x) (P (x + 1)) (hPs x) (hPs (x + 1)) (G x)) :
    IsOffSite.IsCarried θ θ' C C'
      (seqComp (X := fun x => towerArrow k u.length (P x) (hPs x)) G n) fT := by
  have hνν : ∀ y t, y ≠ l → grownMultiplicity T.layers mT S (y, t) =
      grownMultiplicity T.layers mT S' (y, t) := fun y t hy =>
    grownMultiplicity_congr (hν y t hy)
  refine IsOffSite.isCarried_step hf hνν hfT hCw hCw' fun φ hφ => ?_
  obtain ⟨mid, Ml, Mu, hs, hmid, hr⟩ := hθ
  obtain ⟨mid', Ml', Mu', hs', hmid', hr'⟩ := hθ'
  obtain rfl : mid' = mid :=
    (List.append_inj' ((List.append_inj' (hs'.layers.symm.trans hs.layers) rfl).1)
      (hmid'.trans hmid.symm)).2
  have hP : IsPushedLanes (pushOffStrands i J side flip) u T.layers T'.layers j₀ mid'.length path :=
    hmid'.symm ▸ F.lanes
  obtain ⟨hγ, -, -⟩ := F.isStageBlock_offState hS hci hcJ hcol M hi hs hB
  have emid : offSiteMid u T.layers (cableBase mT) (grownMultiplicity T.layers mT S') j₀
        (decide (j₀ ≤ l)) =
      offSiteMid u T.layers (cableBase mT) (grownMultiplicity T.layers mT S) j₀
        (decide (j₀ ≤ l)) := by
    by_cases h : j₀ ≤ l
    · simp only [offSiteMid, h, decide_true, cond_true]
      exact (belowMultiplicities_congr fun y t e => hνν y t (by omega)).symm
    · simp only [offSiteMid, h, decide_false, cond_false]
      exact (aboveMultiplicities_congr_level fun t => hνν j₀ t (by omega)).symm
  simp only [offSiteShift, emid] at hr' hr hγ
  have hD := isDoubling_pushOffStrands i J side flip
  have top : ∀ y, T.layers.length ≤ y → blockBottom (pushOffStrands i J side flip) T.layers y =
      blockBottom (pushOffStrands i J side flip) T.layers T.layers.length := fun y hy => by
    simp [blockBottom, List.take_of_length_le hy]
  have hlt₀ := K.lt
  have hmono : ∀ y, y ≤ j₀ → blockBottom (pushOffStrands i J side flip) T.layers y ≤
      blockBottom (pushOffStrands i J side flip) T.layers j₀ := fun y hy => blockBottom_mono _ hy
  have hsucc := blockBottom_lt hD T.layers (show l < l + 1 by omega) hl
  by_cases h : j₀ ≤ l
  · simp only [pushedBottom, if_neg h.not_gt] at hC hqf hG
    rw [if_pos h] at hφ
    have hBl := blockBottom_mono (D := pushOffStrands i J side flip) T.layers h
    refine hs.exists_eq_smul_grownUpper hP hs' h hl (by rw [hmid']; exact hC) hνν
      (by rw [hmid']; exact hqf) (funext fun y => ?_) (fun y hy hy' => ?_) hγ hr hr' hφ
      (by rw [hmid']; exact hG)
    · by_cases g : y ≤ j₀
      · have := hmono y g
        simp only [lowerShift, g, if_true]
        exact hqf _ (by omega) (by omega)
      · simp [lowerShift, g]
    · by_cases g : j₀ ≤ y
      · simp only [upperShift, g, if_true]
        by_cases gT : y ≤ T.layers.length
        · refine hqf _ ?_ ?_
          · rcases Nat.lt_or_gt_of_ne hy with e | e
            · have := blockBottom_lt hD T.layers e hl.le; omega
            · have := blockBottom_lt hD T.layers e gT; omega
          · rcases Nat.lt_or_gt_of_ne hy' with e | e
            · have := blockBottom_lt hD T.layers e hl; omega
            · have := blockBottom_lt hD T.layers e gT; omega
        · rw [top y (by omega)]
          exact hends.2
      · simp [upperShift, g]
  · have hl' : l < j₀ := Nat.lt_of_not_le h
    simp only [pushedBottom, if_pos hl', Nat.add_zero] at hC hqf hG
    rw [if_neg h] at hφ
    have hBl := hmono (l + 1) hl'
    refine hs.exists_eq_smul_grownLower hP hs' (hS.carriesPairs ha) (hS'.carriesPairs ha) hl'
      hC hνν hqf (fun y hy hy' => ?_) ?_ (funext fun y => ?_) hγ hr hr' hφ hG
    · by_cases g : y ≤ j₀
      · simp only [lowerShift, g, if_true]
        refine hqf _ ?_ ?_
        · rcases Nat.lt_or_gt_of_ne hy with e | e
          · have := blockBottom_lt hD T.layers e hl.le; omega
          · have := blockBottom_lt hD T.layers e (g.trans hlt₀.le); omega
        · rcases Nat.lt_or_gt_of_ne hy' with e | e
          · have := blockBottom_lt hD T.layers e hl; omega
          · have := blockBottom_lt hD T.layers e (g.trans hlt₀.le); omega
      · simp [lowerShift, g]
    · simpa [lowerShift, blockBottom] using hends.1
    · by_cases g : j₀ ≤ y
      · have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers g
        simp only [upperShift, g, if_true]
        exact hqf _ (by omega) (by omega)
      · simp [upperShift, g]

omit hpos hlt hc₀ in
include F hci hcJ hcol hi in
/-- **A flip at the band is carried**: the moves of the band sum across its two layers, while the
diagram rests and the shifts at the band may move across it. -/
theorem isCarried_offFlip {above above' : Bool}
    (hc : IsCapsCups (n₁ + n₂) (offBand m' J M i (min posZ posW)))
    (hS : IsOffState T T' i J side flip j₀ d path c above S Jc)
    (hS' : IsOffState T T' i J side flip j₀ d path c above' S Jc')
    (hC : ∀ b t, (b < blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
        blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2 ≤ b) →
      ((b, t) ∈ Jc ↔ (b, t) ∈ Jc'))
    (hB : qf (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) = 0)
    (hB' : qf' (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) = 0)
    (hqf : ∀ x, (x < blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
      blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2 < x) → qf x = qf' x)
    (hq : ∀ y, y ≠ j₀ → q y = q' y) (hj : q j₀ + g₀ = q' j₀ + g₀')
    {θ : K.offArrow k above q 0 g₀ hβ ⟶ towerArrow k u.length (P 0) (hPs 0)}
    {θ' : K.offArrow k above' q' 0 g₀' hβ ⟶ towerArrow k u.length (P n) (hPs n)}
    (hθ : F.IsOffCut M K hβ Jc qf θ) (hθ' : F.IsOffCut M K hβ Jc' qf' θ')
    {L : ℕ → ℤ}
    {C : K.stateArrow k L ⟶ K.offArrow k above q gS g₀ (IsOffSite.planar_nil _)}
    {C' : K.stateArrow k L ⟶ K.offArrow k above' q' gS g₀' (IsOffSite.planar_nil _)}
    (hCw : IsWindowIso (2 * j₀) 1 3 C) (hCw' : IsWindowIso (2 * j₀) 1 3 C')
    (hG : ∀ x < n, blockBottom (pushOffStrands i J side flip) T.layers j₀ ≤ lev x ∧
      lev x < blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2 ∧
      IsStageMove (2 * lev x) (P x) (P (x + 1)) (hPs x) (hPs (x + 1)) (G x)) :
    IsOffSite.IsCarried θ θ' C C'
      (seqComp (X := fun x => towerArrow k u.length (P x) (hPs x)) G n) (𝟙 _) := by
  refine IsOffSite.isCarried_transfer hq hj hc rfl
    (by simpa using hCw) (by simpa using hCw') fun φ hφ => ?_
  obtain ⟨mid, Ml, Mu, hs, hmid, hr⟩ := hθ
  obtain ⟨mid', Ml', Mu', hs', hmid', hr'⟩ := hθ'
  obtain rfl : mid' = mid :=
    (List.append_inj' ((List.append_inj' (hs'.layers.symm.trans hs.layers) rfl).1)
      (hmid'.trans hmid.symm)).2
  have hP : IsPushedLanes (pushOffStrands i J side flip) u T.layers T'.layers j₀ mid'.length path :=
    hmid'.symm ▸ F.lanes
  obtain ⟨hγ, hd₁, -⟩ := F.isStageBlock_offState hS hci hcJ hcol M hi hs hB
  obtain ⟨hγ', hd₁', -⟩ := F.isStageBlock_offState hS' hci hcJ hcol M hi hs' hB'
  have hD := isDoubling_pushOffStrands i J side flip
  have low : ∀ l, l ≠ j₀ → lowerShift (pushOffStrands i J side flip) T.layers j₀ qf l =
      lowerShift (pushOffStrands i J side flip) T.layers j₀ qf' l := fun l hl => by
    by_cases g : l ≤ j₀
    · have := blockBottom_lt hD T.layers (lt_of_le_of_ne g hl) K.lt.le
      simp only [lowerShift, g, if_true]
      exact hqf _ (.inl this)
    · simp [lowerShift, g]
  have upp : ∀ l, l ≠ j₀ → upperShift (pushOffStrands i J side flip) T.layers j₀ qf l =
      upperShift (pushOffStrands i J side flip) T.layers j₀ qf' l := fun l hl => by
    by_cases g : j₀ ≤ l
    · simp only [upperShift, g, if_true]
      refine hqf _ (.inr ?_)
      by_cases gT : l ≤ T.layers.length
      · have := blockBottom_lt hD T.layers (lt_of_le_of_ne g (Ne.symm hl)) gT
        omega
      · have := blockBottom_lt hD T.layers K.lt le_rfl
        rw [show blockBottom (pushOffStrands i J side flip) T.layers l =
          blockBottom (pushOffStrands i J side flip) T.layers T.layers.length by
            simp [blockBottom, List.take_of_length_le (show T.layers.length ≤ l by omega)]]
        omega
    · simp [upperShift, g]
  exact hs.exists_eq_smul_grownCut hP hs' (by rw [hmid']; exact hC) rfl low upp hγ hγ'
    (hd₁.trans hd₁'.symm) hr hr' hφ (by rw [hmid']; exact hG)

omit hpos hlt hc₀ in
include F hci hcJ hcol hi in
/-- **A turn at the band is carried**: the moves of the band sum across its two layers, while the
diagram rests. -/
theorem isCarried_offTurn {above above' : Bool}
    (hc : IsCapsCups (n₁ + n₂) (offBand m' J M i (min posZ posW)))
    (hS : IsOffState T T' i J side flip j₀ d path c above S Jc)
    (hS' : IsOffState T T' i J side flip j₀ d path c above' S Jc')
    (hC : ∀ b t, (b < blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
        blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2 ≤ b) →
      ((b, t) ∈ Jc ↔ (b, t) ∈ Jc'))
    (hB : qf (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) = 0)
    (hq : ∀ y, y ≠ j₀ → q y = q' y) (hj : q j₀ + g₀ = q' j₀ + g₀')
    {θ : K.offArrow k above q 0 g₀ hβ ⟶ towerArrow k u.length (P 0) (hPs 0)}
    {θ' : K.offArrow k above' q' 0 g₀' hβ ⟶ towerArrow k u.length (P n) (hPs n)}
    (hθ : F.IsOffCut M K hβ Jc qf θ) (hθ' : F.IsOffCut M K hβ Jc' qf θ')
    {L : ℕ → ℤ}
    {C : K.stateArrow k L ⟶ K.offArrow k above q gS g₀ (IsOffSite.planar_nil _)}
    {C' : K.stateArrow k L ⟶ K.offArrow k above' q' gS g₀' (IsOffSite.planar_nil _)}
    (hCw : IsWindowIso (2 * j₀) 1 3 C) (hCw' : IsWindowIso (2 * j₀) 1 3 C')
    (hG : ∀ x < n, blockBottom (pushOffStrands i J side flip) T.layers j₀ ≤ lev x ∧
      lev x < blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2 ∧
      IsStageMove (2 * lev x) (P x) (P (x + 1)) (hPs x) (hPs (x + 1)) (G x)) :
    IsOffSite.IsCarried θ θ' C C'
      (seqComp (X := fun x => towerArrow k u.length (P x) (hPs x)) G n) (𝟙 _) :=
  F.isCarried_offFlip M hci hcJ hcol hi K hβ hc hS hS' hC hB hB (fun _ _ => rfl) hq hj hθ hθ'
    hCw hCw' hG

end Steps

end FoamCat.BandFrame

end
