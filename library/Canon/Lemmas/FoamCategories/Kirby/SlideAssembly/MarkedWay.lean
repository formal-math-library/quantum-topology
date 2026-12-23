/-
The way of a component marked at the band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.MarkedShifts

/-!
# Ways from a mark at the band

The way in the band sum of a component marked at the band ends with the two segments of the bridge
at the mark.  The marking turned back over these has its mark on the other side of the band; the
states seen from it have the bridge reached from the start.  A piece on the side of the first one
is passed in states of the pushed marking, a piece on the other side in states of that turned back,
and these are states off the band on the side of the piece.

## Main results

* `FoamCat.TangleMarking.exists_markBack`: a mark moves back.
* `FoamCat.BandFrame.markedWay_spec`: **the pieces of such a way**.
* `FoamCat.BandFrame.exists_markingsBack`: **the markings turned back over the bridge**.
* `FoamCat.BandFrame.isOffState_marked`: **the stations**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}

/-- **A mark moves back along its last segment.** -/
theorem exists_markBack (M : TangleMarking T) (c : Fin r) :
    ∃ M₀ : TangleMarking T, IsMarkTurn M₀ M c := by
  have rot : ∀ n : ℕ, ∃ N : TangleMarking T, N.path c = (M.path c).rotate n ∧
      ∀ i, i ≠ c → N.path i = M.path i := by
    intro n
    induction n with
    | zero => exact ⟨M, by simp, fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨N, e, eo⟩ := ih
      obtain ⟨N', h, e'⟩ := N.exists_isMarkTurn c
      exact ⟨N', by rw [e', e, List.rotate_rotate],
        fun i hi => (h.path_other i hi).trans (eo i hi)⟩
  obtain ⟨N, e, eo⟩ := rot ((M.path c).length - 1)
  have hL := M.one_lt_length_path c
  refine ⟨N, ?_, fun i hi => (eo i hi).symm⟩
  have hN : 1 ≤ (N.path c).length := by rw [e, List.length_rotate]; omega
  rw [← List.drop_one, ← List.rotate_eq_drop_append_take hN, e, List.rotate_rotate,
    Nat.sub_add_cancel hL.le, List.rotate_length]

end TangleMarking

namespace BandFrame

variable {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ e, J = some e → M.point e = (j₀, posZ))
  {c : Fin r} (hci : c ≠ i) (hcJ : some c ≠ J)

include F hci hcJ in
omit hi hJ in
/-- **A segment that ends at the band is followed by the two segments of a bridge.** -/
theorem length_offBridge {x : ℕ} (hx : x < (M.path c).length) :
    (laneBridge T.layers j₀ (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d 0)
      (M.path c)[x]).length = if (M.pathPoint c (x + 1)).1 = j₀ then 2 else 0 := by
  obtain ⟨σ, hσ, hc, -, hh⟩ := M.exists_pathSegment c hx
  simp only [laneBridge, hσ, Option.elim_some, hh]
  split
  case isFalse => rfl
  case isTrue hj =>
    obtain ⟨-, hP⟩ := M.pathPoint_valid c (x + 1)
    rw [hj] at hP
    have hname : (levelWord u T.layers j₀)[(M.pathPoint c (x + 1)).2].1 = some c := by
      have e := strand_of_end T.isPath hσ (Or.inr hh)
      rw [hj, List.getElem?_eq_getElem hP, Option.some.injEq] at e
      rw [e, hc]
    have hat : (levelWord u T.layers j₀)[(M.pathPoint c (x + 1)).2]? =
        some (some c, (levelWord u T.layers j₀)[(M.pathPoint c (x + 1)).2].2) := by
      rw [List.getElem?_eq_getElem hP, ← hname]
    obtain ⟨n₁, n₂⟩ := F.lanePlace_ne (a := 0) (c := some c) (c₀ := some c) (f := false)
      (fun y hy => pushOff_offLane hci hy) hat
      (fun e => hcJ (by
        have h := F.z_at
        rw [← e.1, hat, Option.some.injEq] at h
        rw [← F.z_eq, ← h]))
      (fun e => hci (by
        have h := F.w_at
        rw [← e.1, hat, Option.some.injEq] at h
        have := F.w_eq
        rw [← h] at this
        exact Option.some.inj this))
    simp only [bandColumn, not_or.2 ⟨n₁, n₂⟩, if_false]
    split <;> simp

variable (hc₁ : (M.point c).1 = j₀)

include F hi hJ hci hcJ hc₁

/-- **The pieces of the way from a mark at the band**: the last bridge ends it. -/
theorem markedWay_spec :
    lanePieceStart M i J side flip j₀ d path c 0 = 0 ∧
      4 ≤ ((F.pushedMarking M hi hJ).path c).length ∧
      (∀ x, x + 1 = (M.path c).length → pieceEnd M i J side flip j₀ d path c x + 2 =
        ((F.pushedMarking M hi hJ).path c).length) ∧
      ∀ x, x + 1 < (M.path c).length →
        (pieceEnd M i J side flip j₀ d path c x + if (M.pathPoint c (x + 1)).1 = j₀ then 2 else 0) =
          lanePieceStart M i J side flip j₀ d path c (x + 1) ∧
        lanePieceStart M i J side flip j₀ d path c (x + 1) + 3 ≤
          ((F.pushedMarking M hi hJ).path c).length := by
  have hlast : ∀ x, x + 1 = (M.path c).length → pieceEnd M i J side flip j₀ d path c x + 2 =
      ((F.pushedMarking M hi hJ).path c).length := fun x hx => by
    have e := lanePieceStart_succ M hci (i := i) (J := J) (side := side) (flip := flip) (j₀ := j₀)
      (d := d) (path := path) (show x < (M.path c).length by omega)
    rw [F.length_offBridge M hci hcJ, hx, M.pathPoint_length, M.pathPoint_zero, if_pos hc₁] at e
    rw [← e]
    simp [lanePieceStart, F.path_offWay M hi hJ hci hcJ, originalLane, hci]
  have step : ∀ x, x + 1 < (M.path c).length →
      (pieceEnd M i J side flip j₀ d path c x + if (M.pathPoint c (x + 1)).1 = j₀ then 2 else 0) =
          lanePieceStart M i J side flip j₀ d path c (x + 1) ∧
        lanePieceStart M i J side flip j₀ d path c (x + 1) + 3 ≤
          ((F.pushedMarking M hi hJ).path c).length := fun x hx => by
    refine ⟨?_, ?_⟩
    · rw [lanePieceStart_succ M hci (by omega), F.length_offBridge M hci hcJ]
    · have hl := hlast ((M.path c).length - 1) (by omega)
      have := F.chain_pos M hci (show (M.path c).length - 1 < (M.path c).length by omega)
      have := lanePieceStart_mono M (i := i) (J := J) (side := side) (flip := flip) (j₀ := j₀)
        (d := d) (path := path) (c := c) (show x + 1 ≤ (M.path c).length - 1 by omega)
      omega
  have h2 := M.one_lt_length_path c
  refine ⟨by simp [lanePieceStart], ?_, hlast, step⟩
  have h₁ := step 0 (by omega)
  have := F.chain_pos M hci (show 0 < (M.path c).length by omega)
  have : lanePieceStart M i J side flip j₀ d path c 0 = 0 := by simp [lanePieceStart]
  split_ifs at h₁ <;> omega

/-- **The markings turned back over the bridge at the mark.**  The earlier one has its mark on
the side away from the first segment, and its first two segments are the bridge. -/
theorem exists_markingsBack (hpos : 0 < j₀) (hlt : j₀ < T.layers.length)
    (h0 : 0 < (M.path c).length) :
    F.IsMarkedBeside M hi hJ c (F.pushedMarking M hi hJ) (decide (j₀ ≤ ((M.path c)[0]).1)) ∧
    ∃ N₀ N₁ : TangleMarking T', TangleMarking.IsMarkTurn N₀ N₁ c ∧
      TangleMarking.IsMarkTurn N₁ (F.pushedMarking M hi hJ) c ∧
      F.IsMarkedBeside M hi hJ c N₀ (!decide (j₀ ≤ ((M.path c)[0]).1)) ∧
      (∀ N : TangleMarking T', N = N₀ ∨ N = N₁ →
        blockBottom (pushOffStrands i J side flip) T.layers j₀ ≤ N.stepLevel c 0 ∧
          N.stepLevel c 0 < blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2) ∧
      (∀ x, x + 2 < ((F.pushedMarking M hi hJ).path c).length →
        (N₀.path c).getD (x + 2) (0, 0) = ((F.pushedMarking M hi hJ).path c).getD x (0, 0)) ∧
      ∀ p, p + 2 ≤ ((F.pushedMarking M hi hJ).path c).length → ∀ t,
        t ∈ (N₀.path c).take (p + 2) ↔ t ∈ ((F.pushedMarking M hi hJ).path c).take p ∨
          t ∈ laneBridge T.layers j₀ (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d 0)
            ((M.path c)[(M.path c).length - 1]'(by omega)) := by
  obtain ⟨-, hfour, hlast, -⟩ := F.markedWay_spec M hi hJ hci hcJ hc₁
  have hlast := hlast ((M.path c).length - 1) (by omega)
  set P := F.pushedMarking M hi hJ with hP
  obtain ⟨N₁, h'⟩ := P.exists_markBack c
  obtain ⟨N₀, h⟩ := N₁.exists_markBack c
  have L₁ := h'.length_path
  have L₀ := h.length_path
  have get₂ : ∀ x, x < (P.path c).length → (P.path c).getD x (0, 0) =
      (N₀.path c).getD ((x + 2) % (P.path c).length) (0, 0) := fun x hx => by
    rw [h'.getD_path (by omega), h.getD_path (Nat.mod_lt _ (by omega) |> (L₀ ▸ ·)), ← L₁,
      ← L₀.symm.trans L₁.symm, Nat.mod_add_mod]
  have get₁ : ∀ x, x < (P.path c).length → (P.path c).getD x (0, 0) =
      (N₁.path c).getD ((x + 1) % (P.path c).length) (0, 0) := fun x hx => by
    rw [h'.getD_path (by omega), L₁]
  -- the last two segments of the pushed way
  have ebr : (P.path c).drop ((P.path c).length - 2) = laneBridge T.layers j₀
      (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d 0)
        ((M.path c)[(M.path c).length - 1]'(by omega)) := by
    have hl : (M.path c).length - 1 < (M.path c).length := by omega
    have e := F.path_offWay M hi hJ hci hcJ
    rw [← List.take_append_drop ((M.path c).length - 1) (M.path c),
      List.drop_eq_getElem_cons hl, List.drop_of_length_le (show (M.path c).length ≤
        (M.path c).length - 1 + 1 by omega)] at e
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      lanePiece, ← List.append_assoc] at e
    rw [← hP] at e
    rw [e]
    refine List.drop_left' ?_
    rw [← e]
    simp only [pieceEnd, lanePieceStart, originalLane, hci, if_false, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hl, Option.getD_some, List.length_append] at hlast ⊢
    omega
  have hband : ∀ x, (P.path c).length - 2 ≤ x → x < (P.path c).length →
      blockBottom (pushOffStrands i J side flip) T.layers j₀ ≤ ((P.path c).getD x (0, 0)).1 ∧
        ((P.path c).getD x (0, 0)).1 <
          blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2 := fun x h₁ h₂ => by
    have hm : (P.path c).getD x (0, 0) ∈ laneBridge T.layers j₀
        (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d 0)
          ((M.path c)[(M.path c).length - 1]'(by omega)) := by
      rw [← ebr, List.mem_drop_iff_getElem]
      refine ⟨x - ((P.path c).length - 2), by omega, ?_⟩
      simp [Nat.add_sub_cancel' h₁, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
    obtain ⟨g, -⟩ := bridge_layers (l := 0) hm
    omega
  have hother : ∀ e, e ≠ c → N₀.point e = P.point e := fun e he => by
    rw [h'.point_other he, h.point_other he]
  have hmark₀ : (N₀.point c).1 = blockBottom (pushOffStrands i J side flip) T.layers j₀ +
      bif !decide (j₀ ≤ ((M.path c)[0]).1) then 2 else 0 := by
    have e : N₀.point c = P.pathPoint c ((P.path c).length - 2) := by
      rw [h'.pathPoint_eq, h.pathPoint_eq, show (P.path c).length - 2 + 1 + 1 = (N₀.path c).length
        by omega, N₀.pathPoint_length, N₀.pathPoint_zero]
    have hl : (M.path c).length - 1 < (M.path c).length := by omega
    have eE := F.pathPoint_chainEnd M hi hJ (k := c) hl
    have hsides := sides_around M hpos hlt hl (by
      rw [show (M.path c).length - 1 + 1 = (M.path c).length by omega, M.pathPoint_length,
        M.pathPoint_zero, hc₁])
    simp only [pieceEnd, lanePieceStart, originalLane, hci, if_false, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hl, Option.getD_some] at eE hlast
    simp only [show (M.path c).length - 1 + 1 = (M.path c).length by omega, Nat.mod_self] at hsides
    rw [e, show (P.path c).length - 2 = lanePieceStart M i J side flip j₀ d path c
        ((M.path c).length - 1) + (path ((M.path c)[(M.path c).length - 1]) 0).length by
      simp only [lanePieceStart, originalLane, hci, if_false]; omega, hP]
    rw [show (path ((M.path c)[(M.path c).length - 1]) 0).length =
      (path ((M.path c)[(M.path c).length - 1]) (originalLane i side c)).length by
        simp [originalLane, hci]]
    simp only [lanePieceStart, originalLane, hci, if_false] at eE ⊢
    rw [eE, show (M.path c).length - 1 + 1 = (M.path c).length by omega, M.pathPoint_length,
      M.pathPoint_zero]
    simp only [lanePoint, hc₁]
    by_cases g : j₀ ≤ ((M.path c)[0]).1 <;> simp [g] at hsides ⊢ <;> omega
  refine ⟨⟨fun _ _ => rfl, ?_⟩, N₀, N₁, h, h', ⟨hother, hmark₀⟩, ?_, fun x hx => ?_,
    fun p hp t => ?_⟩
  · rw [F.point_pushedMarking M hi hJ c, lanePoint, hc₁]
    by_cases g : j₀ ≤ ((M.path c)[0]).1 <;> simp [g, Nat.not_lt.2, not_le.1]
  · rintro N (rfl | rfl)
    · have e := get₂ ((P.path c).length - 2) (by omega)
      rw [show (P.path c).length - 2 + 2 = (P.path c).length by omega, Nat.mod_self] at e
      have := hband ((P.path c).length - 2) le_rfl (by omega)
      rw [e] at this
      exact this
    · have e := get₁ ((P.path c).length - 1) (by omega)
      rw [show (P.path c).length - 1 + 1 = (P.path c).length by omega, Nat.mod_self] at e
      have := hband ((P.path c).length - 1) (by omega) (by omega)
      rw [e] at this
      exact this
  · rw [get₂ x (by omega), Nat.mod_eq_of_lt hx]
  · have hN : p + 2 ≤ (N₀.path c).length := by omega
    have mem : ∀ (q : List (ℕ × ℕ)) (n : ℕ), n ≤ q.length →
        (t ∈ q.take n ↔ ∃ y, y < n ∧ q.getD y (0, 0) = t) := fun q n hn => by
      rw [List.mem_take_iff_getElem]
      constructor
      · rintro ⟨y, hy, e⟩
        exact ⟨y, by omega, by simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show y < q.length by omega), e]⟩
      · rintro ⟨y, hy, e⟩
        exact ⟨y, by omega, by simpa [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show y < q.length by omega)] using e⟩
    rw [mem _ _ hN, mem _ _ (by omega), ← ebr, List.mem_drop_iff_getElem]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases Nat.lt_or_ge y 2 with g | g
      · refine .inr ⟨y, by omega, ?_⟩
        have e := get₂ ((P.path c).length - 2 + y) (by omega)
        rw [show (P.path c).length - 2 + y + 2 = y + (P.path c).length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at e
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show (P.path c).length - 2 + y < (P.path c).length by omega),
          Option.getD_some] at e ⊢
        exact e
      · refine .inl ⟨y - 2, by omega, ?_⟩
        rw [get₂ (y - 2) (by omega), Nat.sub_add_cancel g, Nat.mod_eq_of_lt (by omega)]
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨y + 2, by omega, by rw [get₂ y (by omega), Nat.mod_eq_of_lt (by omega)]⟩
      · refine ⟨y, by omega, ?_⟩
        have e := get₂ ((P.path c).length - 2 + y) (by omega)
        rw [show (P.path c).length - 2 + y + 2 = y + (P.path c).length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at e
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show (P.path c).length - 2 + y < (P.path c).length by omega),
          Option.getD_some] at e ⊢
        exact e.symm

omit hc₁ in
/-- The segments passed at the ends of the way are states on either side. -/
theorem isOffState_ends (hpos : 0 < j₀) (hlt : j₀ < T.layers.length) (above : Bool) :
    IsOffState T T' i J side flip j₀ d path c above ((M.path c).take 0) [] ∧
      IsOffState T T' i J side flip j₀ d path c above ((M.path c).take (M.path c).length)
        ((F.pushedMarking M hi hJ).path c) := by
  refine ⟨F.isOffState_passed M hci hpos hlt (passed := fun _ => False) (fun t => by simp)
    (fun t ht => absurd ht List.not_mem_nil) fun y _ _ => by simp,
    F.isOffState_passed M hci hpos hlt (passed := fun _ => True) (fun t => ?_)
      (fun t ht τ hτ => ?_) fun y hy _ => ?_⟩
  · simp only [F.path_offWay M hi hJ hci hcJ, List.mem_flatMap, lanePiece, List.mem_append]
    constructor
    · rintro ⟨s, hs, h⟩
      obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem hs
      exact ⟨y, hy, h.elim (fun h => .inl ⟨hy, h⟩) fun h => .inr ⟨trivial, h⟩⟩
    · rintro ⟨y, hy, ⟨-, h⟩ | ⟨-, h⟩⟩
      exacts [⟨_, List.getElem_mem hy, .inl h⟩, ⟨_, List.getElem_mem hy, .inr h⟩]
  · obtain ⟨τ', hτ', e⟩ := ((F.pushedMarking M hi hJ).isCircuit c).1.2.2.1 t ht
    rwa [Option.some.inj (hτ.symm.trans hτ')]
  · simp only [true_iff]
    split
    exacts [hy, Nat.mod_lt _ (by omega)]

/-- **The stations are states off the band**, on the side of their piece: with the bridge at the
mark passed if the piece is away from the first. -/
theorem isOffState_marked (hpos : 0 < j₀) (hlt : j₀ < T.layers.length)
    (h0 : 0 < (M.path c).length) {N₀ : TangleMarking T'}
    (hmem : ∀ p, p + 2 ≤ ((F.pushedMarking M hi hJ).path c).length → ∀ t,
      t ∈ (N₀.path c).take (p + 2) ↔ t ∈ ((F.pushedMarking M hi hJ).path c).take p ∨
        t ∈ laneBridge T.layers j₀ (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d 0)
          ((M.path c)[(M.path c).length - 1]'(by omega)))
    {x : ℕ} (hx : x < (M.path c).length) {n p : ℕ}
    (hp : n = x ∧ p = lanePieceStart M i J side flip j₀ d path c x ∨
      n = x + 1 ∧ p = pieceEnd M i J side flip j₀ d path c x) :
    (decide (j₀ ≤ (M.path c)[x].1) = decide (j₀ ≤ ((M.path c)[0]).1) →
      IsOffState T T' i J side flip j₀ d path c (decide (j₀ ≤ (M.path c)[x].1))
        ((M.path c).take n) (((F.pushedMarking M hi hJ).path c).take p)) ∧
    (decide (j₀ ≤ (M.path c)[x].1) ≠ decide (j₀ ≤ ((M.path c)[0]).1) →
      IsOffState T T' i J side flip j₀ d path c (decide (j₀ ≤ (M.path c)[x].1))
        ((M.path c).take n) ((N₀.path c).take (p + 2))) := by
  obtain ⟨-, -, hlast, hstep⟩ := F.markedWay_spec M hi hJ hci hcJ hc₁
  obtain ⟨h₀, h₁⟩ := F.isStationList_take M hi hJ hci hx.le
  have hp2 : p + 2 ≤ ((F.pushedMarking M hi hJ).path c).length := by
    have := F.chain_pos M hci hx
    rcases Nat.lt_or_ge (x + 1) (M.path c).length with g | g
    · have := hstep x g
      have := lanePieceStart_succ M hci (i := i) (J := J) (side := side) (flip := flip)
        (j₀ := j₀) (d := d) (path := path) hx
      omega
    · have := hlast x (by omega)
      omega
  have hlist : IsStationList (i := i) (J := J) (side := side) (flip := flip) (j₀ := j₀) (d := d)
      (path := path) M (c := c) n x (((F.pushedMarking M hi hJ).path c).take p) := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h₀, h₁ hx]
  have name : ∀ (N : TangleMarking T') (q : ℕ), ∀ t ∈ (N.path c).take q,
      ∀ τ, segmentAt T'.layers t = some τ → τ.strand.1 = some c := fun N q t ht τ hτ => by
    obtain ⟨τ', hτ', e⟩ := (N.isCircuit c).1.2.2.1 t (List.mem_of_mem_take ht)
    rwa [Option.some.inj (hτ.symm.trans hτ')]
  have hn : n = x ∨ n = x + 1 := hp.imp And.left And.left
  -- which bridges are passed on this side
  have inner : ∀ y (hy : y < (M.path c).length), (M.pathPoint c (y + 1)).1 = j₀ →
      y + 1 < (M.path c).length → (y < x ↔
        if decide (j₀ ≤ (M.path c)[y].1) = !decide (j₀ ≤ (M.path c)[x].1) then y < n
        else (y + 1) % (M.path c).length < n) := fun y hy hj hy' => by
    have hsides := sides_at_band M hpos hlt hy' hj
    rw [Nat.mod_eq_of_lt hy']
    split_ifs with hd
    · refine ⟨fun h => by omega, fun h => ?_⟩
      by_contra hle
      obtain rfl : y = x := by omega
      simp at hd
    · refine ⟨fun h => ?_, fun h => by omega⟩
      by_contra hle
      obtain rfl : x = y + 1 := by omega
      rw [hsides] at hd
      simp at hd
  have wrap : decide (j₀ ≤ ((M.path c)[(M.path c).length - 1]'(by omega)).1) =
      !decide (j₀ ≤ ((M.path c)[0]).1) := by
    have e := sides_around M hpos hlt (show (M.path c).length - 1 < (M.path c).length by omega)
      (by rw [show (M.path c).length - 1 + 1 = (M.path c).length by omega, M.pathPoint_length,
        M.pathPoint_zero, hc₁])
    simpa [show (M.path c).length - 1 + 1 = (M.path c).length by omega] using e
  constructor <;> intro hside
  · refine F.isOffState_passed M hci hpos hlt (passed := fun y => y < x) hlist (name _ _)
      fun y hy hj => ?_
    rcases Nat.lt_or_ge (y + 1) (M.path c).length with g | g
    · exact inner y hy hj g
    · obtain rfl : y = (M.path c).length - 1 := by omega
      rw [wrap, hside, if_pos rfl]
      refine ⟨fun h => absurd hx (by omega), fun h => ?_⟩
      rcases Nat.lt_or_ge ((M.path c).length - 1) x with g' | g'
      · exact g'
      · obtain rfl : x = (M.path c).length - 1 := by omega
        rw [wrap] at hside
        simp at hside
  · refine F.isOffState_passed M hci hpos hlt
      (passed := fun y => y < x ∨ y + 1 = (M.path c).length) (fun t => ?_) (name N₀ _)
      fun y hy hj => ?_
    · rw [hmem p hp2, hlist]
      constructor
      · rintro (⟨y, hy, ⟨h, ht⟩ | ⟨h, ht⟩⟩ | ht)
        exacts [⟨y, hy, .inl ⟨h, ht⟩⟩, ⟨y, hy, .inr ⟨.inl h, ht⟩⟩,
          ⟨_, by omega, .inr ⟨.inr (show (M.path c).length - 1 + 1 = _ by omega), ht⟩⟩]
      · rintro ⟨y, hy, ⟨h, ht⟩ | ⟨h | h, ht⟩⟩
        · exact .inl ⟨y, hy, .inl ⟨h, ht⟩⟩
        · exact .inl ⟨y, hy, .inr ⟨h, ht⟩⟩
        · obtain rfl : y = (M.path c).length - 1 := by omega
          exact .inr ht
    · rcases Nat.lt_or_ge (y + 1) (M.path c).length with g | g
      · rw [← inner y hy hj g]
        simp [show y + 1 ≠ (M.path c).length by omega]
      · obtain rfl : y = (M.path c).length - 1 := by omega
        have e : decide (j₀ ≤ (M.path c)[x].1) = !decide (j₀ ≤ ((M.path c)[0]).1) := by
          revert hside
          cases decide (j₀ ≤ (M.path c)[x].1) <;> cases decide (j₀ ≤ ((M.path c)[0]).1) <;> simp
        rw [wrap, e, if_neg (by simp), show (M.path c).length - 1 + 1 = (M.path c).length by omega,
          Nat.mod_self]
        have hx0 : x ≠ 0 := fun h => hside (by subst h; rfl)
        simp
        omega

end BandFrame

end FoamCat

end
