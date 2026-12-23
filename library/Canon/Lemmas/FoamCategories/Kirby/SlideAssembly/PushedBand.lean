/-
The closed curves of a doubled diagram and of a short band sum.
-/
import Canon.FoamCategories.Kirby.BandSum
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PushedCircuits

/-!
# Closed curves of a band sum

In a diagram with one component doubled every closed curve lifts to its parallels.  In a short
band sum the band cuts the push-off and the strand that it meets and joins them: the push-off,
opened at the band, is a detour from the strand below the band to the strand above it, and the
component that is slid is the lift of its curve followed by the detour.

## Main definitions

* `FoamCat.bandColumn`: the bridge of a parallel across the two layers of a band.
* `FoamCat.BandFrame`: a band in a doubled diagram.

## Main results

* `FoamCat.exists_bandFrame`: the band of a short band sum.
* `FoamCat.BandFrame.isCircuit_lanePieces`: the circuits of the components that are not slid.
* `FoamCat.BandFrame.joins_detour`, `FoamCat.BandFrame.isCircuit_slid`: the slid component.
-/

open Diagram.Layered

namespace FoamCat

variable {r : ℕ} {u v : List Bool} {D : TangleStrand r → List (TangleStrand r)}

/-- A place of a parallel determines the strand and the parallel. -/
theorem flatPlace_inj {w : List (TangleStrand r)} {t t' a a' : ℕ} {x x' : TangleStrand r}
    (h : w[t]? = some x) (ha : a < (D x).length) (h' : w[t']? = some x') (ha' : a' < (D x').length)
    (e : flatPlace D w t a = flatPlace D w t' a') : t = t' ∧ a = a' := by
  induction w generalizing t t' with
  | nil => simp at h
  | cons y w ih =>
    cases t <;> cases t'
    · simpa [flatPlace] using e
    · obtain rfl : y = x := by simpa using h
      rw [flatPlace_succ] at e
      simp [flatPlace] at e
      omega
    · obtain rfl : y = x' := by simpa using h'
      rw [flatPlace_succ] at e
      simp [flatPlace] at e
      omega
    · rw [flatPlace_succ, flatPlace_succ, Nat.add_left_cancel_iff] at e
      obtain ⟨rfl, rfl⟩ := ih (by simpa using h) (by simpa using h') e
      exact ⟨rfl, rfl⟩

section PushOff

variable {i : Fin r} {c : Option (Fin r)} {side flip : Bool}

theorem isDoubling_pushOffStrands (i : Fin r) (c : Option (Fin r)) (side flip : Bool) :
    IsDoubling (pushOffStrands i c side flip) := by
  rintro ⟨a, b⟩
  by_cases h : a = some i
  · cases b <;> cases side <;> cases flip <;> simp [pushOffStrands, TangleStrand.reverse, h]
  · simp [pushOffStrands, TangleStrand.reverse, h]

/-- The strand of the doubled component itself is one parallel. -/
theorem pushOff_original {x : TangleStrand r} (h : x.1 = some i) :
    (bif side then 1 else 0) < (pushOffStrands i c side flip x).length ∧
      (pushOffStrands i c side flip x)[laneIndex (pushOffStrands i c side flip x).length x.2
        (bif side then 1 else 0)]? = some (some i, x.2 != false) := by
  obtain ⟨a, b⟩ := x
  obtain rfl : a = some i := h
  cases b <;> cases side <;> simp [pushOffStrands, laneIndex]

/-- The push-off is the other parallel. -/
theorem pushOff_push {x : TangleStrand r} (h : x.1 = some i) :
    (bif side then 0 else 1) < (pushOffStrands i c side flip x).length ∧
      (pushOffStrands i c side flip x)[laneIndex (pushOffStrands i c side flip x).length x.2
        (bif side then 0 else 1)]? = some (c, x.2 != flip) := by
  obtain ⟨a, b⟩ := x
  obtain rfl : a = some i := h
  cases b <;> cases side <;> simp [pushOffStrands, laneIndex]

/-- Every other strand stays single. -/
theorem pushOff_other {c₀ : Option (Fin r)} (hne : c₀ ≠ some i) {x : TangleStrand r}
    (h : x.1 = c₀) :
    0 < (pushOffStrands i c side flip x).length ∧
      (pushOffStrands i c side flip x)[laneIndex (pushOffStrands i c side flip x).length x.2 0]? =
        some (c₀, x.2 != false) := by
  obtain ⟨a, b⟩ := x
  obtain rfl : a = c₀ := h
  cases b <;> simp [pushOffStrands, laneIndex, hne]

end PushOff

variable (D) in
/-- The bridge of the parallel `a` of the point `P` of the level `j₀` across the two layers of a
band whose cap begins at the place `d`; nothing at the two places of the band. -/
def bandColumn (u : List Bool) (ls : List (TangleLayer r)) (j₀ d a : ℕ) (P : ℕ × ℕ) :
    List (ℕ × ℕ) :=
  let n := lanePlace D (levelWord u ls j₀) P.2 a
  let B := blockBottom D ls j₀
  if n = d ∨ n = d + 1 then [] else
    [(B, if n < d then n else n - 1), (B + 1, if n < d then n else n - 1)]

/-- The band of a short band sum of `T` to `T'`: at the level `j₀` the doubled diagram has the cap
of `capStrand` and the cup of `cupStrand` at the place `d`; the strand `z` of `J` stands at the
place `posZ` and the strand `w` of `i` at the place `posW` of the level, and their parallels next
to the band at `placeZ` and `placeY`. -/
structure BandFrame (T T' : FramedTangle r u v) (i : Fin r) (J : Option (Fin r)) (side flip : Bool)
    (j₀ d : ℕ) (path : ℕ × ℕ → ℕ → List (ℕ × ℕ)) (z w : TangleStrand r) (posZ posW : ℕ)
    (placeZ placeY : ℕ) : Prop where
  /-- The chains of the doubled diagram. -/
  lanes : IsPushedLanes (pushOffStrands i J side flip) u T.layers T'.layers j₀ 2 path
  /-- The band is two layers without crossings between the two halves of the doubled diagram. -/
  layers : ∃ mid : List (TangleLayer r), mid.length = 2 ∧ (∀ β, oddCrossings β mid = 0) ∧
    T'.layers = (T.layers.take j₀).flatMap (laneBlock (pushOffStrands i J side flip)) ++ mid ++
      (T.layers.drop j₀).flatMap (laneBlock (pushOffStrands i J side flip))
  /-- The band does not join `i` to itself. -/
  slid_ne : J ≠ some i
  /-- The strand `z` belongs to `J`. -/
  z_eq : z.1 = J
  /-- The strand `w` belongs to `i`. -/
  w_eq : w.1 = some i
  /-- The push-off runs against `z` at the band. -/
  flip_eq : flip = (w.2 == z.2)
  /-- The place of `z` at the level. -/
  z_at : (levelWord u T.layers j₀)[posZ]? = some z
  /-- The place of `w` at the level. -/
  w_at : (levelWord u T.layers j₀)[posW]? = some w
  /-- The parallel of `z`. -/
  placeZ_eq : lanePlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) posZ 0 = placeZ
  /-- The parallel of the push-off of `w`. -/
  placeY_eq : lanePlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) posW
    (bif side then 0 else 1) = placeY
  /-- These two are the places of the cap. -/
  places : (placeZ = d ∧ placeY = d + 1) ∨ (placeY = d ∧ placeZ = d + 1)
  /-- The other parallels go straight across the band. -/
  columns : ∀ n x, ((levelWord u T.layers j₀).flatMap (pushOffStrands i J side flip))[n]? = some x →
    n ≠ d → n ≠ d + 1 →
    Joins T'.layers x.1 x.2
      [(blockBottom (pushOffStrands i J side flip) T.layers j₀, if n < d then n else n - 1),
        (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1, if n < d then n else n - 1)]
      (blockBottom (pushOffStrands i J side flip) T.layers j₀, n)
      (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2, n)
  /-- The cap leads from `z` to the push-off below the band. -/
  cap : Joins T'.layers J z.2 [(blockBottom (pushOffStrands i J side flip) T.layers j₀, d)]
    (blockBottom (pushOffStrands i J side flip) T.layers j₀, placeZ)
    (blockBottom (pushOffStrands i J side flip) T.layers j₀, placeY)
  /-- The cup leads from the push-off to `z` above the band. -/
  cup : Joins T'.layers J z.2 [(blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1, d)]
    (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2, placeY)
    (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2, placeZ)

/-- A straight strand across a cap followed by a cup at the same place. -/
theorem joins_column {ls' : List (TangleLayer r)} {B : ℕ} {pre post : List (TangleStrand r)}
    {a b : TangleStrand r} (h₁ : ls'[B]? = some (pre, .cap a, post))
    (h₂ : ls'[B + 1]? = some (pre, .cup b, post)) {n : ℕ} {x : TangleStrand r}
    (hx : (pre ++ [a.reverse, a] ++ post)[n]? = some x) (h : n ≠ pre.length)
    (h' : n ≠ pre.length + 1) :
    Joins ls' x.1 x.2 [(B, if n < pre.length then n else n - 1),
      (B + 1, if n < pre.length then n else n - 1)] (B, n) (B + 2, n) := by
  by_cases hn : n < pre.length
  · rw [List.append_assoc, List.getElem?_append_left hn] at hx
    rw [if_pos hn]
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    refine Joins.append (q := [(B + 1, n)]) (B := (B + 1, n)) (Joins.ofUpward ?_)
      (Joins.ofUpward ?_)
    · simp [segmentAt, h₁, layerSegments, List.getElem?_append, hn]
    · simp [segmentAt, h₂, layerSegments, List.getElem?_append, hn]
  · obtain ⟨k, rfl⟩ : ∃ k, n = pre.length + (2 + k) := ⟨n - pre.length - 2, by omega⟩
    rw [List.getElem?_append_right (by simp)] at hx
    simp only [List.length_append, List.length_cons, List.length_nil] at hx
    rw [show pre.length + (2 + k) - (pre.length + (0 + 1 + 1)) = k by omega] at hx
    rw [if_neg (by omega)]
    refine Joins.append (q := [(B + 1, pre.length + (2 + k) - 1)]) (B := (B + 1, pre.length + k))
      (Joins.ofUpward ?_) (Joins.ofUpward ?_)
    · simp [segmentAt, h₁, layerSegments, Piece.cap, List.getElem?_append, hx, Piece.dom,
        Piece.cod, Nat.add_assoc, show pre.length + (2 + k) - 1 = pre.length + (1 + k) by omega]
    · simp [segmentAt, h₂, layerSegments, Piece.cup, List.getElem?_append, hx, Piece.dom,
        Piece.cod, Nat.add_assoc, show pre.length + (2 + k) - 1 = pre.length + (1 + k) by omega]

/-- The turning segments of a cap and a cup. -/
theorem joins_turns {ls' : List (TangleLayer r)} {B : ℕ} {pre post : List (TangleStrand r)}
    {a b : TangleStrand r} (h₁ : ls'[B]? = some (pre, .cap a, post))
    (h₂ : ls'[B + 1]? = some (pre, .cup b, post)) :
    Joins ls' a.1 a.2 [(B, pre.length)] (B, pre.length + 1) (B, pre.length) ∧
      Joins ls' b.1 b.2 [(B + 1, pre.length)] (B + 2, pre.length + 1) (B + 2, pre.length) :=
  ⟨Joins.ofUpward (by simp [segmentAt, h₁, layerSegments, Piece.cap, List.getElem?_append]),
    Joins.ofUpward (by simp [segmentAt, h₂, layerSegments, Piece.cup, List.getElem?_append])⟩

/-- **The band of a short band sum.** -/
theorem exists_bandFrame {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
    (h : IsShortBandSum T T' i J) : ∃ side flip j₀ d path z w posZ posW placeZ placeY,
      BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY := by
  obtain ⟨j, p, q, z, w, hw, hz, rfl, ⟨e, eT⟩ | ⟨e, eT⟩⟩ := h
  all_goals dsimp only at eT
  · generalize hD : pushOffStrands i z.1 w.2 (w.2 == z.2) = D at eT
    have hdbl : IsDoubling D := hD ▸ isDoubling_pushOffStrands _ _ _ _
    obtain ⟨path, hP⟩ := exists_isPushedLanes hdbl T.isPath
      (ls' := T'.layers) (mid := [(p.flatMap D, .cap z.reverse, w :: q.flatMap D),
        (p.flatMap D, .cup z, w :: q.flatMap D)]) (j₀ := j) (by subst hD; exact eT)
    have hB : ∀ n < 2, T'.layers[blockBottom D T.layers j + n]? =
        [((p.flatMap D, Piece.cap z.reverse, w :: q.flatMap D) : TangleLayer r),
          (p.flatMap D, .cup z, w :: q.flatMap D)][n]? := fun n hn => by
      have eT' : T'.layers = (T.layers.take j).flatMap (laneBlock D) ++
          [((p.flatMap D, Piece.cap z.reverse, w :: q.flatMap D) : TangleLayer r),
            (p.flatMap D, .cup z, w :: q.flatMap D)] ++
          (T.layers.drop j).flatMap (laneBlock D) := by subst hD; exact eT
      rw [eT', List.append_assoc, blockBottom, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using hn)]
    have h₁ := hB 0 (by omega)
    have h₂ := hB 1 (by omega)
    simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at h₁ h₂
    have eW : (levelWord u T.layers j).flatMap D =
        p.flatMap D ++ [z.reverse.reverse, z.reverse] ++ w :: q.flatMap D := by
      subst hD
      rw [e]
      cases hw2 : w.2 <;> cases hz2 : z.2 <;>
        simp [pushOffStrands, hw, hz, TangleStrand.reverse, hw2, hz2, Prod.ext_iff]
    obtain ⟨hcap, hcup⟩ := joins_turns h₁ h₂
    refine ⟨w.2, w.2 == z.2, j, (p.flatMap D).length, path, z, w, p.length, p.length + 1,
      (p.flatMap D).length, (p.flatMap D).length + 1, ?_⟩
    subst hD
    refine ⟨hP, ⟨_, rfl, fun β => by simp [oddCrossings, Piece.cap, Piece.cup], eT⟩, hz, rfl, hw,
      rfl, by simp [e], by simp [e], ?_, ?_, .inl ⟨rfl, rfl⟩,
      fun n x hx hn hn' => joins_column h₁ h₂ (eW ▸ hx) hn hn', ?_, hcup⟩
    · cases hz2 : z.2 <;>
        simp [e, lanePlace, flatPlace, pushOffStrands, hz, laneIndex, hz2, List.length_flatMap]
    · cases hw2 : w.2 <;>
        simp [e, lanePlace, flatPlace, pushOffStrands, hw, hz, laneIndex, hw2, List.length_flatMap,
          List.take_append, List.take_of_length_le]
    · simpa [TangleStrand.reverse] using hcap.reverse
  · generalize hD : pushOffStrands i z.1 (!w.2) (w.2 == z.2) = D at eT
    have hdbl : IsDoubling D := hD ▸ isDoubling_pushOffStrands _ _ _ _
    obtain ⟨path, hP⟩ := exists_isPushedLanes hdbl T.isPath
      (ls' := T'.layers) (mid := [(p.flatMap D ++ [w], .cap z, q.flatMap D),
        (p.flatMap D ++ [w], .cup z.reverse, q.flatMap D)]) (j₀ := j) (by subst hD; exact eT)
    have hB : ∀ n < 2, T'.layers[blockBottom D T.layers j + n]? =
        [((p.flatMap D ++ [w], Piece.cap z, q.flatMap D) : TangleLayer r),
          (p.flatMap D ++ [w], .cup z.reverse, q.flatMap D)][n]? := fun n hn => by
      have eT' : T'.layers = (T.layers.take j).flatMap (laneBlock D) ++
          [((p.flatMap D ++ [w], Piece.cap z, q.flatMap D) : TangleLayer r),
            (p.flatMap D ++ [w], .cup z.reverse, q.flatMap D)] ++
          (T.layers.drop j).flatMap (laneBlock D) := by subst hD; exact eT
      rw [eT', List.append_assoc, blockBottom, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using hn)]
    have h₁ := hB 0 (by omega)
    have h₂ := hB 1 (by omega)
    simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at h₁ h₂
    have eW : (levelWord u T.layers j).flatMap D =
        (p.flatMap D ++ [w]) ++ [z.reverse, z] ++ q.flatMap D := by
      subst hD
      rw [e]
      cases hw2 : w.2 <;> cases hz2 : z.2 <;>
        simp [pushOffStrands, hw, hz, TangleStrand.reverse, hw2, hz2]
    obtain ⟨hcap, hcup⟩ := joins_turns h₁ h₂
    refine ⟨!w.2, w.2 == z.2, j, (p.flatMap D ++ [w]).length, path, z, w, p.length + 1, p.length,
      (p.flatMap D ++ [w]).length + 1, (p.flatMap D ++ [w]).length, ?_⟩
    subst hD
    refine ⟨hP, ⟨_, rfl, fun β => by simp [oddCrossings, Piece.cap, Piece.cup], eT⟩, hz, rfl, hw,
      rfl, by simp [e], by simp [e], ?_, ?_, .inr ⟨rfl, rfl⟩,
      fun n x hx hn hn' => joins_column h₁ h₂ (eW ▸ hx) hn hn', hcap, ?_⟩
    · cases hz2 : z.2 <;>
        simp [e, lanePlace, flatPlace, pushOffStrands, hw, hz, laneIndex, hz2, List.length_flatMap,
          List.take_append, List.take_of_length_le, apply_ite List.length]
    · cases hw2 : w.2 <;>
        simp [e, lanePlace, flatPlace, pushOffStrands, hw, laneIndex, hw2, List.length_flatMap]
    · simpa [TangleStrand.reverse] using hcup.reverse

/-- A point of a closed component begins one of its segments. -/
theorem exists_segment_tail (T : FramedTangle r u v) {k : Fin r} {j pos : ℕ} {x : TangleStrand r}
    (h : (levelWord u T.layers j)[pos]? = some x) (hx : x.1 = some k) {circ : List (ℕ × ℕ)}
    (hc : IsCircuit T.layers k circ) :
    ∃ t τ, t ∈ circ ∧ segmentAt T.layers t = some τ ∧ τ.tail = (j, pos) := by
  obtain ⟨hlev, htop⟩ := levelWord_eq T.isPath
  have hj : j < T.layers.length := by
    by_contra hlt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hlt) with e | hgt
    · rw [← e, htop] at h
      simp only [List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨b, -, rfl⟩ := h
      simp at hx
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      simp [levelWord, List.getElem?_eq_none (show T.layers.length ≤ j by omega)] at h
  obtain ⟨l, hl⟩ : ∃ l, T.layers[j]? = some l := ⟨_, List.getElem?_eq_getElem hj⟩
  rw [hlev j l hl] at h
  have hs := congrArg (fun L : List _ => L[pos]?) (map_bottomSlots l j)
  simp only [List.getElem?_map, h, Option.map_some, Option.map_eq_some_iff] at hs
  obtain ⟨n, hn, σ, hσ, hσx⟩ := hs
  have hseg : segmentAt T.layers (j, n) = some σ := by simp [segmentAt, hl, hσ]
  have hmem : (j, n) ∈ circ := hc.2 _ _ hseg (hσx.trans hx)
  rcases ((isEnd_layerSegments hσ).1 (j, pos)).2 (.inl ⟨rfl, hn⟩) with e | e
  · exact ⟨_, σ, hmem, hseg, e⟩
  · obtain ⟨q, hq, ⟨q', rfl⟩, hrun⟩ := exists_run_of_isCycle hc.1 hmem hseg
    rcases q' with _ | ⟨t, q'⟩
    · obtain ⟨y, w, τ, ew, hτ, eτ⟩ := hrun.exists_last
      obtain rfl : (j, n) = y := by simpa using congrArg List.getLast? ew
      obtain rfl : σ = τ := Option.some_injective _ (hseg.symm.trans hτ)
      exact ⟨_, σ, hmem, hseg, eτ.symm.trans e⟩
    · obtain ⟨σ', τ, hσ', hτ, e'⟩ := (List.isChain_cons_cons.1 hrun.isChain).1
      obtain rfl : σ = σ' := Option.some_injective _ (hseg.symm.trans hσ')
      exact ⟨t, τ, hq.subset (by simp), hτ, e'.symm.trans e⟩

/-- A point of a closed component begins a circuit of it. -/
theorem exists_circuit_at (T : FramedTangle r u v) {k : Fin r} {j pos : ℕ} {x : TangleStrand r}
    (h : (levelWord u T.layers j)[pos]? = some x) (hx : x.1 = some k) :
    ∃ q t τ, IsCircuit T.layers k q ∧ q.head? = some t ∧ segmentAt T.layers t = some τ ∧
      τ.tail = (j, pos) := by
  obtain ⟨circ, hc⟩ := T.exists_circuit k
  obtain ⟨t, τ, ht, hτ, et⟩ := exists_segment_tail T h hx hc
  obtain ⟨q, hq, ⟨q', rfl⟩, hrun⟩ := exists_run_of_isCycle hc.1 ht hτ
  exact ⟨_, t, τ, FramedTangle.isCircuit_of_isCycle
    (hrun.isCycle (hq.nodup_iff.2 hc.1.2.1)), rfl, hτ, et⟩

theorem mem_laneBridge {ls : List (TangleLayer r)} {j₀ : ℕ} {col : ℕ × ℕ → List (ℕ × ℕ)}
    {s t : ℕ × ℕ} (h : t ∈ laneBridge ls j₀ col s) :
    ∃ σ, segmentAt ls s = some σ ∧ σ.head.1 = j₀ ∧ t ∈ col σ.head := by
  cases hs : segmentAt ls s with
  | none => simp [laneBridge, hs] at h
  | some σ =>
    simp only [laneBridge, hs, Option.elim_some] at h
    split_ifs at h with h₁ h₂
    · exact ⟨σ, rfl, h₁, h⟩
    · exact ⟨σ, rfl, h₁, List.mem_reverse.1 h⟩
    · simp at h

theorem mem_bandColumn {u : List Bool} {ls : List (TangleLayer r)} {j₀ d a : ℕ} {P t : ℕ × ℕ}
    (h : t ∈ bandColumn D u ls j₀ d a P) :
    lanePlace D (levelWord u ls j₀) P.2 a ≠ d ∧ lanePlace D (levelWord u ls j₀) P.2 a ≠ d + 1 ∧
      (t.1 = blockBottom D ls j₀ ∨ t.1 = blockBottom D ls j₀ + 1) ∧
      t.2 = (if lanePlace D (levelWord u ls j₀) P.2 a < d then lanePlace D (levelWord u ls j₀) P.2 a
        else lanePlace D (levelWord u ls j₀) P.2 a - 1) := by
  unfold bandColumn at h
  dsimp only at h
  split_ifs at h with hn hlt
  all_goals simp at h
  all_goals
    rw [not_or] at hn
    rcases h with rfl | rfl
    all_goals simp [hn, hlt]

theorem nodup_laneBridge_bandColumn {u : List Bool} {ls : List (TangleLayer r)} {j₀ d a : ℕ}
    (s : ℕ × ℕ) : (laneBridge ls j₀ (bandColumn D u ls j₀ d a) s).Nodup := by
  cases hs : segmentAt ls s with
  | none => simp [laneBridge, hs]
  | some σ =>
    simp only [laneBridge, hs, Option.elim_some, bandColumn]
    split_ifs <;> simp

/-- The chain of the parallel `a` of a segment, with its bridge across the band. -/
def lanePiece (j₀ d : ℕ) (path : ℕ × ℕ → ℕ → List (ℕ × ℕ)) (a : ℕ) (T : FramedTangle r u v)
    (D : TangleStrand r → List (TangleStrand r)) (s : ℕ × ℕ) : List (ℕ × ℕ) :=
  path s a ++ laneBridge T.layers j₀ (bandColumn D u T.layers j₀ d a) s

namespace BandFrame

variable {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)} {side flip : Bool}
  {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  {c c₀ : Option (Fin r)} {a : ℕ} {f : Bool}
  (hlane : ∀ x : TangleStrand r, x.1 = c₀ → a < (pushOffStrands i J side flip x).length ∧
    (pushOffStrands i J side flip x)[laneIndex (pushOffStrands i J side flip x).length x.2 a]? =
      some (c, x.2 != f))

include hlane in
/-- Two parallels share no place. -/
theorem lane_inj {c' c₀' : Option (Fin r)} {a' : ℕ} {f' : Bool}
    (hlane' : ∀ x : TangleStrand r, x.1 = c₀' → a' < (pushOffStrands i J side flip x).length ∧
      (pushOffStrands i J side flip x)[laneIndex (pushOffStrands i J side flip x).length x.2 a']? =
        some (c', x.2 != f'))
    {wd : List (TangleStrand r)} {p p' : ℕ} {b b' : Bool} (h : wd[p]? = some (c₀, b))
    (h' : wd[p']? = some (c₀', b'))
    (e : lanePlace (pushOffStrands i J side flip) wd p a =
      lanePlace (pushOffStrands i J side flip) wd p' a') : p = p' ∧ a = a' ∧ c₀ = c₀' := by
  have ha := (hlane (c₀, b) rfl).1
  have ha' := (hlane' (c₀', b') rfl).1
  rw [lanePlace_eq h, lanePlace_eq h'] at e
  obtain ⟨rfl, e'⟩ := flatPlace_inj h (laneIndex_lt _ ha) h' (laneIndex_lt _ ha') e
  rw [h] at h'
  obtain ⟨rfl, rfl⟩ : c₀ = c₀' ∧ b = b' := by simpa using h'
  refine ⟨rfl, ?_, rfl⟩
  rw [← laneIndex_laneIndex b ha, e', laneIndex_laneIndex b ha']

include F hlane in
/-- A parallel that is neither of the two at the band goes straight across it. -/
theorem lanePlace_ne {p : ℕ} {b : Bool} (h : (levelWord u T.layers j₀)[p]? = some (c₀, b))
    (hz : ¬ (p = posZ ∧ a = 0)) (hw : ¬ (p = posW ∧ a = bif side then 0 else 1)) :
    lanePlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) p a ≠ d ∧
      lanePlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) p a ≠ d + 1 := by
  have hzw : (levelWord u T.layers j₀)[posZ]? = some (J, z.2) := F.z_eq ▸ F.z_at
  have hww : (levelWord u T.layers j₀)[posW]? = some (some i, w.2) := F.w_eq ▸ F.w_at
  have n1 : lanePlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) p a ≠ placeZ := by
    intro e
    obtain ⟨rfl, rfl, -⟩ := lane_inj hlane (fun _ hx => pushOff_other F.slid_ne hx) h hzw
      (e.trans F.placeZ_eq.symm)
    exact hz ⟨rfl, rfl⟩
  have n2 : lanePlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) p a ≠ placeY := by
    intro e
    obtain ⟨rfl, rfl, -⟩ := lane_inj hlane (fun _ hx => pushOff_push hx) h hww
      (e.trans F.placeY_eq.symm)
    exact hw ⟨rfl, rfl⟩
  rcases F.places with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨n1, n2⟩, ⟨n2, n1⟩]

include F hlane in
/-- The bridge of a parallel that goes straight across the band. -/
theorem joins_bandColumn {P : ℕ × ℕ} {b : Bool}
    (h : (levelWord u T.layers j₀)[P.2]? = some (c₀, b))
    (hz : ¬ (P.2 = posZ ∧ a = 0)) (hw : ¬ (P.2 = posW ∧ a = bif side then 0 else 1)) :
    Joins T'.layers c (b != f) (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d a P)
      (blockBottom (pushOffStrands i J side flip) T.layers j₀,
        lanePlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) P.2 a)
      (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2,
        lanePlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) P.2 a) := by
  obtain ⟨n1, n2⟩ := F.lanePlace_ne hlane h hz hw
  obtain ⟨ha, hx⟩ := hlane (c₀, b) rfl
  have hW := (getElem?_flatMap_flatPlace h (laneIndex_lt _ ha)).trans hx
  rw [← lanePlace_eq h] at hW
  simpa [bandColumn, n1, n2] using F.columns _ _ hW n1 n2

include hlane in
/-- Two bridges share a segment only if they are the same. -/
theorem eq_of_mem_bridges {c' c₀' : Option (Fin r)} {a' : ℕ} {f' : Bool}
    (hlane' : ∀ x : TangleStrand r, x.1 = c₀' → a' < (pushOffStrands i J side flip x).length ∧
      (pushOffStrands i J side flip x)[laneIndex (pushOffStrands i J side flip x).length x.2 a']? =
        some (c', x.2 != f'))
    {s s' t : ℕ × ℕ} (hs : ∃ σ, segmentAt T.layers s = some σ ∧ σ.strand.1 = c₀)
    (hs' : ∃ σ, segmentAt T.layers s' = some σ ∧ σ.strand.1 = c₀')
    (ht : t ∈ laneBridge T.layers j₀
      (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d a) s)
    (ht' : t ∈ laneBridge T.layers j₀
      (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d a') s') :
    s = s' ∧ a = a' ∧ c₀ = c₀' := by
  obtain ⟨σ, hσ, hj, ht⟩ := mem_laneBridge ht
  obtain ⟨σ', hσ', hj', ht'⟩ := mem_laneBridge ht'
  obtain ⟨_, hσ₂, rfl⟩ := hs
  obtain rfl := Option.some_injective _ (hσ.symm.trans hσ₂)
  obtain ⟨_, hσ₂, rfl⟩ := hs'
  obtain rfl := Option.some_injective _ (hσ'.symm.trans hσ₂)
  obtain ⟨-, b, hb, -⟩ := endStrand_level T.isPath hσ
  obtain ⟨-, b', hb', -⟩ := endStrand_level T.isPath hσ'
  rw [hj] at hb
  rw [hj'] at hb'
  obtain ⟨n1, n2, -, n3⟩ := mem_bandColumn ht
  obtain ⟨m1, m2, -, m3⟩ := mem_bandColumn ht'
  rw [n3] at m3
  obtain ⟨e, rfl, hc⟩ := lane_inj hlane hlane' hb hb' (by split_ifs at m3 <;> omega)
  exact ⟨head_inj T.isPath hσ hσ' (Prod.ext (hj.trans hj'.symm) e), rfl, hc⟩

include F hlane in
/-- The pieces of a curve avoid the two turning segments of the band and repeat nothing. -/
theorem nodup_pieces {q : List (ℕ × ℕ)} (hn : q.Nodup)
    (hq : ∀ s ∈ q, ∃ σ, segmentAt T.layers s = some σ ∧ σ.strand.1 = c₀) :
    (q.flatMap (lanePiece j₀ d path a T (pushOffStrands i J side flip))).Nodup ∧
      ∀ t ∈ q.flatMap (lanePiece j₀ d path a T (pushOffStrands i J side flip)),
        t ≠ (blockBottom (pushOffStrands i J side flip) T.layers j₀, d) ∧
        t ≠ (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1, d) := by
  refine ⟨F.lanes.nodup_lift hlane hn hq (fun s _ t ht => ?_)
    (fun s _ => nodup_laneBridge_bandColumn s)
    (fun s hs s' hs' t ht ht' => (eq_of_mem_bridges hlane hlane (hq s hs) (hq s' hs') ht ht').1),
    fun t ht => ?_⟩
  · obtain ⟨_, -, -, h⟩ := mem_laneBridge ht
    obtain ⟨-, -, h, -⟩ := mem_bandColumn h
    omega
  · obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨σ, hσ, hc⟩ := hq s hs
      obtain ⟨h1, h2⟩ := F.lanes.level s σ a hσ (hlane _ hc).1 t ht
      by_cases h : s.1 < j₀
      · have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers
          (show s.1 + 1 ≤ j₀ by omega)
        simp only [h, if_true] at h2
        constructor <;> rintro rfl <;> simp at h2 <;> omega
      · have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers (Nat.le_of_not_lt h)
        simp only [h, if_false] at h1
        constructor <;> rintro rfl <;> simp at h1 <;> omega
    · obtain ⟨_, -, -, h⟩ := mem_laneBridge ht
      obtain ⟨n1, n2, -, n3⟩ := mem_bandColumn h
      constructor <;> rintro rfl <;> simp only at n3 <;> split_ifs at n3 <;> omega

include F hlane in
/-- **A curve that the band cuts at one point**, read from that point. -/
theorem joins_cutLift {q : List (ℕ × ℕ)} (hc : IsCycle T.layers c₀ q) {pos place : ℕ}
    {x : TangleStrand r} {t : ℕ × ℕ} {τ : Segment r} (ht : q.head? = some t)
    (hτ : segmentAt T.layers t = some τ) (et : τ.tail = (j₀, pos))
    (hx : (levelWord u T.layers j₀)[pos]? = some x)
    (hplace : lanePlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) pos a = place)
    (hd : place = d ∨ place = d + 1)
    (hother : ∀ p b, (levelWord u T.layers j₀)[p]? = some (c₀, b) → p ≠ pos →
      ¬ (p = posZ ∧ a = 0) ∧ ¬ (p = posW ∧ a = bif side then 0 else 1)) :
    Joins T'.layers c (!f) (q.flatMap (lanePiece j₀ d path a T (pushOffStrands i J side flip)))
        (blockBottom (pushOffStrands i J side flip) T.layers j₀ + (if x.2 then 2 else 0), place)
        (blockBottom (pushOffStrands i J side flip) T.layers j₀ + (if x.2 then 0 else 2),
          place) := by
  obtain ⟨t', τ', ht', hτ', hrun⟩ := exists_run_path hc
  obtain rfl : t = t' := Option.some_injective _ (ht.symm.trans ht')
  obtain rfl : τ = τ' := Option.some_injective _ (hτ.symm.trans hτ')
  obtain ⟨y, q₀, υ, ey, hυ, eυ⟩ := hrun.exists_last
  have hqn : q.Nodup := hc.2.1
  have hlift := F.lanes.joins_lift T.isPath hlane
    (col := bandColumn (pushOffStrands i J side flip) u T.layers j₀ d a) hrun
    (fun s hs σ hσ hj b hb => by
      have hb1 : σ.head.2 ≠ pos := fun e => by
        have : s = y := head_inj T.isPath hσ hυ ((Prod.ext hj e).trans (eυ.trans et).symm)
        subst this ey
        rw [List.dropLast_concat] at hs
        exact (List.nodup_append.1 hqn).2.2 _ hs _ (by simp) rfl
      obtain ⟨h1, h2⟩ := hother _ b (by rw [← hj]; exact hb) hb1
      exact F.joins_bandColumn hlane (by rw [← hj]; exact hb) h1 h2)
    t y ht (by simp [ey])
  have hb : laneBridge T.layers j₀ (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d a) y =
      [] := by
    simp [laneBridge, hυ, eυ, et, bandColumn, hplace, hd]
  have hflat : (liftBlocks T.layers path a j₀
      (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d a) q).flatten =
      q.flatMap (lanePiece j₀ d path a T (pushOffStrands i J side flip)) := by
    subst ey
    simp [liftBlocks, List.flatMap_def, lanePiece, hb]
    rfl
  rw [hflat] at hlift
  obtain ⟨b₁, h₁, e₁⟩ := (endStrand_level T.isPath hτ).1
  obtain ⟨b₂, h₂, e₂⟩ := (endStrand_level T.isPath hυ).2
  rw [et] at h₁ e₁
  rw [eυ, et] at h₂ e₂
  simp only at h₁ e₁ h₂ e₂
  rw [hx, Option.some.injEq] at h₁ h₂
  have hb₁ : x.2 = b₁ := by rw [h₁]
  have hb₂ : x.2 = b₂ := by rw [h₂]
  subst hb₁ hb₂
  simp only [lanePoint, et, hplace] at hlift
  cases hb : x.2
  · simp only [hb, Bool.false_eq_true, if_false] at e₁ e₂ hlift ⊢
    simpa [show t.1 < j₀ by omega, show ¬ y.1 < j₀ by omega] using hlift
  · simp only [hb, if_true] at e₁ e₂ hlift ⊢
    simpa [show ¬ t.1 < j₀ by omega, show y.1 < j₀ by omega] using hlift

include F in
/-- **The circuits of the components that are not slid.** -/
theorem isCircuit_lanePieces {k : Fin r} (hk : some k ≠ J) {circ : List (ℕ × ℕ)}
    (hc : IsCircuit T.layers k circ) :
    IsCircuit T'.layers k (circ.flatMap
      (lanePiece j₀ d path (if k = i then (bif side then 1 else 0) else 0) T
        (pushOffStrands i J side flip))) := by
  let a₀ : ℕ := if k = i then (bif side then 1 else 0) else 0
  have hlane : ∀ x : TangleStrand r, x.1 = some k → a₀ < (pushOffStrands i J side flip x).length ∧
      (pushOffStrands i J side flip x)[laneIndex (pushOffStrands i J side flip x).length x.2 a₀]? =
        some (some k, x.2 != false) := by
    intro x hx
    by_cases h : k = i
    · subst h
      simpa [a₀] using pushOff_original (c := J) (side := side) (flip := flip) hx
    · simpa [a₀, h] using
        pushOff_other (i := i) (c := J) (side := side) (flip := flip)
          (fun e => h (Option.some_injective _ e)) hx
  have hcyc := F.lanes.isCycle_lift T.isPath hlane
    (col := bandColumn (pushOffStrands i J side flip) u T.layers j₀ d a₀) hc.1
    (fun s _ σ _ hj b hb => by
      rw [hj] at hb
      refine F.joins_bandColumn hlane hb (fun h => ?_) (fun h => ?_)
      · rw [h.1, F.z_at] at hb
        exact hk (by rw [← F.z_eq, Option.some_injective _ hb])
      · rw [h.1, F.w_at] at hb
        obtain rfl : k = i := by
          simpa [F.w_eq, eq_comm] using congrArg Prod.fst (Option.some_injective _ hb)
        have := h.2
        cases side <;> simp [a₀] at this)
    (fun s _ t ht => by
      obtain ⟨_, -, -, h⟩ := mem_laneBridge ht
      obtain ⟨-, -, h, -⟩ := mem_bandColumn h
      omega)
    (fun s _ => nodup_laneBridge_bandColumn s)
    (fun s hs s' hs' t ht ht' =>
      (eq_of_mem_bridges hlane hlane (hc.1.2.2.1 s hs) (hc.1.2.2.1 s' hs') ht ht').1)
  exact FramedTangle.isCircuit_of_isCycle
    (by simp only [Bool.false_eq_true, if_false] at hcyc; exact hcyc)

include F in
/-- **The detour of the band**: the push-off, opened at the band, leads from the strand of `J`
below the band to the one above. -/
theorem joins_detour {q : List (ℕ × ℕ)} (hc : IsCircuit T.layers i q) {t : ℕ × ℕ} {τ : Segment r}
    (ht : q.head? = some t) (hτ : segmentAt T.layers t = some τ) (et : τ.tail = (j₀, posW)) :
      let B := blockBottom (pushOffStrands i J side flip) T.layers j₀
      let mid := q.flatMap (lanePiece j₀ d path (bif side then 0 else 1) T
        (pushOffStrands i J side flip))
      let det := [(B, d)] ++ (if w.2 then mid.reverse else mid) ++ [(B + 1, d)]
      Joins T'.layers J z.2 det (B, placeZ) (B + 2, placeZ) ∧ det.Nodup := by
  have hlane := fun (x : TangleStrand r) (hx : x.1 = some i) =>
    pushOff_push (c := J) (side := side) (flip := flip) hx
  have hmid := F.joins_cutLift hlane hc.1 ht hτ et F.w_at F.placeY_eq
    (by rcases F.places with h | h <;> omega)
    (fun p b hb hne => ⟨fun h => F.slid_ne (by
        rw [h.1, F.z_at] at hb
        rw [← F.z_eq, Option.some_injective _ hb]), fun h => hne h.1⟩)
  obtain ⟨hn, hoff⟩ := F.nodup_pieces hlane hc.1.2.1 hc.1.2.2.1
  dsimp only
  generalize q.flatMap _ = mid at hmid hn hoff
  refine ⟨(F.cap.append ?_).append F.cup, ?_⟩
  · cases hw : w.2 <;> simp only [hw, F.flip_eq, if_true, Bool.false_eq_true, if_false] at hmid ⊢
    · cases hz : z.2 <;> simpa [hz] using hmid
    · cases hz : z.2 <;> simpa [hz] using hmid.reverse
  · have hmem : ∀ t ∈ (if w.2 then mid.reverse else mid),
        t ≠ (blockBottom (pushOffStrands i J side flip) T.layers j₀, d) ∧
          t ≠ (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1, d) :=
      fun t ht => hoff t (by split at ht <;> simpa using ht)
    refine List.nodup_append.2 ⟨List.nodup_cons.2 ⟨fun h => (hmem _ h).1 rfl, ?_⟩, by simp,
      fun t ht t' ht' => ?_⟩
    · split
      exacts [List.nodup_reverse.2 hn, hn]
    · obtain rfl := List.mem_singleton.1 ht'
      rcases List.mem_cons.1 ht with rfl | ht
      · simp
      · exact (hmem _ ht).2

include F in
/-- **The circuit of a slid component**: the lift of its curve, cut at the band, and the
detour. -/
theorem isCircuit_slid {k : Fin r} (hk : J = some k) {qJ qI : List (ℕ × ℕ)}
    (hc : IsCircuit T.layers k qJ) (hcI : IsCircuit T.layers i qI) {t t' : ℕ × ℕ} {τ τ' : Segment r}
    (ht : qJ.head? = some t) (hτ : segmentAt T.layers t = some τ) (et : τ.tail = (j₀, posZ))
    (ht' : qI.head? = some t') (hτ' : segmentAt T.layers t' = some τ')
    (et' : τ'.tail = (j₀, posW)) :
      let B := blockBottom (pushOffStrands i J side flip) T.layers j₀
      let mid := qI.flatMap (lanePiece j₀ d path (bif side then 0 else 1) T
        (pushOffStrands i J side flip))
      let det := [(B, d)] ++ (if w.2 then mid.reverse else mid) ++ [(B + 1, d)]
      IsCircuit T'.layers k (qJ.flatMap (lanePiece j₀ d path 0 T (pushOffStrands i J side flip)) ++
        if z.2 then det else det.reverse) := by
  have hlane := fun (x : TangleStrand r) (hx : x.1 = J) =>
    pushOff_other (c := J) (side := side) (flip := flip) F.slid_ne hx
  have hlaneI := fun (x : TangleStrand r) (hx : x.1 = some i) =>
    pushOff_push (c := J) (side := side) (flip := flip) hx
  have hdet := F.joins_detour hcI ht' hτ' et'
  have hmid := F.joins_cutLift hlane (hk ▸ hc.1) ht hτ et F.z_at F.placeZ_eq
    (by rcases F.places with h | h <;> omega)
    (fun p b hb hne => ⟨fun h => hne h.1, fun h => F.slid_ne (by
      rw [h.1, F.w_at] at hb
      rw [← F.w_eq, Option.some_injective _ hb])⟩)
  have hnamesJ : ∀ s ∈ qJ, ∃ σ, segmentAt T.layers s = some σ ∧ σ.strand.1 = J :=
    fun s hs => hk ▸ hc.1.2.2.1 s hs
  have hnamesI : ∀ s ∈ qI, ∃ σ, segmentAt T.layers s = some σ ∧ σ.strand.1 = some i :=
    hcI.1.2.2.1
  obtain ⟨hn, hoff⟩ := F.nodup_pieces hlane hc.1.2.1 hnamesJ
  refine FramedTangle.isCircuit_of_isCycle ?_
  obtain ⟨hj, hnd⟩ := hdet
  have hsep : ∀ t ∈ qJ.flatMap (lanePiece j₀ d path 0 T (pushOffStrands i J side flip)),
      t ∉ qI.flatMap (lanePiece j₀ d path (bif side then 0 else 1) T
        (pushOffStrands i J side flip)) := by
    intro t ht ht'
    obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨s', hs', ht'⟩ := List.mem_flatMap.1 ht'
    obtain ⟨σ, hσ, hcσ⟩ := hnamesJ s hs
    obtain ⟨σ', hσ', hcσ'⟩ := hnamesI s' hs'
    have hmid : ∀ {s σ a}, segmentAt T.layers s = some σ →
        a < (pushOffStrands i J side flip σ.strand).length → ∀ t ∈ path s a, ∀ a' s',
        t ∉ laneBridge T.layers j₀
          (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d a') s' := by
      intro s σ a hσ ha t ht a' s' ht'
      obtain ⟨h1, h2⟩ := F.lanes.level s σ a hσ ha t ht
      obtain ⟨_, -, -, h⟩ := mem_laneBridge ht'
      obtain ⟨-, -, h, -⟩ := mem_bandColumn h
      by_cases hlt : s.1 < j₀
      · have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers
          (show s.1 + 1 ≤ j₀ by omega)
        simp only [hlt, if_true] at h2
        omega
      · have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers
          (Nat.le_of_not_lt hlt)
        simp only [hlt, if_false] at h1
        omega
    rcases List.mem_append.1 ht with ht | ht <;> rcases List.mem_append.1 ht' with ht' | ht'
    · obtain ⟨rfl, -⟩ := F.lanes.unique _ _ _ _ _ _ hσ (hlane _ hcσ).1 hσ' (hlaneI _ hcσ').1
        t ht ht'
      obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
      exact F.slid_ne (hcσ.symm.trans hcσ')
    · exact hmid hσ (hlane _ hcσ).1 t ht _ _ ht'
    · exact hmid hσ' (hlaneI _ hcσ').1 t ht' _ _ ht
    · exact F.slid_ne (eq_of_mem_bridges hlane hlaneI ⟨σ, hσ, hcσ⟩ ⟨σ', hσ', hcσ'⟩ ht ht').2.2
  subst hk
  have hdisj : ∀ t ∈ qJ.flatMap (lanePiece j₀ d path 0 T (pushOffStrands i (some k) side flip)),
      ∀ t' ∈ [(blockBottom (pushOffStrands i (some k) side flip) T.layers j₀, d)] ++
        (if w.2 then (qI.flatMap (lanePiece j₀ d path (bif side then 0 else 1) T
          (pushOffStrands i (some k) side flip))).reverse
        else qI.flatMap (lanePiece j₀ d path (bif side then 0 else 1) T
          (pushOffStrands i (some k) side flip))) ++
        [(blockBottom (pushOffStrands i (some k) side flip) T.layers j₀ + 1, d)], t ≠ t' := by
    rintro t ht t' ht' rfl
    simp only [List.mem_append, List.mem_singleton] at ht'
    rcases ht' with (rfl | ht') | rfl
    · exact (hoff _ ht).1 rfl
    · exact hsep _ ht (by split at ht' <;> simpa using ht')
    · exact (hoff _ ht).2 rfl
  cases hz : z.2
  · simp only [hz, Bool.false_eq_true, if_false, Bool.not_false] at hmid hj ⊢
    have h := hmid.append (q := _) hj.reverse
    exact h.isCycle (List.nodup_append.2 ⟨hn, List.nodup_reverse.2 hnd,
      fun t ht t' ht' => hdisj t ht t' (List.mem_reverse.1 ht')⟩)
  · simp only [hz, if_true, Bool.not_false] at hmid hj ⊢
    have h := hmid.append hj
    exact h.isCycle (List.nodup_append.2 ⟨hn, hnd, hdisj⟩)

end BandFrame

end FoamCat
