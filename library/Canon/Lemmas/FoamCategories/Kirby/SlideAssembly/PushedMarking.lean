/-
The marking of a band sum whose ways are the pieces of lifted ways.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PushedBand
import Canon.Lemmas.FoamCategories.Kirby.Windows.Turns

/-!
# The marking of a band sum

A marking of a diagram with the component `i` marked at the band, and the slid component there
too if it is closed, gives a marking of the band sum: the way of a component is made of the
pieces over its segments in their order, followed for the slid component by the detour.  At the
start of each piece and at the end of its chain the way stands at the parallel of the point of
the diagram.

## Main definitions

* `FoamCat.BandFrame.pushedMarking`: the marking.
* `FoamCat.lanePieceStart`: where a piece begins in its way.

## Main results

* `FoamCat.exists_siteMarking`: markings at the band exist.
* `FoamCat.BandFrame.take_pushedWay`: the prefixes of a way.
* `FoamCat.BandFrame.pathPoint_lanePieceStart`, `FoamCat.BandFrame.pathPoint_chainEnd`: the points.
-/

open Diagram.Layered

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- The parallel that is a component itself when `i` is doubled. -/
def originalLane (i : Fin r) (side : Bool) (k : Fin r) : ℕ :=
  if k = i then bif side then 1 else 0 else 0

section Frame

variable {T T' : FramedTangle r u v} (M : TangleMarking T) (i : Fin r) (J : Option (Fin r))
  (side flip : Bool) (j₀ d : ℕ) (path : ℕ × ℕ → ℕ → List (ℕ × ℕ)) (z w : TangleStrand r)

/-- The detour of the band, over the way of `i`. -/
def bandDetour : List (ℕ × ℕ) :=
  let B := blockBottom (pushOffStrands i J side flip) T.layers j₀
  let mid := (M.path i).flatMap
    (lanePiece j₀ d path (bif side then 0 else 1) T (pushOffStrands i J side flip))
  [(B, d)] ++ (if w.2 then mid.reverse else mid) ++ [(B + 1, d)]

/-- The way of the component `k` of the band sum. -/
def pushedWay (k : Fin r) : List (ℕ × ℕ) :=
  (M.path k).flatMap
      (lanePiece j₀ d path (originalLane i side k) T (pushOffStrands i J side flip)) ++
    if some k = J then
      if z.2 then bandDetour M i J side flip j₀ d path w
      else (bandDetour M i J side flip j₀ d path w).reverse
    else []

/-- The number of segments of the band sum before the piece number `x` of the way of `k`. -/
def lanePieceStart (k : Fin r) (x : ℕ) : ℕ :=
  (((M.path k).take x).flatMap
    (lanePiece j₀ d path (originalLane i side k) T (pushOffStrands i J side flip))).length

end Frame

/-- The way of a component begins at its mark. -/
theorem TangleMarking.exists_head {T : FramedTangle r u v} (M : TangleMarking T) (k : Fin r) :
    ∃ t τ, (M.path k).head? = some t ∧ segmentAt T.layers t = some τ ∧ τ.tail = M.point k := by
  have h : 0 < (M.path k).length := Nat.lt_of_succ_lt (M.one_lt_length_path k)
  obtain ⟨τ, hτ, -, e, -⟩ := M.exists_pathSegment k h
  exact ⟨_, τ, by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h], hτ,
    e.trans (M.pathPoint_zero k)⟩

/-- **Where a block of a way begins and ends.** -/
theorem TangleMarking.pathPoint_of_run {T : FramedTangle r u v} (M : TangleMarking T) {k : Fin r}
    {A C B : List (ℕ × ℕ)} (e : M.path k = A ++ C ++ B) {c : Option (Fin r)} {X Y : ℕ × ℕ}
    (h : IsSegmentRun T.layers c C X Y) :
    M.pathPoint k A.length = X ∧ M.pathPoint k (A.length + C.length) = Y := by
  constructor
  · obtain ⟨s, q, σ, rfl, hσ, rfl⟩ := h.exists_head
    have hx : A.length < (M.path k).length := by simp [e]
    obtain ⟨σ', hσ', -, e', -⟩ := M.exists_pathSegment k hx
    have hs : (M.path k)[A.length] = s := by simp [e]
    rw [hs] at hσ'
    rw [← e', Option.some_injective _ (hσ.symm.trans hσ')]
  · obtain ⟨s, q, σ, rfl, hσ, rfl⟩ := h.exists_last
    have hx : A.length + q.length < (M.path k).length := by simp [e]
    obtain ⟨σ', hσ', -, -, e'⟩ := M.exists_pathSegment k hx
    have hs : (M.path k)[A.length + q.length] = s := by
      simp [e]
    rw [hs] at hσ'
    rw [List.length_append, List.length_singleton, ← Nat.add_assoc, ← e',
      Option.some_injective _ (hσ.symm.trans hσ')]

/-- **Markings at a band.** -/
theorem exists_siteMarking (T : FramedTangle r u v) {i : Fin r} {J : Option (Fin r)}
    {j₀ posZ posW : ℕ} {z w : TangleStrand r}
    (hw : (levelWord u T.layers j₀)[posW]? = some w) (hwi : w.1 = some i)
    (hz : (levelWord u T.layers j₀)[posZ]? = some z) (hzJ : z.1 = J) (hne : J ≠ some i) :
    ∃ M : TangleMarking T, M.point i = (j₀, posW) ∧
      ∀ k, J = some k → M.point k = (j₀, posZ) := by
  have hchoice : ∀ k : Fin r, ∃ q, IsCircuit T.layers k q ∧
      (k = i → (q.head?.bind (segmentAt T.layers)).elim (0, 0) Segment.tail = (j₀, posW)) ∧
      (J = some k → (q.head?.bind (segmentAt T.layers)).elim (0, 0) Segment.tail = (j₀, posZ)) := by
    intro k
    by_cases hk : k = i
    · subst hk
      obtain ⟨q, t, τ, hq, ht, hτ, e⟩ := exists_circuit_at T hw hwi
      exact ⟨q, hq, fun _ => by simp [ht, hτ, e], fun h => absurd h hne⟩
    by_cases hJ : J = some k
    · obtain ⟨q, t, τ, hq, ht, hτ, e⟩ := exists_circuit_at T hz (hzJ.trans hJ)
      exact ⟨q, hq, fun h => absurd h hk, fun _ => by simp [ht, hτ, e]⟩
    obtain ⟨q, hq⟩ := T.exists_circuit k
    exact ⟨q, hq, fun h => absurd h hk, fun h => absurd h hJ⟩
  choose q hq hi hJ using hchoice
  exact ⟨⟨q, hq⟩, hi i rfl, fun k h => hJ k h⟩

namespace BandFrame

variable {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)} {side flip : Bool}
  {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ k, J = some k → M.point k = (j₀, posZ))
include F hi hJ

/-- The way of a component is a circuit of the band sum. -/
theorem isCircuit_pushedWay (k : Fin r) :
    IsCircuit T'.layers k (pushedWay M i J side flip j₀ d path z w k) := by
  by_cases hk : some k = J
  · obtain ⟨t, τ, ht, hτ, et⟩ := M.exists_head k
    obtain ⟨t', τ', ht', hτ', et'⟩ := M.exists_head i
    have hne : k ≠ i := fun e => F.slid_ne (by rw [← hk, e])
    have h := F.isCircuit_slid hk.symm (M.isCircuit k) (M.isCircuit i) ht hτ
      (et.trans (hJ k hk.symm)) ht' hτ' (et'.trans hi)
    simpa [pushedWay, bandDetour, hk, originalLane, hne] using h
  · have h := F.isCircuit_lanePieces hk (M.isCircuit k)
    simpa [pushedWay, hk, originalLane] using h

/-- **The marking of the band sum.** -/
def pushedMarking : TangleMarking T' :=
  ⟨pushedWay M i J side flip j₀ d path z w, F.isCircuit_pushedWay M hi hJ⟩

/-- The way of a component in the marking. -/
theorem path_pushedMarking (k : Fin r) :
    (F.pushedMarking M hi hJ).path k = pushedWay M i J side flip j₀ d path z w k := rfl

omit F hi hJ in
/-- **The prefixes of a way** up to the pieces. -/
theorem take_pushedWay (k : Fin r) (x : ℕ) :
    (pushedWay M i J side flip j₀ d path z w k).take (lanePieceStart M i J side flip j₀ d path k x) =
      ((M.path k).take x).flatMap
        (lanePiece j₀ d path (originalLane i side k) T (pushOffStrands i J side flip)) := by
  rw [pushedWay]
  conv_lhs => rw [← List.take_append_drop x (M.path k), List.flatMap_append, List.append_assoc]
  exact List.take_left' rfl

/-- The chain of a piece in its way. -/
theorem exists_chain {k : Fin r} {x : ℕ} (hx : x < (M.path k).length) :
    ∃ A C B σ, (F.pushedMarking M hi hJ).path k = A ++ C ++ B ∧
      A.length = lanePieceStart M i J side flip j₀ d path k x ∧
      C = path (M.path k)[x] (originalLane i side k) ∧
      segmentAt T.layers (M.path k)[x] = some σ ∧
      σ.tail = M.pathPoint k x ∧ σ.head = M.pathPoint k (x + 1) ∧
      IsSegmentRun T'.layers (some k) C
        (lanePoint (pushOffStrands i J side flip) u T.layers j₀ 2 (M.path k)[x].1 σ.tail
          (originalLane i side k))
        (lanePoint (pushOffStrands i J side flip) u T.layers j₀ 2 (M.path k)[x].1 σ.head
          (originalLane i side k)) := by
  obtain ⟨σ, hσ, hc, e₁, e₂⟩ := M.exists_pathSegment k hx
  obtain ⟨B, hB⟩ : ∃ B, (F.pushedMarking M hi hJ).path k =
      ((M.path k).take x).flatMap
          (lanePiece j₀ d path (originalLane i side k) T (pushOffStrands i J side flip)) ++
        path (M.path k)[x] (originalLane i side k) ++ B := by
    refine Exists.intro ?_ ?_
    rotate_left
    · rw [path_pushedMarking, pushedWay]
      conv_lhs => rw [← List.take_append_drop x (M.path k), List.drop_eq_getElem_cons hx]
      simp only [List.flatMap_append, List.flatMap_cons, lanePiece, List.append_assoc]
      rfl
  refine ⟨((M.path k).take x).flatMap
      (lanePiece j₀ d path (originalLane i side k) T (pushOffStrands i J side flip)),
    path (M.path k)[x] (originalLane i side k), B, σ, hB, rfl, rfl, hσ, e₁, e₂, ?_⟩
  have hlane : ∀ y : TangleStrand r, y.1 = some k →
        originalLane i side k < (pushOffStrands i J side flip y).length ∧
      (pushOffStrands i J side flip y)[laneIndex (pushOffStrands i J side flip y).length y.2
        (originalLane i side k)]? = some (some k, y.2 != false) := by
    intro y hy
    by_cases h : k = i
    · subst h
      simpa [originalLane] using pushOff_original (c := J) (side := side) (flip := flip) hy
    · simpa [originalLane, h] using
        pushOff_other (i := i) (c := J) (side := side) (flip := flip)
          (fun e => h (Option.some_injective _ e)) hy
  exact F.lanes.joins_path hlane hσ hc

/-- **A piece begins at the parallel of its point.** -/
theorem pathPoint_lanePieceStart {k : Fin r} {x : ℕ} (hx : x < (M.path k).length) :
    (F.pushedMarking M hi hJ).pathPoint k (lanePieceStart M i J side flip j₀ d path k x) =
      lanePoint (pushOffStrands i J side flip) u T.layers j₀ 2 (M.path k)[x].1 (M.pathPoint k x)
        (originalLane i side k) := by
  obtain ⟨A, C, B, σ, e, hA, -, -, eσ, -, hrun⟩ := F.exists_chain M hi hJ hx
  rw [← hA, ← eσ]
  exact ((F.pushedMarking M hi hJ).pathPoint_of_run e hrun).1

/-- **A chain ends at the parallel of the next point.** -/
theorem pathPoint_chainEnd {k : Fin r} {x : ℕ} (hx : x < (M.path k).length) :
    (F.pushedMarking M hi hJ).pathPoint k (lanePieceStart M i J side flip j₀ d path k x +
        (path (M.path k)[x] (originalLane i side k)).length) =
      lanePoint (pushOffStrands i J side flip) u T.layers j₀ 2 (M.path k)[x].1
        (M.pathPoint k (x + 1)) (originalLane i side k) := by
  obtain ⟨A, C, B, σ, e, hA, rfl, -, -, eσ, hrun⟩ := F.exists_chain M hi hJ hx
  rw [← hA, ← eσ]
  exact ((F.pushedMarking M hi hJ).pathPoint_of_run e hrun).2

/-- The mark of a component of the band sum. -/
theorem point_pushedMarking (k : Fin r) :
    (F.pushedMarking M hi hJ).point k =
      lanePoint (pushOffStrands i J side flip) u T.layers j₀ 2
        ((M.path k)[0]'(Nat.lt_of_succ_lt (M.one_lt_length_path k))).1 (M.point k)
        (originalLane i side k) := by
  have h := F.pathPoint_lanePieceStart M hi hJ (Nat.lt_of_succ_lt (M.one_lt_length_path k))
  rw [← M.pathPoint_zero k]
  simpa [lanePieceStart, TangleMarking.pathPoint_zero] using h

end BandFrame

end FoamCat
