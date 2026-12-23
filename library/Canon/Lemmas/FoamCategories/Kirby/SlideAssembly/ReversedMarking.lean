/-
The ways of a band sum read in the reversed diagrams.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ReversedFrame

/-!
# The marking of a band sum in the reversed diagrams

The band read in the diagrams with the component slid over run the other way gives a marking of
the band sum.  Its ways are those of the band sum but for that component, whose way runs
backwards and starts at the other end of the column across the band above the mark.

## Main results

* `FoamCat.flatMap_reverse_pieces`: pieces read backwards.
* `FoamCat.BandFrame.lanePieces_reverse`: the lift of the way of the component read backwards.
* `FoamCat.BandFrame.pushedWay_reverse`: **the ways**.
-/

open BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- **Pieces read backwards**: when the bridge of each is the one before it, read backwards. -/
theorem flatMap_reverse_pieces {α β : Type*} {A Br Br' : α → List β} : ∀ {q : List α} {a b : α},
    List.IsChain (fun s t => Br' t = (Br s).reverse) q → q.head? = some a →
    q.getLast? = some b →
      (Br b).reverse ++ q.reverse.flatMap (fun s => (A s).reverse ++ Br' s) =
        (q.flatMap fun s => A s ++ Br s).reverse ++ Br' a
  | [], _, _, _, h, _ => by simp at h
  | [x], a, b, _, ha, hb => by
    obtain rfl : x = a := by simpa using ha
    obtain rfl : x = b := by simpa using hb
    simp
  | x :: y :: q, a, b, h, ha, hb => by
    obtain rfl : x = a := by simpa using ha
    obtain ⟨h₁, h₂⟩ := List.isChain_cons_cons.1 h
    have ih := flatMap_reverse_pieces (A := A) h₂ rfl (b := b) (by simpa using hb)
    rw [List.reverse_cons, List.flatMap_append, ← List.append_assoc, ih]
    simp [h₁, List.append_assoc]

variable {r : ℕ} {u v : List Bool} {i : Fin r} {J : Option (Fin r)} {side flip : Bool}
  {T T' : FramedTangle r u v} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)}
  {z w : TangleStrand r} {posZ posW placeZ placeY : ℕ}

/-- The columns of the band sum in the reversed diagrams. -/
theorem bandColumn_pushOff_reverse (hJ : J ≠ some i) {P : ℕ × ℕ} {x : TangleStrand r}
    (hx : (levelWord u T.layers j₀)[P.2]? = some x) {a : ℕ}
    (ha : a < (pushOffStrands i J side flip x).length) :
    bandColumn (pushOffStrands i J (!side) (!flip)) u (T.reverseComponent i).layers j₀ d a P =
      bandColumn (pushOffStrands i J side flip) u T.layers j₀ d
        (if x.1 = some i then (pushOffStrands i J side flip x).length - 1 - a else a) P := by
  simp only [bandColumn, FramedTangle.reverseComponent, levelWord_reverseLayerOn,
    lanePlace_pushOff_reverse hJ hx ha, blockBottom_pushOff_reverse hJ]

/-- A way ends at its mark. -/
theorem TangleMarking.exists_last (M : TangleMarking T) (k : Fin r) :
    ∃ q t σ, M.path k = q ++ [t] ∧ segmentAt T.layers t = some σ ∧ σ.head = M.point k := by
  have hL := M.one_lt_length_path k
  obtain ⟨σ, hσ, -, -, e⟩ := M.exists_pathSegment k (x := (M.path k).length - 1) (by omega)
  refine ⟨(M.path k).take ((M.path k).length - 1), _, σ, ?_, hσ, ?_⟩
  · conv_lhs => rw [← List.take_append_drop ((M.path k).length - 1) (M.path k)]
    rw [List.drop_eq_getElem_cons (show (M.path k).length - 1 < (M.path k).length by omega),
      List.drop_eq_nil_of_le (show (M.path k).length ≤ (M.path k).length - 1 + 1 by omega)]
  · rw [e, show (M.path k).length - 1 + 1 = (M.path k).length by omega, M.pathPoint_length,
      M.pathPoint_zero]

namespace BandFrame

variable (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)

include F

/-- The pieces of the other components stay. -/
theorem lanePiece_reverse_of_ne {k : Fin r} (hk : k ≠ i) {s : ℕ × ℕ} {σ : Segment r}
    (hσ : segmentAt T.layers s = some σ) (hc : σ.strand.1 = some k) :
    lanePiece j₀ d (reversedLanes i (pushOffStrands i J side flip) T.layers path) 0
        (T.reverseComponent i) (pushOffStrands i J (!side) (!flip)) s =
      lanePiece j₀ d path 0 T (pushOffStrands i J side flip) s := by
  have hne : σ.strand.1 ≠ some i := fun e => hk (Option.some_injective _ (hc.symm.trans e))
  have hσ' : segmentAt (T.reverseComponent i).layers s = some σ := by
    simp [FramedTangle.reverseComponent, segmentAt_reverseLayerOn, hσ, reverseSegmentOn, hne]
  simp only [lanePiece, reversedLanes, hσ, if_neg hne]
  congr 1
  simp only [laneBridge, hσ, hσ', Option.elim_some]
  by_cases hj : σ.head.1 = j₀
  · obtain ⟨-, b, hb, -⟩ := endStrand_level T.isPath hσ
    rw [hj] at hb
    rw [bandColumn_pushOff_reverse F.slid_ne hb
      (pushOff_other hne (x := (σ.strand.1, b)) rfl).1, if_neg hne]
  · simp [hj]

variable (M : TangleMarking T) (hi : M.point i = (j₀, posW))


/-- **The lift of the way of the component read backwards**: the same up to the bridge above the
mark, which comes first. -/
theorem lanePieces_reverse {a : ℕ} (ha : a < 2) :
    ∃ Y, (M.path i).flatMap (lanePiece j₀ d path a T (pushOffStrands i J side flip)) =
        Y ++ (M.path i).getLast?.elim []
          (laneBridge T.layers j₀ (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d a)) ∧
      (M.path i).reverse.flatMap (lanePiece j₀ d
          (reversedLanes i (pushOffStrands i J side flip) T.layers path) (1 - a)
          (T.reverseComponent i) (pushOffStrands i J (!side) (!flip))) =
        Y.reverse ++ ((M.path i).getLast?.elim []
          (laneBridge T.layers j₀
            (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d a))).reverse := by
  set Br := laneBridge T.layers j₀ (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d a)
  set Br' := laneBridge (T.reverseComponent i).layers j₀
    (bandColumn (pushOffStrands i J (!side) (!flip)) u (T.reverseComponent i).layers j₀ d (1 - a))
  have hlen : ∀ b, (pushOffStrands i J side flip (some i, b)).length = 2 := fun b => by
    cases b <;> cases side <;> simp [pushOffStrands]
  have hL := M.one_lt_length_path i
  have flip' : ∀ x y (hx : x < (M.path i).length) (hy : y < (M.path i).length),
      M.pathPoint i (x + 1) = M.pathPoint i y →
      Br' (M.path i)[y] = (Br (M.path i)[x]).reverse := by
    intro x y hx hy e
    obtain ⟨σ, hσ, hc, -, eh⟩ := M.exists_pathSegment i hx
    obtain ⟨τ, hτ, hc', et, -⟩ := M.exists_pathSegment i hy
    have hτ' : segmentAt (T.reverseComponent i).layers (M.path i)[y] =
        some (τ.strand.reverse, τ.head, τ.tail) := by
      simp [FramedTangle.reverseComponent, segmentAt_reverseLayerOn, hτ, reverseSegmentOn, hc']
    have eP : τ.tail = σ.head := et.trans (e.symm.trans eh.symm)
    simp only [Br, Br', laneBridge, hσ, hτ', Option.elim_some]
    change (if τ.tail.1 = j₀ then _ else _) = _
    rw [eP]
    by_cases hj : σ.head.1 = j₀
    · simp only [if_pos hj]
      obtain ⟨-, b, hb, e₁⟩ := endStrand_level T.isPath hσ
      obtain ⟨⟨b', hb', e₂⟩, -⟩ := endStrand_level T.isPath hτ
      rw [eP] at hb' e₂
      obtain rfl : b' = b := by simpa [hb, hc, hc'] using hb'.symm
      rw [hj, hc] at hb
      have ecol : bandColumn (pushOffStrands i J (!side) (!flip)) u
          (T.reverseComponent i).layers j₀ d (1 - a) σ.head =
          bandColumn (pushOffStrands i J side flip) u T.layers j₀ d a σ.head := by
        rw [bandColumn_pushOff_reverse F.slid_ne hb (by rw [hlen]; omega), if_pos rfl, hlen,
          show 2 - 1 - (1 - a) = a by omega]
      rw [show Segment.head (τ.strand.reverse, τ.head, σ.head) = σ.head from rfl, ecol]
      rw [hj] at e₁ e₂
      cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at e₁ e₂
      · rw [if_pos (show (M.path i)[y].1 < j₀ by omega),
          if_neg (show ¬ (M.path i)[x].1 < j₀ by omega), List.reverse_reverse]
      · rw [if_neg (show ¬ (M.path i)[y].1 < j₀ by omega),
          if_pos (show (M.path i)[x].1 < j₀ by omega)]
    · simp [hj]
  obtain ⟨q, t, σ, eq, -, -⟩ := M.exists_last i
  have hchain : List.IsChain (fun s t => Br' t = (Br s).reverse) (M.path i) :=
    List.isChain_iff_getElem.2 fun x hx => flip' x (x + 1) (by omega) hx rfl
  have h₀ : Br' (M.path i)[0] = (Br t).reverse := by
    have h := flip' ((M.path i).length - 1) 0 (by omega) (by omega) (by
      rw [show (M.path i).length - 1 + 1 = (M.path i).length by omega, M.pathPoint_length])
    rwa [show (M.path i)[(M.path i).length - 1] = t by simp [eq]] at h
  have hpiece : ∀ s ∈ (M.path i).reverse, lanePiece j₀ d
      (reversedLanes i (pushOffStrands i J side flip) T.layers path) (1 - a)
        (T.reverseComponent i) (pushOffStrands i J (!side) (!flip)) s =
      (path s a).reverse ++ Br' s := by
    intro s hs
    obtain ⟨τ, hτ, hc⟩ := (M.isCircuit i).1.2.2.1 s (List.mem_reverse.1 hs)
    have e : τ.strand = (some i, τ.strand.2) := Prod.ext hc rfl
    simp only [lanePiece, reversedLanes, hτ, if_pos hc, Br']
    rw [e, hlen, show 2 - 1 - (1 - a) = a by omega]
  rw [List.flatMap_congr hpiece]
  have key := flatMap_reverse_pieces (A := fun s => path s a) hchain
    (List.head?_eq_getElem?.trans (List.getElem?_eq_getElem (by omega)))
    (show (M.path i).getLast? = some t by simp [eq])
  refine ⟨q.flatMap (lanePiece j₀ d path a T (pushOffStrands i J side flip)) ++ path t a, ?_, ?_⟩
  · simp [eq, lanePiece, Br, List.append_assoc]
  · rw [h₀] at key
    refine List.append_cancel_left (as := (Br t).reverse) (key.trans ?_)
    simp [eq, Br, List.append_assoc]
    rfl

include hi

/-- **The column above the mark**: the way of the component ends with it, and read backwards it
ends with it turned round. -/
theorem exists_column :
    ∃ Y s t, pushedWay M i J side flip j₀ d path z w i = Y ++ [s, t] ∧
      pushedWay (M.reverseComponent i) i J (!side) (!flip) j₀ d
        (reversedLanes i (pushOffStrands i J side flip) T.layers path) z w.reverse i =
          Y.reverse ++ [t, s] ∧
      let B := blockBottom (pushOffStrands i J side flip) T.layers j₀
      ((s : ℕ × ℕ).1 = B ∧ (t : ℕ × ℕ).1 = B + 1 ∨ s.1 = B + 1 ∧ t.1 = B) := by
  obtain ⟨q, t, σ, eq, hσ, eh⟩ := M.exists_last i
  rw [hi] at eh
  have place : ∀ a < 2, (M.path i).getLast?.elim [] (laneBridge T.layers j₀
      (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d a)) =
      (if t.1 < j₀ then id else List.reverse)
        (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d a (j₀, posW)) := fun a _ => by
    simp [eq, laneBridge, hσ, eh]
    split_ifs <;> rfl
  simp only [pushedWay, originalLane, if_true, TangleMarking.path_reverseComponent,
    if_neg (Ne.symm F.slid_ne), List.append_nil]
  obtain ⟨Y, e, e'⟩ := F.lanePieces_reverse M (a := bif side then 1 else 0)
    (by cases side <;> simp)
  rw [e, show (bif !side then 1 else 0) = 1 - (bif side then 1 else 0) by cases side <;> rfl, e',
    place _ (by cases side <;> simp)]
  have hlane := fun (x : TangleStrand r) (hx : x.1 = some i) =>
    pushOff_original (c := J) (side := side) (flip := flip) hx
  have hlaneY := fun (x : TangleStrand r) (hx : x.1 = some i) =>
    pushOff_push (c := J) (side := side) (flip := flip) hx
  have hw : (levelWord u T.layers j₀)[posW]? = some (some i, w.2) := by
    rw [F.w_at, ← F.w_eq]
  have hy : lanePlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) posW
      (bif side then 1 else 0) ≠ placeY := fun h => by
    have := (lane_inj hlane hlaneY hw hw (h.trans F.placeY_eq.symm)).2.1
    cases side <;> simp at this
  have hz : lanePlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) posW
      (bif side then 1 else 0) ≠ placeZ := fun h => by
    have hzl : (levelWord u T.layers j₀)[posZ]? = some (J, z.2) := by
      rw [F.z_at, ← F.z_eq]
    exact F.slid_ne (lane_inj hlane (fun x hx => pushOff_other (c := J) (side := side)
      (flip := flip) F.slid_ne hx) hw hzl (h.trans F.placeZ_eq.symm)).2.2.symm
  rw [show bandColumn (pushOffStrands i J side flip) u T.layers j₀ d (bif side then 1 else 0)
    (j₀, posW) = [_, _] from if_neg (by
      simp only
      rcases F.places with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega)]
  refine ⟨Y, ?_⟩
  generalize (if _ < d then _ else _) = n
  split_ifs
  · exact ⟨(_, n), (_, n), rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(_, n), (_, n), rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- **The ways in the reversed diagrams**: only the component read backwards differs, by the
column above its mark. -/
theorem pushedWay_reverse (k : Fin r) :
    pushedWay (M.reverseComponent i) i J (!side) (!flip) j₀ d
        (reversedLanes i (pushOffStrands i J side flip) T.layers path) z w.reverse k =
      if k = i then (pushedWay M i J side flip j₀ d path z w k).reverse.rotate 2
      else pushedWay M i J side flip j₀ d path z w k := by
  have hB : blockBottom (pushOffStrands i J (!side) (!flip)) (T.reverseComponent i).layers j₀ =
      blockBottom (pushOffStrands i J side flip) T.layers j₀ :=
    blockBottom_pushOff_reverse F.slid_ne _ _
  obtain ⟨q, t, σ, eq, hσ, eh⟩ := M.exists_last i
  rw [hi] at eh
  have place : ∀ a < 2, (M.path i).getLast?.elim [] (laneBridge T.layers j₀
      (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d a)) =
      (if t.1 < j₀ then id else List.reverse)
        (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d a (j₀, posW)) := fun a _ => by
    simp [eq, laneBridge, hσ, eh]
    split_ifs <;> rfl
  by_cases hk : k = i
  · subst hk
    obtain ⟨Y, s₀, t₀, e, e', -⟩ := F.exists_column M hi
    rw [if_pos rfl, e, e', List.reverse_append]
    simp [List.rotate_cons_succ]
  · rw [if_neg hk]
    have hmain : ((M.reverseComponent i).path k).flatMap (lanePiece j₀ d
          (reversedLanes i (pushOffStrands i J side flip) T.layers path)
          (originalLane i (!side) k) (T.reverseComponent i)
          (pushOffStrands i J (!side) (!flip))) =
        (M.path k).flatMap
          (lanePiece j₀ d path (originalLane i side k) T (pushOffStrands i J side flip)) := by
      rw [TangleMarking.path_reverseComponent, if_neg hk]
      simp only [originalLane, if_neg hk]
      refine List.flatMap_congr fun s hs => ?_
      obtain ⟨τ, hτ, hc⟩ := (M.isCircuit k).1.2.2.1 s hs
      exact F.lanePiece_reverse_of_ne hk hτ hc
    simp only [pushedWay, hmain]
    congr 1
    obtain ⟨Y, e, e'⟩ := F.lanePieces_reverse M (a := bif side then 0 else 1)
      (by cases side <;> simp)
    have hnil : bandColumn (pushOffStrands i J side flip) u T.layers j₀ d (bif side then 0 else 1)
        (j₀, posW) = [] :=
      if_pos (by simp only; rw [F.placeY_eq]; rcases F.places with h | h <;> omega)
    rw [place _ (by cases side <;> simp), hnil] at e e'
    have hmid : ((M.reverseComponent i).path i).flatMap (lanePiece j₀ d
          (reversedLanes i (pushOffStrands i J side flip) T.layers path)
          (bif !side then 0 else 1) (T.reverseComponent i)
          (pushOffStrands i J (!side) (!flip))) =
        ((M.path i).flatMap (lanePiece j₀ d path (bif side then 0 else 1) T
          (pushOffStrands i J side flip))).reverse := by
      rw [TangleMarking.path_reverseComponent, if_pos rfl,
        show (bif !side then 0 else 1) = 1 - (bif side then 0 else 1) by cases side <;> rfl, e', e]
      split_ifs <;> simp
    simp only [bandDetour, hmid, hB]
    rcases w with ⟨cw, _ | _⟩ <;> simp [TangleStrand.reverse]

end BandFrame

end FoamCat

end
