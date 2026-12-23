import Canon.Bridge.Proofs.Hopf.UniversalInvariant

/-!
# The strands of a directed sliced word

A word of rows of elementary pieces, with directions at the points between its rows that go on
along the strands, is read from the bottom up. The pieces of strand below a line are numbered: a
crossing extends two of them, a minimum starts one, a maximum joins two or closes one up. Every
end of a piece of strand is followed to the place where the strand goes on, so at the top the
numbered pieces are the walks along the components.

## Main definitions

* `Published3.Links.DirectedStrands.entrance`: where the directed strand at a point goes on.
* `Published3.Links.DirectedStrands.entrances`: the ends at which strands enter a piece.
* `Published3.Links.DirectedStrands.Threads`: numbered pieces of strand with their open ends.

## Main results

* `Published3.Links.DirectedStrands.Threads.extend`, `Published3.Links.DirectedStrands.Threads.cup`,
  `Published3.Links.DirectedStrands.Threads.join`, `Published3.Links.DirectedStrands.Threads.close`:
  the steps.
* `Published3.Links.DirectedStrands.countP_flatMap_entrances`: the entrances of all pieces pass
  every strand once.
* `Published3.Links.DirectedStrands.orbit_eq_of_isSegment`: a segment that closes up, or ends below
  the word, is the walk along its component.
-/

namespace Published3.Links.DirectedStrands

open Canon Canon.SlicedTangle Canon.SlicedTangle.StrandTrace Diagram Diagram.Sliced

variable {w : List (List Elementary)} {dir : ℕ × ℕ → TangleEnd Unit} {P : Piece}

section Pieces

/-- The end of a piece at which the strand directed by `dir` goes on at a point of a line. -/
def entrance (dir : ℕ × ℕ → TangleEnd Unit) (x : ℕ × ℕ) : ℕ × Bool × ℕ :=
  if (dir x).2 then (x.1 - 1, false, x.2) else (x.1, true, x.2)

/-- The directions at the two ends of a strand of a piece. -/
theorem dir_through (ho : P.Oriented dir) {side : Bool} {loc : ℕ} (hl : loc < P.kind.ends side) :
    (dir (P.pointOf (P.kind.through (side, loc)).1 (P.kind.through (side, loc)).2)).2 =
      if (P.kind.through (side, loc)).1 = side then !(dir (P.pointOf side loc)).2
      else (dir (P.pointOf side loc)).2 := by
  obtain ⟨j, l, e, r⟩ := P
  cases e <;> cases side <;> simp only [Piece.Oriented, Elementary.ends] at ho hl <;>
    interval_cases loc <;> simp [Elementary.through, Piece.pointOf, ho, TangleEnd.flip]

/-- The directed strand that enters a piece leaves it at the other end of its strand: the
segment through the piece. -/
theorem isSegment_through (hP : P.Mem w) (ho : P.Oriented dir) {side : Bool} {loc : ℕ}
    (hl : loc < P.kind.ends side) (hd : (dir (P.pointOf side loc)).2 = !side) :
    IsSegment w (entrance dir (P.pointOf side loc)) [P.endOf side loc]
      (entrance dir
        (P.pointOf (P.kind.through (side, loc)).1 (P.kind.through (side, loc)).2)) := by
  have hleave := dir_through ho hl
  rw [hd] at hleave
  have h₁ : entrance dir (P.pointOf side loc) = P.endOf side loc := by
    unfold entrance
    rw [hd]
    cases side <;> simp [Piece.pointOf, Piece.endOf, Piece.upperPoint, Piece.lowerPoint]
  rw [h₁]
  refine ⟨rfl, hP.row_lt, ?_⟩
  show next w _ = _
  rw [next, hP.exit_endOf hl]
  generalize (P.kind.through (side, loc)).1 = s at hleave ⊢
  generalize (P.kind.through (side, loc)).2 = a at hleave ⊢
  have hleave : (dir (P.pointOf s a)).2 = s := by
    cases s <;> cases side <;> simpa using hleave
  unfold entrance
  rw [hleave]
  cases s <;> simp [Piece.pointOf, Piece.endOf, Piece.upperPoint, Piece.lowerPoint, Sliced.cross]

/-- The ends at which strands enter a piece. -/
def entrances (dir : ℕ × ℕ → TangleEnd Unit) (P : Piece) : List (ℕ × Bool × ℕ) :=
  match P.kind with
  | .id => [if (dir (P.lowerPoint 0)).2 then P.endOf false 0 else P.endOf true 0]
  | .max => [if (dir (P.lowerPoint 0)).2 then P.endOf false 0 else P.endOf false 1]
  | .min => [if (dir (P.upperPoint 0)).2 then P.endOf true 1 else P.endOf true 0]
  | _ => [if (dir (P.lowerPoint 0)).2 then P.endOf false 0 else P.endOf true 1,
      if (dir (P.lowerPoint 1)).2 then P.endOf false 1 else P.endOf true 0]

/-- The entrances of a piece are ends of it. -/
theorem exists_endOf_of_mem_entrances {x : ℕ × Bool × ℕ} (hx : x ∈ entrances dir P) :
    ∃ side loc, loc < P.kind.ends side ∧ x = P.endOf side loc := by
  obtain ⟨j, l, e, r⟩ := P
  cases e <;> simp only [entrances, List.mem_cons, List.not_mem_nil, or_false] at hx
  case id => split_ifs at hx <;> exact ⟨_, 0, by simp [Elementary.ends], hx⟩
  case max => split_ifs at hx <;> exact ⟨_, _, by simp [Elementary.ends], hx⟩
  case min => split_ifs at hx <;> exact ⟨_, _, by simp [Elementary.ends], hx⟩
  all_goals
    rcases hx with hx | hx <;> split_ifs at hx <;> exact ⟨_, _, by simp [Elementary.ends], hx⟩

/-- An end of a piece at which the directions enter it is one of its entrances. -/
theorem endOf_mem_entrances (ho : P.Oriented dir) {side : Bool} {loc : ℕ}
    (hl : loc < P.kind.ends side) (hd : (dir (P.pointOf side loc)).2 = !side) :
    P.endOf side loc ∈ entrances dir P := by
  have h := dir_through ho hl
  rw [hd] at h
  obtain ⟨j, l, e, r⟩ := P
  cases e <;> cases side <;> simp only [Elementary.ends] at hl <;> interval_cases loc <;>
    simp_all [entrances, Elementary.through, Piece.pointOf]

/-- The entrances of a piece pass each of its strands once. -/
theorem countP_entrances (hP : P.Mem w) {side : Bool} {loc : ℕ} (hl : loc < P.kind.ends side) :
    (entrances dir P).countP
      (fun x => decide (x = P.endOf side loc ∨ x = Sliced.exit w (P.endOf side loc))) = 1 := by
  rw [hP.exit_endOf hl]
  clear hP
  obtain ⟨j, l, e, r⟩ := P
  cases e <;> cases side <;> simp only [Elementary.ends] at hl <;> interval_cases loc <;>
    simp only [entrances] <;> split_ifs <;> simp [Elementary.through, Piece.endOf]

end Pieces

section Threads

variable {n : ℕ} {E : List (Fin n × Bool)} {L : List (ℕ × Bool × ℕ)} {σ : Fin n → Strand}

/-- Numbered pieces of strand. The open ends are listed in `E`, each with the flag `true` if the
piece arrives there and `false` if it starts there, and go on at the ends of pieces listed in `L`.
The pieces without open ends have closed up. -/
structure Threads (w : List (List Elementary)) {n : ℕ} (E : List (Fin n × Bool))
    (L : List (ℕ × Bool × ℕ)) (σ : Fin n → Strand) : Prop where
  /-- The open ends are listed once. -/
  nodup : E.Nodup
  /-- A piece with one open end has two. -/
  both : ∀ e ∈ E, (e.1, !e.2) ∈ E
  /-- The places where the open ends go on. -/
  ends : E.map (fun e => (σ e.1).endAt e.2) = L
  /-- Every piece follows the strand. -/
  segs : ∀ i, IsSegment w (σ i).start (σ i).seg (σ i).stop
  /-- The pieces without open ends return to their start. -/
  closed : ∀ i, (i, true) ∉ E → (σ i).seg ≠ [] ∧ (σ i).stop = (σ i).start

/-- All the ends at which the pieces of strand enter the pieces of the word. -/
def total (σ : Fin n → Strand) : Multiset (ℕ × Bool × ℕ) := ∑ i, ((σ i).seg : Multiset _)

/-- The entrances after one piece of strand has been replaced. -/
theorem total_update (σ : Fin n → Strand) (i : Fin n) (s : Strand) :
    total (Function.update σ i s) + (σ i).seg = total σ + s.seg := by
  have h : ∑ j ∈ Finset.univ.erase i,
      ((Function.update σ i s j).seg : Multiset (ℕ × Bool × ℕ)) =
      ∑ j ∈ Finset.univ.erase i, ((σ j).seg : Multiset (ℕ × Bool × ℕ)) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [total, total, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, Function.update_self,
    ← Finset.add_sum_erase Finset.univ (fun j => ((σ j).seg : Multiset (ℕ × Bool × ℕ)))
      (Finset.mem_univ i)]
  abel

/-- The entrances after a piece of strand has been extended. -/
theorem total_extend (σ : Fin n → Strand) (i : Fin n) (d : Bool) (x e : ℕ × Bool × ℕ) :
    total (Function.update σ i ((σ i).extend d x e)) = total σ + {x} := by
  have h := total_update σ i ((σ i).extend d x e)
  have h' : (((σ i).extend d x e).seg : Multiset (ℕ × Bool × ℕ)) = {x} + (σ i).seg := by
    cases d
    · rfl
    · exact (Multiset.coe_add (σ i).seg [x]).symm.trans (add_comm _ _)
  rw [h', ← add_assoc] at h
  exact add_right_cancel h

namespace Threads

/-- Both ends of a piece with one open end are open. -/
theorem mem_of_mem (h : Threads w E L σ) {i : Fin n} {d : Bool} (hi : (i, d) ∈ E) (d' : Bool) :
    (i, d') ∈ E := by
  rcases Bool.eq_or_eq_not d' d with rfl | rfl
  exacts [hi, h.both _ hi]

/-- A piece is extended at one of its ends. -/
theorem extend {A B : List (Fin n × Bool)} {A' B' : List (ℕ × Bool × ℕ)} {i : Fin n} {d : Bool}
    {x y y' : ℕ × Bool × ℕ} (h : Threads w (A ++ (i, d) :: B) (A' ++ y :: B') σ)
    (hlen : A.length = A'.length)
    (hx : if d then IsSegment w y [x] y' else IsSegment w y' [x] y) :
    Threads w (A ++ (i, d) :: B) (A' ++ y' :: B')
      (Function.update σ i ((σ i).extend d x y')) := by
  have hnd := h.nodup
  rw [List.nodup_middle, List.nodup_cons] at hnd
  have hkeep : ∀ e ∈ A ++ B,
      ((Function.update σ i ((σ i).extend d x y')) e.1).endAt e.2 = (σ e.1).endAt e.2 := by
    intro e he
    by_cases hi : e.1 = i
    · have hd : e.2 ≠ d := fun hd => hnd.1 ((Prod.ext hi hd : e = (i, d)) ▸ he)
      rw [hi, Function.update_self, Strand.endAt_extend, if_neg hd]
    · rw [Function.update_of_ne hi]
  have hends := h.ends
  rw [List.map_append, List.map_cons] at hends
  obtain ⟨hA, hB⟩ := List.append_inj hends (by simpa using hlen)
  obtain ⟨hy, hB⟩ := List.cons.inj hB
  refine ⟨h.nodup, h.both, ?_, fun j => ?_, fun j hj => ?_⟩
  · rw [List.map_append, List.map_cons, List.map_congr_left fun e he =>
      hkeep e (List.mem_append_left _ he), List.map_congr_left (l := B) fun e he =>
      hkeep e (List.mem_append_right _ he), hA, hB, Function.update_self, Strand.endAt_extend,
      if_pos rfl]
  · by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      cases d <;>
        simp only [Strand.endAt, if_true, Bool.false_eq_true, if_false] at hy hx <;>
        simp only [Strand.extend, if_true, Bool.false_eq_true, if_false]
      · exact IsSegment.append hx (hy ▸ h.segs j)
      · exact IsSegment.append (h.segs j) (hy ▸ hx)
    · rw [Function.update_of_ne hj]
      exact h.segs j
  · have hji : j ≠ i := fun e => hj (e ▸ h.mem_of_mem (i := i) (d := d) (by simp) true)
    rw [Function.update_of_ne hji]
    exact h.closed j hj

/-- Two neighbouring ends change places. -/
theorem swap {A B : List (Fin n × Bool)} {A' B' : List (ℕ × Bool × ℕ)} {e e' : Fin n × Bool}
    {y y' : ℕ × Bool × ℕ} (h : Threads w (A ++ e :: e' :: B) (A' ++ y :: y' :: B') σ)
    (hlen : A.length = A'.length) :
    Threads w (A ++ e' :: e :: B) (A' ++ y' :: y :: B') σ := by
  have hp : (A ++ e :: e' :: B).Perm (A ++ e' :: e :: B) := (List.Perm.swap e' e B).append_left A
  have hends := h.ends
  rw [List.map_append, List.map_cons, List.map_cons] at hends
  obtain ⟨hA, hB⟩ := List.append_inj hends (by simpa using hlen)
  obtain ⟨hy, hB⟩ := List.cons.inj hB
  obtain ⟨hy', hB⟩ := List.cons.inj hB
  refine ⟨hp.nodup_iff.1 h.nodup, fun x hx => hp.mem_iff.1 (h.both x (hp.mem_iff.2 hx)), ?_,
    h.segs, fun i hi => h.closed i fun hi' => hi (hp.mem_iff.1 hi')⟩
  rw [List.map_append, List.map_cons, List.map_cons, hA, hy, hy', hB]

/-- A minimum starts a piece. -/
theorem cup {A B : List (Fin n × Bool)} {A' B' : List (ℕ × Bool × ℕ)}
    (h : Threads w (A ++ B) (A' ++ B') σ) (hlen : A.length = A'.length) (a : Bool) {s : Strand}
    (hs : IsSegment w s.start s.seg s.stop) :
    Threads w
      (A.map (Prod.map Fin.castSucc id) ++ (Fin.last n, a) :: (Fin.last n, !a) ::
        B.map (Prod.map Fin.castSucc id))
      (A' ++ s.endAt a :: s.endAt (!a) :: B') (Fin.snoc σ s : Fin (n + 1) → Strand) := by
  have hends := h.ends
  rw [List.map_append] at hends
  obtain ⟨hA, hB⟩ := List.append_inj hends (by simpa using hlen)
  have hperm : (A.map (Prod.map Fin.castSucc id) ++ (Fin.last n, a) :: (Fin.last n, !a) ::
      B.map (Prod.map Fin.castSucc id)).Perm
      ((Fin.last n, a) :: (Fin.last n, !a) :: (A ++ B).map (Prod.map Fin.castSucc id)) := by
    rw [List.map_append]
    exact List.perm_middle.trans (List.perm_middle.cons _)
  have hmem : ∀ (i : Fin n) (b : Bool), (i.castSucc, b) ∈ (A ++ B).map (Prod.map Fin.castSucc id) ↔
      (i, b) ∈ A ++ B := fun i b => by
    rw [List.mem_map]
    refine ⟨?_, fun hi => ⟨_, hi, rfl⟩⟩
    rintro ⟨e, he, h'⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h'
    exact (Prod.ext (Fin.castSucc_injective n h₁) h₂ : e = (i, b)) ▸ he
  refine ⟨hperm.nodup_iff.2 ?_, fun e he => hperm.mem_iff.2 ?_, ?_, fun i => ?_, fun i hi => ?_⟩
  · rw [List.nodup_cons, List.nodup_cons, List.mem_cons, List.mem_map, List.mem_map]
    refine ⟨?_, ?_, h.nodup.map ((Fin.castSucc_injective n).prodMap Function.injective_id)⟩
    · rintro (hm | ⟨e, -, he⟩)
      exacts [Bool.not_ne_self a (congrArg Prod.snd hm).symm,
        Fin.castSucc_ne_last e.1 (congrArg Prod.fst he)]
    · rintro ⟨e, -, he⟩
      exact Fin.castSucc_ne_last e.1 (congrArg Prod.fst he)
  · obtain ⟨i, b⟩ := e
    replace he := hperm.mem_iff.1 he
    induction i using Fin.lastCases with
    | last => cases a <;> cases b <;> simp
    | cast i =>
      have : (i, b) ∈ A ++ B := by
        rw [← hmem]
        simpa [Fin.castSucc_ne_last] using he
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((hmem _ _).2 (h.both _ this)))
  · simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def, Prod.map,
      Fin.snoc_castSucc, Fin.snoc_last, id_eq]
    rw [hA, hB]
  · induction i using Fin.lastCases with
    | last => simpa using hs
    | cast i => simpa using h.segs i
  · induction i using Fin.lastCases with
    | last => exact absurd (hperm.mem_iff.2 (by cases a <;> simp)) hi
    | cast i =>
      simpa using h.closed i fun hi' => hi (hperm.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((hmem _ _).2 hi'))))

/-- A maximum on the two ends of one piece closes it up. -/
theorem close {A B : List (Fin n × Bool)} {A' B' : List (ℕ × Bool × ℕ)} {i : Fin n} {a : Bool}
    {x y z : ℕ × Bool × ℕ} (h : Threads w (A ++ (i, a) :: (i, !a) :: B) (A' ++ y :: z :: B') σ)
    (hlen : A.length = A'.length)
    (hx : if a then IsSegment w y [x] z else IsSegment w z [x] y) :
    Threads w (A ++ B) (A' ++ B')
      (Function.update σ i ((σ i).extend true x (σ i).start)) := by
  have hp : (A ++ (i, a) :: (i, !a) :: B).Perm ((i, a) :: (i, !a) :: (A ++ B)) :=
    List.perm_middle.trans (List.perm_middle.cons _)
  have hn := hp.nodup_iff.1 h.nodup
  rw [List.nodup_cons, List.mem_cons, List.nodup_cons] at hn
  have hi : ∀ b, (i, b) ∉ A ++ B := fun b => by
    rcases Bool.eq_or_eq_not b a with rfl | rfl
    exacts [fun hm => hn.1 (.inr hm), hn.2.1]
  have hne : ∀ e ∈ A ++ B, e.1 ≠ i := fun e he e' => hi e.2 (e' ▸ he)
  have hends := h.ends
  rw [List.map_append, List.map_cons, List.map_cons] at hends
  obtain ⟨hA, hB⟩ := List.append_inj hends (by simpa using hlen)
  obtain ⟨hy, hB⟩ := List.cons.inj hB
  obtain ⟨hz, hB⟩ := List.cons.inj hB
  refine ⟨hn.2.2, fun e he => ?_, ?_, fun j => ?_, fun j hj => ?_⟩
  · have := hp.mem_iff.1 (h.both e (hp.mem_iff.2
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))))
    simpa [hne e he] using this
  · rw [List.map_congr_left fun e he => by rw [Function.update_of_ne (hne e he)],
      List.map_append, hA, hB]
  · by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      refine (h.segs j).append ?_
      cases a <;> simp only [Strand.endAt, Bool.not_true, Bool.not_false, if_true,
        Bool.false_eq_true, if_false] at hy hz hx
      · rw [hy, hz]; exact hx
      · rw [hy, hz]; exact hx
    · rw [Function.update_of_ne hj]
      exact h.segs j
  · by_cases hji : j = i
    · subst hji
      simp [Strand.extend]
    · rw [Function.update_of_ne hji]
      exact h.closed j fun hj' => hj (by simpa [hji] using hp.mem_iff.1 hj')

/-- A maximum on two pieces joins them. -/
theorem join {n : ℕ} {σ : Fin (n + 1) → Strand} {A B : List (Fin (n + 1) × Bool)}
    {A' B' : List (ℕ × Bool × ℕ)} {i j : Fin (n + 1)} {a : Bool} {x y z : ℕ × Bool × ℕ}
    (h : Threads w (A ++ (i, a) :: (j, !a) :: B) (A' ++ y :: z :: B') σ)
    (hlen : A.length = A'.length) (hij : i ≠ j)
    (hx : if a then IsSegment w y [x] z else IsSegment w z [x] y) :
    Threads w ((A ++ B).map (Prod.map (absorb i j hij) id)) (A' ++ B')
      (Function.update (σ ∘ j.succAbove) (absorb i j hij i)
        ((σ (Strands.joinFst i j a)).join (σ (Strands.joinSnd i j a)) x)) := by
  have hperm : (A ++ (i, a) :: (j, !a) :: B).Perm ((i, a) :: (j, !a) :: (A ++ B)) :=
    List.perm_middle.trans (List.perm_middle.cons _)
  have hnd := hperm.nodup_iff.1 h.nodup
  rw [List.nodup_cons, List.mem_cons, List.nodup_cons] at hnd
  have hne : ∀ e ∈ A ++ B, e ≠ (i, a) ∧ e ≠ (j, !a) := fun e he =>
    ⟨fun e' => hnd.1 (.inr (e' ▸ he)), fun e' => hnd.2.1 (e' ▸ he)⟩
  have hold : ∀ e ∈ A ++ B, e ∈ A ++ (i, a) :: (j, !a) :: B := fun e he =>
    hperm.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
  have hback : ∀ e ∈ A ++ (i, a) :: (j, !a) :: B, e ≠ (i, a) → e ≠ (j, !a) → e ∈ A ++ B :=
    fun e he h₁ h₂ => by simpa [h₁, h₂] using hperm.mem_iff.1 he
  have hia : (i, !a) ∈ A ++ B :=
    hback _ (h.both (i, a) (by simp)) (by simp) (by simp [hij])
  have hja : (j, a) ∈ A ++ B :=
    hback _ (by simpa using h.both (j, !a) (by simp)) (by simp [hij.symm]) (by simp)
  have hkeep : ∀ e ∈ A ++ B,
      ((Function.update (σ ∘ j.succAbove) (absorb i j hij i)
        ((σ (Strands.joinFst i j a)).join (σ (Strands.joinSnd i j a)) x))
          (absorb i j hij e.1)).endAt e.2 = (σ e.1).endAt e.2 := by
    intro e he
    obtain ⟨h₁, h₂⟩ := hne e he
    obtain ⟨y, d⟩ := e
    by_cases hyi : y = i
    · subst hyi
      have : d = !a := Bool.eq_not_of_ne fun e => h₁ (e ▸ rfl)
      subst this
      cases a <;> simp [Strand.endAt, Strand.join, Strands.joinFst, Strands.joinSnd]
    by_cases hyj : y = j
    · subst hyj
      have : d = a := by
        rcases Bool.eq_or_eq_not d a with e | e
        exacts [e, absurd (e ▸ rfl) h₂]
      subst this
      cases d <;> simp [BeadCalculus.absorb_self, Strand.endAt, Strand.join, Strands.joinFst,
        Strands.joinSnd]
    have : absorb i j hij y ≠ absorb i j hij i := fun e => by
      rcases (BeadCalculus.absorb_eq_iff i j hij y i).1 e with e | ⟨e, -⟩ | ⟨e, -⟩
      exacts [hyi e, hyi e, hyj e]
    simp [Function.update_of_ne this, BeadCalculus.absorb_of_ne i j hij hyj]
  have hends := h.ends
  rw [List.map_append, List.map_cons, List.map_cons] at hends
  obtain ⟨hA, hB⟩ := List.append_inj hends (by simpa using hlen)
  obtain ⟨hy, hB⟩ := List.cons.inj hB
  obtain ⟨hz, hB⟩ := List.cons.inj hB
  have hinj : ∀ e ∈ A ++ B, ∀ e' ∈ A ++ B,
      Prod.map (absorb i j hij) id e = Prod.map (absorb i j hij) id e' → e = e' := by
    rintro ⟨y, d⟩ he ⟨y', d'⟩ he' heq
    obtain ⟨h₁, rfl⟩ := Prod.mk.inj heq
    rcases (BeadCalculus.absorb_eq_iff i j hij y y').1 h₁ with h₁ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Prod.ext h₁ rfl
    · exfalso
      rcases Bool.eq_or_eq_not d a with rfl | rfl
      exacts [(hne _ he).1 rfl, (hne _ he').2 rfl]
    · exfalso
      rcases Bool.eq_or_eq_not d a with rfl | rfl
      exacts [(hne _ he').1 rfl, (hne _ he).2 rfl]
  refine ⟨hnd.2.2.map_on hinj, fun e he => ?_, ?_, fun y => ?_, fun y hy' => ?_⟩
  · obtain ⟨⟨y, d⟩, hm, rfl⟩ := List.mem_map.1 he
    simp only [Prod.map, id_eq]
    by_cases h₁ : (y, !d) = (i, a)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
      exact List.mem_map.2 ⟨(j, !d), hja, Prod.ext (BeadCalculus.absorb_self _ _ hij) rfl⟩
    by_cases h₂ : (y, !d) = (j, !a)
    · obtain rfl := (Prod.mk.inj h₂).1
      exact List.mem_map.2 ⟨(i, !a), hia,
        Prod.ext (BeadCalculus.absorb_self _ _ hij).symm (Prod.mk.inj h₂).2.symm⟩
    exact List.mem_map.2 ⟨_, hback _ (h.both _ (hold _ hm)) h₁ h₂, rfl⟩
  · rw [List.map_map, List.map_congr_left (g := fun e => (σ e.1).endAt e.2) hkeep,
      List.map_append, hA, hB]
  · by_cases hy' : y = absorb i j hij i
    · subst hy'
      rw [Function.update_self]
      cases a <;>
        simp only [Strand.endAt, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true,
          if_false] at hy hz hx <;>
        simp only [Strand.join, Strands.joinFst, Strands.joinSnd, Bool.false_eq_true, if_true,
          if_false]
      · exact (h.segs j).append (hz ▸ IsSegment.append hx (hy ▸ h.segs i))
      · exact (h.segs i).append (hy ▸ IsSegment.append hx (hz ▸ h.segs j))
    · rw [Function.update_of_ne hy']
      exact h.segs _
  · have hyi : y ≠ absorb i j hij i := fun e => hy' (by
      rw [e]
      cases a
      · exact List.mem_map.2 ⟨_, hia, rfl⟩
      · exact List.mem_map.2 ⟨_, hja, by simp [BeadCalculus.absorb_self]⟩)
    rw [Function.update_of_ne hyi]
    refine h.closed _ fun hm => hy' (List.mem_map.2 ⟨_, hback _ hm (fun e => hyi ?_)
      (fun e => Fin.succAbove_ne j y (congrArg Prod.fst e)),
      Prod.ext (BeadCalculus.absorb_succAbove i j hij y) rfl⟩)
    exact (BeadCalculus.absorb_succAbove i j hij y).symm.trans
      (congrArg (absorb i j hij) (congrArg Prod.fst e))

/-- The ends listed along a renumbering of the pieces. -/
theorem cast {n' : ℕ} (e : n' = n) {E' : List (Fin n' × Bool)}
    (hE : E'.map (Prod.map (Fin.cast e) id) = E) (h : Threads w E L σ) :
    Threads w E' L (σ ∘ Fin.cast e) := by
  subst e hE
  simpa using h

end Threads

/-- The entrances after two pieces of strand have been joined. -/
theorem total_join {n : ℕ} (σ : Fin (n + 1) → Strand) {i j : Fin (n + 1)} (hij : i ≠ j) (a : Bool)
    (x : ℕ × Bool × ℕ) :
    total (Function.update (σ ∘ j.succAbove) (absorb i j hij i)
      ((σ (Strands.joinFst i j a)).join (σ (Strands.joinSnd i j a)) x)) = total σ + {x} := by
  have h := total_update (σ ∘ j.succAbove) (absorb i j hij i)
    ((σ (Strands.joinFst i j a)).join (σ (Strands.joinSnd i j a)) x)
  have h₁ : total σ = (σ j).seg + total (σ ∘ j.succAbove) := Fin.sum_univ_succAbove _ j
  have h₂ : (((σ (Strands.joinFst i j a)).join (σ (Strands.joinSnd i j a)) x).seg :
      Multiset (ℕ × Bool × ℕ)) = (σ i).seg + ({x} + (σ j).seg) := by
    cases a
    · refine (Multiset.coe_add _ (x :: (σ i).seg)).symm.trans ?_
      rw [← Multiset.cons_coe, ← Multiset.singleton_add]
      simp only [Strands.joinFst, Bool.false_eq_true, if_false]
      abel
    · exact (Multiset.coe_add _ (x :: (σ j).seg)).symm
  rw [h₂, Function.comp_apply, BeadCalculus.absorb_of_ne i j hij hij] at h
  rw [h₁]
  refine add_right_cancel (b := ((σ i).seg : Multiset (ℕ × Bool × ℕ))) (h.trans ?_)
  abel

/-- The entrances after a minimum. -/
theorem total_snoc (σ : Fin n → Strand) (s : Strand) :
    total (Fin.snoc σ s : Fin (n + 1) → Strand) = total σ + s.seg := by
  simp [total, Fin.sum_univ_castSucc]

/-- The entrances along a renumbering of the pieces. -/
theorem total_cast {n' : ℕ} (e : n' = n) (σ : Fin n → Strand) :
    total (σ ∘ Fin.cast e) = total σ := by
  subst e
  rfl

end Threads

section Walks

/-- The entrances of a piece pass no strand of another piece. -/
private theorem countP_entrances_of_ne {Q : Piece} (hP : P.Mem w) (hQ : Q.Mem w)
    (hne : Q.key ≠ P.key) {side : Bool} {loc : ℕ} (hl : loc < P.kind.ends side) :
    (entrances dir Q).countP
      (fun x => decide (x = P.endOf side loc ∨ x = Sliced.exit w (P.endOf side loc))) = 0 := by
  rw [List.countP_eq_zero]
  intro x hx
  obtain ⟨side', loc', hl', rfl⟩ := exists_endOf_of_mem_entrances hx
  have hend : ∀ s l, l < P.kind.ends s → Q.endOf side' loc' ≠ P.endOf s l := by
    intro s l hl e
    have h₁ : pieceAt w (P.endOf s l) = some (Q.left.length, Q.kind, loc') :=
      e ▸ hQ.pieceAt_endOf hl'
    have h₂ : Q.row = P.row := congrArg (fun z => z.1) e
    rw [hP.pieceAt_endOf hl] at h₁
    simp only [Option.some.injEq, Prod.mk.injEq] at h₁
    exact hne (Prod.ext h₂ h₁.1.symm)
  have hthrough : (P.kind.through (side, loc)).2 < P.kind.ends (P.kind.through (side, loc)).1 := by
    obtain ⟨j, l, e, r⟩ := P
    cases e <;> cases side <;> simp [Elementary.ends, Elementary.through] at hl ⊢
  rw [hP.exit_endOf hl]
  simp only [decide_eq_true_eq, not_or]
  exact ⟨hend _ _ hl, hend _ _ hthrough⟩

/-- The entrances of all pieces of a word pass every strand of a piece once. -/
theorem countP_flatMap_entrances (dir : ℕ × ℕ → TangleEnd Unit) {y : ℕ × Bool × ℕ}
    (hy : IsEnd w y) :
    ((wordPieces 0 w).flatMap (entrances dir)).countP
      (fun x => decide (x = y ∨ x = Sliced.exit w y)) = 1 := by
  obtain ⟨P, side, loc, hP, hl, rfl⟩ := hy.exists_piece_endOf
  have hPw : P ∈ wordPieces 0 w := by simpa using mem_wordPieces_of_getElem? (j := 0) hP
  obtain ⟨l₁, l₂, hl₁₂⟩ := List.append_of_mem hPw
  have hnd := nodup_key_wordPieces w 0
  have hmem : ∀ Q ∈ wordPieces 0 w, Q.Mem w := fun Q hQ => mem_of_mem_wordPieces hQ
  rw [hl₁₂] at hnd hmem ⊢
  rw [List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append] at hnd
  have hzero : ∀ l : List Piece, (∀ Q ∈ l, Q ∈ l₁ ++ l₂) → (l.flatMap (entrances dir)).countP
      (fun x => decide (x = P.endOf side loc ∨ x = Sliced.exit w (P.endOf side loc))) = 0 := by
    intro l hl'
    rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨Q, hQ, hx⟩ := List.mem_flatMap.1 hx
    have hQ' := hl' Q hQ
    refine List.countP_eq_zero.1 (countP_entrances_of_ne (dir := dir) hP (hmem Q ?_) (fun e =>
      hnd.1 (e ▸ List.mem_map_of_mem hQ')) hl) x hx
    simp only [List.mem_append, List.mem_cons] at hQ' ⊢
    exact hQ'.imp_right Or.inr
  rw [List.flatMap_append, List.flatMap_cons, List.countP_append, List.countP_append,
    hzero l₁ fun Q hQ => List.mem_append_left _ hQ, hzero l₂ fun Q hQ => List.mem_append_right _ hQ,
    countP_entrances hP hl]

/-- A segment runs through the iterates of its start. -/
private theorem eq_iterate_of_isSegment {e e' : ℕ × Bool × ℕ} {l : List (ℕ × Bool × ℕ)}
    (h : IsSegment w e l e') :
    l = List.iterate (Sliced.next w) e l.length ∧ (Sliced.next w)^[l.length] e = e' := by
  induction l generalizing e with
  | nil => exact ⟨rfl, h⟩
  | cons x l ih =>
    obtain ⟨rfl, -, h⟩ := h
    obtain ⟨h₁, h₂⟩ := ih h
    exact ⟨congrArg (x :: ·) h₁, h₂⟩

/-- In a word without end points on its upper line, a segment of ends that are all different and
that returns to its start or ends below the word is the walk from its start. -/
theorem orbit_eq_of_isSegment {b : ℕ} (hw : IsSliced w b 0) {e e' : ℕ × Bool × ℕ}
    {l : List (ℕ × Bool × ℕ)} (h : IsSegment w e l e') (hne : l ≠ []) (hnd : l.Nodup)
    (hE : ∀ x ∈ l, IsEnd w x) (he : e' = e ∨ w.length ≤ e'.1) : orbit w e = l := by
  obtain ⟨hl, hlast⟩ := eq_iterate_of_isSegment h
  have hpos : 0 < l.length := List.length_pos_iff.2 hne
  have hget : ∀ i < l.length, (Sliced.next w)^[i] e ∈ l := fun i hi => by
    rw [hl]
    exact List.mem_iterate.2 ⟨i, hi, rfl⟩
  have hinj : ∀ i < l.length, ∀ j < l.length, (Sliced.next w)^[i] e = (Sliced.next w)^[j] e →
      i = j := fun i hi j hj hij => by
    rw [hl, ← List.range_map_iterate] at hnd
    exact List.inj_on_of_nodup_map hnd (List.mem_range.2 hi) (List.mem_range.2 hj) hij
  obtain ⟨L, hL, hmemL⟩ := exists_list_isEnd w
  have hle : l.length ≤ numEnds w := by
    have := (hnd.subperm fun x hx => hmemL x (hE x hx)).length_le
    rwa [hL] at this
  -- the strand leaves the word exactly where it goes on below the word
  have houter : ∀ x ∈ l, (isOuter w (Sliced.exit w x) = true ↔ w.length ≤ (Sliced.next w x).1) := by
    intro x hx
    have hxl := h.lt_length hx
    have hex := (hE x hx).exit
    have h₁ : (Sliced.exit w x).1 = x.1 := rfl
    have htop : (Sliced.exit w x).2.1 = true → 1 ≤ x.1 := fun hs =>
      IsEnd.one_le_of_top hw (r := x.1) (q := (Sliced.exit w x).2.2) (hs ▸ hex)
    unfold isOuter Sliced.next Sliced.cross
    cases hs : (Sliced.exit w x).2.1
    · simp [h₁]
      omega
    · have := htop hs
      simp [h₁]
      omega
  obtain ⟨m, hm, hmpos, heq, hmid, hend⟩ := exists_orbitAux_eq_iterate w e (numEnds w) e
  have hm0 := hmpos (by omega)
  have hm' : m = l.length := by
    rcases Nat.lt_trichotomy m l.length with hlt | h' | hgt
    · exfalso
      have hmm : (Sliced.next w)^[m] e = Sliced.next w ((Sliced.next w)^[m - 1] e) := by
        rw [← Function.iterate_succ_apply' (Sliced.next w), Nat.succ_eq_add_one,
          Nat.sub_add_cancel hm0]
      rcases hend (by omega) with h' | h'
      · have h₁ := (houter _ (hget (m - 1) (by omega))).1 h'
        rw [← hmm] at h₁
        exact absurd (h.lt_length (hget m hlt)) (by omega)
      · exact absurd (hinj m hlt 0 hpos h') (by omega)
    · exact h'
    · exfalso
      obtain ⟨h₁, h₂⟩ := hmid (l.length - 1) (by omega)
      rw [Nat.sub_add_cancel hpos, hlast] at h₂
      have h₃ := (houter _ (hget (l.length - 1) (by omega))).2 (by
        rw [← Function.iterate_succ_apply' (Sliced.next w), Nat.succ_eq_add_one,
          Nat.sub_add_cancel hpos, hlast]
        exact he.resolve_left h₂)
      rw [h₃] at h₁
      exact absurd h₁ (by decide)
  rw [show orbit w e = _ from heq, hm']
  exact hl.symm

end Walks

end Published3.Links.DirectedStrands
