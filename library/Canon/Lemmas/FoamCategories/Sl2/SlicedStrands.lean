/-
Rows of vertical strands do not change the code of a sliced link diagram.
-/
import Canon.Lemmas.Diagram.SlicedPlanar
import Canon.Lemmas.FoamCategories.Sl2.SlicedShift
import Canon.Lemmas.FoamCategories.Sl2.SmoothedWord

/-!
# Rows of vertical strands

A row that consists of vertical strands can be put between two rows of a sliced link diagram, or
left out, without changing its code.

## Main results

* `FoamCat.toPD_withStrands`: one row of vertical strands.
* `FoamCat.isSliced_filter`, `FoamCat.toPD_filter`: all of them.
-/

namespace FoamCat

open Diagram Sliced Function

variable {u v : List (List Elementary)} {n k : ℕ} {g x z : ℕ × Bool × ℕ}

/-- An end of a word, after one more row has been put in as the row number `k`. -/
def pastRow (k : ℕ) (g : ℕ × Bool × ℕ) : ℕ × Bool × ℕ := (if g.1 < k then g.1 else g.1 + 1, g.2)

/-- Different ends stay different. -/
theorem pastRow_injective (k : ℕ) : Injective (pastRow k) := fun g g' h => by
  obtain ⟨j, x⟩ := g
  obtain ⟨j', x'⟩ := g'
  simp only [pastRow, Prod.mk.injEq] at h ⊢
  refine ⟨?_, h.2⟩
  have := h.1
  split_ifs at this <;> omega

/-- The new row contains none of the old ends. -/
theorem pastRow_fst_ne (k : ℕ) (g : ℕ × Bool × ℕ) : (pastRow k g).1 ≠ k := by
  simp only [pastRow]
  split_ifs <;> omega

/-- All other rows do. -/
theorem exists_pastRow (h : z.1 ≠ k) : ∃ g, pastRow k g = z := by
  obtain ⟨j, x⟩ := z
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact ⟨(j, x), by simp [pastRow, h]⟩
  · refine ⟨(j - 1, x), ?_⟩
    simp only at h
    simp only [pastRow, Prod.mk.injEq, and_true]
    split_ifs <;> omega

/-- The word with a row of `n` vertical strands between `u` and `v`. -/
abbrev withStrands (u v : List (List Elementary)) (n : ℕ) : List (List Elementary) :=
  u ++ List.replicate n .id :: v

/-- The old rows. -/
theorem layer_pastRow : layer (withStrands u v n) (pastRow u.length g).1 = layer (u ++ v) g.1 := by
  simp only [layer, pastRow, withStrands, List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      show g.1 + 1 - u.length = g.1 - u.length + 1 by omega, List.getElem?_cons_succ]

/-- The new row. -/
theorem layer_strands : layer (withStrands u v n) u.length = List.replicate n .id := by
  simp [layer, withStrands]

/-- The ends of vertical strands. -/
theorem simpleEnds_strands (n : ℕ) (b : Bool) :
    simpleEnds (List.replicate n Elementary.id) b = n := by
  simp [simpleEnds, show Elementary.id.ends b = 1 from rfl]

/-- Vertical strands join the ends with equal numbers. -/
theorem simpleThrough_strands : ∀ (n a : ℕ) (b : Bool), a < n →
    simpleThrough (List.replicate n Elementary.id) (b, a) = (!b, a)
  | n + 1, 0, b, _ => by
    simp [List.replicate_succ, simpleThrough, show Elementary.id.ends b = 1 from rfl,
      Elementary.through]
  | n + 1, a + 1, b, h => by
    have ih := simpleThrough_strands n a b (by omega)
    simp [List.replicate_succ, simpleThrough, show ∀ b, Elementary.id.ends b = 1 from fun _ => rfl,
      ih]

/-- The pieces of a row of vertical strands. -/
theorem simplePiece_strands : ∀ (n : ℕ) (x : Bool × ℕ) (p : ℕ × Elementary × ℕ),
    simplePiece (List.replicate n Elementary.id) x = some p → p.2.1 = .id
  | 0, x, p, h => by simp [simplePiece] at h
  | n + 1, x, p, h => by
    rw [List.replicate_succ, simplePiece] at h
    split_ifs at h
    · rw [← Option.some.inj h]
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
      exact simplePiece_strands n _ q hq

/-- The old ends are ends. -/
theorem isEnd_pastRow : IsEnd (withStrands u v n) (pastRow u.length g) ↔ IsEnd (u ++ v) g := by
  rw [IsEnd, layer_pastRow]
  rfl

/-- The pieces at the old ends. -/
theorem pieceAt_pastRow :
    pieceAt (withStrands u v n) (pastRow u.length g) = pieceAt (u ++ v) g := by
  rw [pieceAt, layer_pastRow]
  rfl

/-- The strands of the old pieces. -/
theorem exit_pastRow :
    exit (withStrands u v n) (pastRow u.length g) = pastRow u.length (exit (u ++ v) g) := by
  rw [exit, layer_pastRow]
  rfl

/-- The old crossings. -/
theorem isCrossEnd_pastRow :
    isCrossEnd (withStrands u v n) (pastRow u.length g) = isCrossEnd (u ++ v) g := by
  rw [isCrossEnd, pieceAt_pastRow, isCrossEnd]

/-- There is no crossing in the new row. -/
theorem isCrossEnd_strands (h : z.1 = u.length) : isCrossEnd (withStrands u v n) z = false := by
  rw [isCrossEnd, pieceAt, h, layer_strands]
  cases hp : simplePiece (List.replicate n Elementary.id) z.2 with
  | none => rfl
  | some p =>
    have := simplePiece_strands n _ p hp
    obtain ⟨i, e, a⟩ := p
    obtain rfl : e = .id := this
    rfl

/-- Across the new row a strand goes straight on. -/
theorem cross_pastRow (hW : IsSliced (withStrands u v n) 0 0) (hV : IsSliced (u ++ v) 0 0)
    (hx : IsEnd (u ++ v) x) :
    cross (pastRow u.length x) = pastRow u.length (cross x) ∨
      (cross (pastRow u.length x)).1 = u.length ∧
        next (withStrands u v n) (cross (pastRow u.length x)) = pastRow u.length (cross x) := by
  have hend := (isEnd_pastRow (n := n).2 hx).cross hW
  have hout := hx.isOuter hV
  have key : (cross (pastRow u.length x)).1 = u.length →
      next (withStrands u v n) (cross (pastRow u.length x)) =
        cross ((cross (pastRow u.length x)).1, !(cross (pastRow u.length x)).2.1,
          (cross (pastRow u.length x)).2.2) := fun h => by
    rw [IsEnd, h, layer_strands, simpleEnds_strands] at hend
    rw [next, exit, h, layer_strands]
    rw [show (cross (pastRow u.length x)).2 = ((cross (pastRow u.length x)).2.1,
      (cross (pastRow u.length x)).2.2) from rfl, simpleThrough_strands _ _ _ hend]
  by_cases h : (cross (pastRow u.length x)).1 = u.length
  · refine Or.inr ⟨h, (key h).trans ?_⟩
    obtain ⟨j, b, a⟩ := x
    cases b
    · simp only [cross, pastRow, Bool.false_eq_true, if_false, Bool.not_true] at h ⊢
      simp only [Prod.mk.injEq, and_true]
      split_ifs at h ⊢ <;> omega
    · simp only [isOuter, if_true, decide_eq_false_iff_not] at hout
      simp only [cross, pastRow, if_true, Bool.not_false] at h ⊢
      simp only [Prod.mk.injEq, and_true]
      split_ifs at h ⊢ <;> omega
  · refine Or.inl ?_
    obtain ⟨j, b, a⟩ := x
    cases b
    · simp only [cross, pastRow, Bool.false_eq_true, if_false] at h ⊢
      simp only [Prod.mk.injEq, and_true]
      split_ifs at h ⊢ <;> omega
    · simp only [isOuter, if_true, decide_eq_false_iff_not] at hout
      simp only [cross, pastRow, if_true] at h ⊢
      simp only [Prod.mk.injEq, and_true]
      split_ifs at h ⊢ <;> omega

/-- A strand is followed as before, apart from steps through the new row. -/
theorem next_pastRow (hW : IsSliced (withStrands u v n) 0 0) (hV : IsSliced (u ++ v) 0 0)
    (hg : IsEnd (u ++ v) g) :
    next (withStrands u v n) (pastRow u.length g) = pastRow u.length (next (u ++ v) g) ∨
      (next (withStrands u v n) (pastRow u.length g)).1 = u.length ∧
        next (withStrands u v n) (next (withStrands u v n) (pastRow u.length g)) =
          pastRow u.length (next (u ++ v) g) := by
  rw [next, exit_pastRow]
  exact cross_pastRow hW hV hg.exit

/-- The ends of certain pieces, none of them vertical strands. -/
theorem filter_allEnds_strands (F : Option (ℕ × Elementary × ℕ) → Bool)
    (hF : ∀ p q, F (some (p, .id, q)) = false) : ∀ u : List (List Elementary),
    (allEnds (withStrands u v n)).filter (fun g => F (pieceAt (withStrands u v n) g)) =
      ((allEnds (u ++ v)).filter fun g => F (pieceAt (u ++ v) g)).map (pastRow u.length)
  | [] => by
    have h0 : ∀ g ∈ allEnds [List.replicate n Elementary.id],
        ¬ F (pieceAt (List.replicate n .id :: v) g) = true := fun g hg => by
      have hj := lt_length_of_lt_simpleEnds (mem_allEnds_iff_isEnd.1 hg)
      obtain ⟨s₁, e, s₂, loc, hrow, hloc, ha⟩ := (mem_allEnds_iff_isEnd.1 hg).exists_piece
      obtain ⟨j, b, a⟩ := g
      obtain rfl : j = 0 := by simpa using hj
      obtain rfl : e = .id := List.eq_of_mem_replicate (n := n) (by
        rw [Option.some.inj hrow]; simp)
      simp only at ha hrow
      rw [ha, pieceAt_eq (List.replicate n .id :: v) 0 s₁ s₂ .id hrow b loc hloc, hF]
      simp
    rw [withStrands, List.nil_append, List.nil_append, allEnds_cons, List.filter_append,
      List.filter_eq_nil_iff.2 h0, List.nil_append, List.filter_map]
    simp only [Function.comp_def, pieceAt_bump]
    rfl
  | r :: u => by
    have ih := filter_allEnds_strands F hF u
    have h0 : ∀ (w : List (List Elementary)), ∀ g ∈ allEnds [r],
        F (pieceAt (r :: w) g) = F (pieceAt [r] g) ∧ g.1 = 0 := fun w g hg => by
      have hj := lt_length_of_lt_simpleEnds (mem_allEnds_iff_isEnd.1 hg)
      obtain ⟨j, b, a⟩ := g
      obtain rfl : j = 0 := by simpa using hj
      exact ⟨rfl, rfl⟩
    have e : ∀ w : List (List Elementary),
        (allEnds (r :: w)).filter (fun g => F (pieceAt (r :: w) g)) =
          (allEnds [r]).filter (fun g => F (pieceAt [r] g)) ++
            ((allEnds w).filter fun g => F (pieceAt w g)).map bump := fun w => by
      rw [allEnds_cons, List.filter_append, List.filter_congr fun g hg => (h0 w g hg).1,
        List.filter_map]
      simp only [Function.comp_def, pieceAt_bump]
    have e₁ := e (withStrands u v n)
    rw [ih] at e₁
    refine e₁.trans ?_
    rw [List.cons_append, e (u ++ v), List.map_append, List.map_map, List.map_map]
    congr 1
    · conv_lhs => rw [← List.map_id (List.filter _ _)]
      refine List.map_congr_left fun g hg => ?_
      have := (h0 [] g (List.mem_of_mem_filter hg)).2
      obtain ⟨j, x⟩ := g
      obtain rfl : j = 0 := this
      simp [pastRow]
    · refine List.map_congr_left fun g _ => ?_
      simp only [Function.comp_apply, bump, pastRow, List.length_cons, Prod.mk.injEq, and_true,
        Nat.add_lt_add_iff_right]
      split_ifs <;> rfl

/-- The ends of the crossings. -/
theorem dartEnds_strands :
    dartEnds (withStrands u v n) = (dartEnds (u ++ v)).map (pastRow u.length) :=
  filter_allEnds_strands (fun p => match p with
    | some (_, e, _) => e.isCross
    | none => false) (fun _ _ => rfl) u

/-- What lies on the component of an end. -/
theorem mem_orbit_iff {w : List (List Elementary)} (hw : IsSliced w 0 0) (hg : IsEnd w g) :
    z ∈ orbit w g ↔ ∃ i, (next w)^[i] g = z := by
  obtain ⟨m, horb, hm⟩ := exists_orbit_eq_iterate hw hg
  rw [horb, List.mem_iterate]
  exact ⟨fun ⟨i, _, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ =>
    ⟨i % (m + 1), Nat.mod_lt _ (Nat.succ_pos m), by rw [hm.iterate_mod_apply, h]⟩⟩

/-- The components. -/
theorem mem_orbit_pastRow (hW : IsSliced (withStrands u v n) 0 0) (hV : IsSliced (u ++ v) 0 0)
    (hg : IsEnd (u ++ v) g) :
    pastRow u.length z ∈ orbit (withStrands u v n) (pastRow u.length g) ↔ z ∈ orbit (u ++ v) g := by
  rw [mem_orbit_iff hW (isEnd_pastRow.2 hg), mem_orbit_iff hV hg]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Nat.strong_induction_on generalizing g with
    | _ i ih =>
      obtain _ | i := i
      · exact ⟨0, pastRow_injective _ hi⟩
      rw [iterate_succ_apply] at hi
      rcases next_pastRow hW hV hg with h | ⟨h, h'⟩
      · rw [h] at hi
        obtain ⟨k, hk⟩ := ih i (by omega) (hg.next hV) hi
        exact ⟨k + 1, by rw [iterate_succ_apply, hk]⟩
      · obtain _ | i := i
        · rw [iterate_zero, id] at hi
          exact absurd (hi ▸ h) (pastRow_fst_ne _ _)
        rw [iterate_succ_apply, h'] at hi
        obtain ⟨k, hk⟩ := ih i (by omega) (hg.next hV) hi
        exact ⟨k + 1, by rw [iterate_succ_apply, hk]⟩
  · rintro ⟨i, rfl⟩
    induction i generalizing g with
    | zero => exact ⟨0, rfl⟩
    | succ i ih =>
      obtain ⟨k, hk⟩ := ih (hg.next hV)
      rw [iterate_succ_apply, ← hk]
      rcases next_pastRow hW hV hg with h | ⟨-, h'⟩
      · exact ⟨k + 1, by rw [iterate_succ_apply, h]⟩
      · exact ⟨k + 1 + 1, by rw [iterate_succ_apply, iterate_succ_apply, h']⟩

/-- The first crossing along a strand. -/
theorem firstCross_pastRow (hW : IsSliced (withStrands u v n) 0 0) (hV : IsSliced (u ++ v) 0 0)
    (hg : IsEnd (u ++ v) g) (h : FirstCross (u ++ v) g z) :
    FirstCross (withStrands u v n) (pastRow u.length g) (pastRow u.length z) := by
  obtain ⟨k, hlt, hk, rfl⟩ := h
  induction k generalizing g with
  | zero => exact firstCross_self (isCrossEnd_pastRow.trans hk)
  | succ k ih =>
    have h0 : isCrossEnd (withStrands u v n) (pastRow u.length g) = false :=
      isCrossEnd_pastRow.trans (hlt 0 (Nat.succ_pos k))
    have ih' := ih (hg.next hV) (fun i hi => by
      rw [← iterate_succ_apply]
      exact hlt (i + 1) (by omega)) (by rwa [iterate_succ_apply] at hk)
    rw [iterate_succ_apply, ← firstCross_next_iff h0]
    rcases next_pastRow hW hV hg with h | ⟨h, h'⟩
    · rwa [h]
    · rwa [← firstCross_next_iff (isCrossEnd_strands h), h']

/-- The place of an entry does not change under an injective map. -/
theorem idxOf_map {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f : α → β}
    (hf : Injective f) (x : α) : ∀ l : List α, (l.map f).idxOf (f x) = l.idxOf x
  | [] => rfl
  | y :: l => by
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, idxOf_map hf x l,
      show (f y == f x) = (y == x) from Bool.eq_iff_iff.2 (by simp [hf.eq_iff])]

/-- The arcs between the crossings. -/
theorem edgeIdx_strands (hW : IsSliced (withStrands u v n) 0 0) (hV : IsSliced (u ++ v) 0 0)
    {d : ℕ} (hd : d < (dartEnds (u ++ v)).length) :
    edgeIdx (withStrands u v n) d = edgeIdx (u ++ v) d := by
  have hdW : d < (dartEnds (withStrands u v n)).length := by
    rwa [dartEnds_strands, List.length_map]
  have hx := mem_dartEnds_iff.1 (List.getElem_mem hd)
  have hget : (dartEnds (withStrands u v n))[d] = pastRow u.length (dartEnds (u ++ v))[d] := by
    simp [dartEnds_strands]
  have h1 := firstCross_walk hV hx.1 hx.2
  have h2 := firstCross_walk hW (isEnd_pastRow.2 hx.1) (isCrossEnd_pastRow.trans hx.2)
  have h3 := firstCross_pastRow hW hV (hx.1.cross hV) h1
  have h4 : FirstCross (withStrands u v n) (cross (pastRow u.length (dartEnds (u ++ v))[d]))
      (pastRow u.length (walk (u ++ v) (allEnds (u ++ v)) (cross (dartEnds (u ++ v))[d]))) := by
    rcases cross_pastRow hW hV hx.1 with h | ⟨h, h'⟩
    · rwa [h]
    · rwa [← firstCross_next_iff (isCrossEnd_strands h), h']
  simp only [edgeIdx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd,
    List.getElem?_eq_getElem hdW, Option.getD_some, hget, h2.unique h4]
  rw [dartEnds_strands, idxOf_map (pastRow_injective _)]

/-- The components. -/
theorem onOrbit_pastRow (hW : IsSliced (withStrands u v n) 0 0) (hV : IsSliced (u ++ v) 0 0)
    (hg : IsEnd (u ++ v) g) :
    onOrbit (withStrands u v n) (pastRow u.length g) (pastRow u.length z) =
      onOrbit (u ++ v) g z := by
  simp only [onOrbit]
  congr 1
  · exact decide_eq_decide.2 (mem_orbit_pastRow hW hV hg)
  · exact decide_eq_decide.2 (mem_orbit_pastRow hW hV hg (z := (z.1, false, z.2.2 + 1)))

/-- One end on each component. -/
theorem leaders_strands (hW : IsSliced (withStrands u v n) 0 0) (hV : IsSliced (u ++ v) 0 0) :
    leaders (withStrands u v n) = (leaders (u ++ v)).map (pastRow u.length) ∧
      ∀ g ∈ leaders (u ++ v), IsEnd (u ++ v) g := by
  have key : ∀ gs acc : List (ℕ × Bool × ℕ), (∀ g ∈ gs ++ acc, IsEnd (u ++ v) g) →
      leadersAux (withStrands u v n) (gs.map (pastRow u.length)) (acc.map (pastRow u.length)) =
        (leadersAux (u ++ v) gs acc).map (pastRow u.length) ∧
          ∀ g ∈ leadersAux (u ++ v) gs acc, IsEnd (u ++ v) g := by
    intro gs
    induction gs with
    | nil => exact fun acc h => ⟨rfl, by simpa [leadersAux] using h⟩
    | cons g gs ih =>
      intro acc h
      have hany : (acc.map (pastRow u.length)).any
          (fun g' => onOrbit (withStrands u v n) g' (pastRow u.length g)) =
          acc.any fun g' => onOrbit (u ++ v) g' g := by
        rw [List.any_map, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        exact exists_congr fun g' => and_congr_right fun hg' => by
          rw [Function.comp_apply, onOrbit_pastRow hW hV (h g' (by simp [hg']))]
      rw [List.map_cons, leadersAux, hany, leadersAux]
      by_cases hc : (acc.any fun g' => onOrbit (u ++ v) g' g) = true
      · rw [if_pos hc, if_pos hc]
        exact ih acc fun x hx => h x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
      · rw [if_neg hc, if_neg hc]
        have := ih (acc ++ [g]) fun x hx => h x (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)
        simpa using this
  have hmax : (allEnds (withStrands u v n)).filter (isMaxEnd (withStrands u v n)) =
      ((allEnds (u ++ v)).filter (isMaxEnd (u ++ v))).map (pastRow u.length) :=
    filter_allEnds_strands (fun p => match p with
      | some (_, Elementary.max, 0) => true
      | _ => false) (fun _ _ => rfl) u
  rw [leaders, hmax]
  exact key _ [] fun g hg => mem_allEnds_iff_isEnd.1 (List.mem_of_mem_filter (by simpa using hg))

/-- The number of components without crossings. -/
theorem length_freeLeaders_strands (hW : IsSliced (withStrands u v n) 0 0)
    (hV : IsSliced (u ++ v) 0 0) :
    (freeLeaders (withStrands u v n)).length = (freeLeaders (u ++ v)).length := by
  obtain ⟨hl, hend⟩ := leaders_strands hW hV
  rw [freeLeaders, hl, List.filter_map, List.length_map, freeLeaders,
    List.filter_congr fun g hg => ?_]
  rw [Function.comp_apply, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h z hz
    rw [← isCrossEnd_pastRow (n := n)]
    exact h _ ((mem_orbit_pastRow hW hV (hend g hg)).2 hz)
  · intro h z hz
    by_cases hk : z.1 = u.length
    · rw [isCrossEnd_strands hk]
      rfl
    · obtain ⟨z, rfl⟩ := exists_pastRow hk
      rw [isCrossEnd_pastRow]
      exact h z ((mem_orbit_pastRow hW hV (hend g hg)).1 hz)

/-- Codes with the same crossings, arcs, over strands and components without crossings. -/
theorem eq_of_pd_data {D D' : PD} (h : D.numCrossings = D'.numCrossings)
    (he : ∀ d : D.Dart, D'.edge (Fin.cast h d.1, d.2) = (Fin.cast h (D.edge d).1, (D.edge d).2))
    (ho : ∀ d : D.Dart, D'.isOver (Fin.cast h d.1, d.2) = D.isOver d) (hl : D.loops = D'.loops) :
    D = D' := by
  obtain ⟨n, edge, _, _, isOver, _, loops⟩ := D
  obtain ⟨n', edge', _, _, isOver', _, loops'⟩ := D'
  obtain rfl : n = n' := h
  obtain rfl : edge = edge' := funext fun d => (he d).symm
  obtain rfl : isOver = isOver' := funext fun d => (ho d).symm
  obtain rfl : loops = loops' := hl
  rfl

/-- Without the new row the rows still fit together. -/
theorem isSliced_of_withStrands {b t : ℕ} :
    ∀ {u : List (List Elementary)}, IsSliced (withStrands u v n) b t → IsSliced (u ++ v) b t := by
  intro u
  induction u generalizing t with
  | nil =>
    rintro ⟨h, h'⟩
    rw [simpleEnds_strands] at h h'
    exact h ▸ h'
  | cons r u ih => exact fun h => ⟨h.1, ih h.2⟩

/-- Without rows of vertical strands the rows still fit together. -/
theorem isSliced_filter {w : List (List Elementary)} {b t : ℕ} (hw : IsSliced w b t) :
    IsSliced (w.filter fun r => r.any (· ≠ .id)) b t := by
  induction w generalizing t with
  | nil => exact hw
  | cons r w ih =>
    rw [List.filter_cons]
    split_ifs with hr
    · exact ⟨hw.1, ih hw.2⟩
    · obtain ⟨n, rfl⟩ : ∃ n, r = List.replicate n .id :=
        ⟨r.length, List.eq_replicate_iff.2 ⟨rfl, by simpa using hr⟩⟩
      exact ih (isSliced_of_withStrands (u := []) hw)

/-- **A row of vertical strands** can be put into a sliced link diagram without changing its
code. -/
theorem toPD_withStrands (hW : IsSliced (withStrands u v n) 0 0) (hV : IsSliced (u ++ v) 0 0) :
    toPD (withStrands u v n) = toPD (u ++ v) := by
  have hlen : (dartEnds (withStrands u v n)).length = (dartEnds (u ++ v)).length := by
    rw [dartEnds_strands, List.length_map]
  have hN : (dartEnds (withStrands u v n)).length / 4 = (dartEnds (u ++ v)).length / 4 := by
    rw [hlen]
  rw [toPD_eq_wordPD hW, toPD_eq_wordPD hV]
  refine eq_of_pd_data hN (fun d => ?_) (fun d => ?_) (length_freeLeaders_strands hW hV)
  all_goals
    obtain ⟨c, i⟩ := d
    have hc : c.val < (dartEnds (u ++ v)).length / 4 := hN ▸ c.isLt
  · have hi := ZMod.val_lt i
    have key := edgeIdx_strands hW hV (d := 4 * c.val + i.val) (by omega)
    exact Prod.ext (Fin.ext ((congrArg (fun x => x / 4 % ((dartEnds (u ++ v)).length / 4))
      key.symm).trans (by rw [← hN]; rfl))) (congrArg (fun x : ℕ => (x : ZMod 4)) key.symm)
  · dsimp only [wordPD, PD.overOfOdd, Fin.val_cast]
    have hd : 4 * c.val < (dartEnds (u ++ v)).length := by omega
    have hn : isNegEnd (withStrands u v n)
        ((dartEnds (withStrands u v n)).getD (4 * c.val) (0, false, 0)) =
          isNegEnd (u ++ v) ((dartEnds (u ++ v)).getD (4 * c.val) (0, false, 0)) := by
      simp only [List.getD_eq_getElem?_getD, dartEnds_strands, List.getElem?_map,
        List.getElem?_eq_getElem hd, Option.map_some, Option.getD_some]
      rw [isNegEnd, pieceAt_pastRow, isNegEnd]
    rw [hn]

/-- **Rows of vertical strands** can be left out of a sliced link diagram without changing its
code. -/
theorem toPD_filter {w : List (List Elementary)} (hw : IsSliced w 0 0) :
    toPD (w.filter fun r => r.any (· ≠ .id)) = toPD w := by
  suffices H : ∀ v u : List (List Elementary), IsSliced (u ++ v) 0 0 →
      toPD (u ++ v.filter fun r => r.any (· ≠ .id)) = toPD (u ++ v) from H w [] hw
  intro v
  induction v with
  | nil => exact fun u h => rfl
  | cons r v ih =>
    intro u h
    rw [List.filter_cons]
    split_ifs with hr
    · simpa using ih (u ++ [r]) (by simpa using h)
    · obtain ⟨n, rfl⟩ : ∃ n, r = List.replicate n .id :=
        ⟨r.length, List.eq_replicate_iff.2 ⟨rfl, by simpa using hr⟩⟩
      have hV := isSliced_of_withStrands h
      exact (ih u hV).trans (toPD_withStrands h hV).symm

end FoamCat
