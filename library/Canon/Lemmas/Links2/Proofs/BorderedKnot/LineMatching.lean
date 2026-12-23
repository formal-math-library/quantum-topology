/-
The matching of the points of a line by the strands above it.
-/
import Canon.Lemmas.BorderedKnot.Invariance.WordPairing
import Canon.Lemmas.Diagram.BottomWords
import Canon.Lemmas.Kontsevich.Combinatorial.LevelRows
import Canon.Published2.OneManifold

/-!
# The matching of the points of a line

The proofs about bordered knot algebras number the points of a line of a sliced diagram from `1`.
The strands above the line match its points, and the proofs compute this matching from the top down,
one piece after the other.  The result is the official one-manifold underlying the part of the
diagram above the line.

## Main results

* `isMatched_append_iff`: the matching below one more piece.
* `isMatched_pairingBelow_iff`: the matching below a word of pieces.
* `isMatched_take_iff`: the matchings on all lines of a marked sliced diagram.
-/

open Diagram Diagram.Sliced Relation Sum

namespace Published2.Links.BorderedKnot

open OneManifold _root_.BorderedKnot

variable {v : List (List Elementary)} {m i r a b : ℕ} {f : ℕ → ℕ}

/-- A strand that comes in at the bottom leaves a diagram without points at the top at one point of
the bottom. -/
private theorem existsUnique_isMatched (hv : IsSliced v m 0) (ha : a < m) :
    ∃ b < m, ∀ c, IsMatched v (inl a) (inl c) ↔ c = b := by
  have hx : (v.length, true, a).2.2 < lineLength v 0 (v.length, true, a).1 :=
    ha.trans_eq (lineLength_length hv).symm
  obtain ⟨⟨j, c, b⟩, h, hy⟩ := exists_reflTransGen_passes hv (x := (v.length, true, a)) le_rfl hx
    fun z ⟨j, s, e, hs, _, h⟩ => by
      have := (List.getElem?_eq_some_iff.1 hs).1
      simp only [Prod.mk.injEq] at h
      rw [← h.2] at h
      simp at h
      omega
  have hb := (reflTransGen_turn hv hx h).1
  cases c
  · obtain rfl : j = v.length := by simpa using hy
    refine ⟨b, hb.trans_eq (lineLength_length hv), fun c => ⟨fun h' => ?_, fun h' => h' ▸ h⟩⟩
    have hstop : ∀ {b y}, ¬ Passes v (v.length, false, b) y := fun {b y} h =>
      (exists_passes_iff (x := (v.length, false, b)) le_rfl).1 ⟨y, h⟩ rfl
    rcases ReflTransGen.total_of_right_unique (r := Passes v) (fun _ _ _ => passes_unique) h h' with
      h | h <;> rcases h.cases_head with h | ⟨y, hy, -⟩
    exacts [(congrArg (fun x => x.2.2) h).symm, (hstop hy).elim, congrArg (fun x => x.2.2) h,
      (hstop hy).elim]
  · obtain rfl : j = 0 := by simpa using hy
    exact absurd hb (Nat.not_lt_zero b)

/-- The two ends of a strand of a row are different. -/
private theorem simpleThrough_ne : ∀ (s : List Elementary) {x : Bool × ℕ},
    x.2 < simpleEnds s x.1 → simpleThrough s x ≠ x
  | [], _, h => by simp [simpleEnds] at h
  | e :: s, (c, a), h => by
    rw [simpleEnds_cons] at h
    rw [simpleThrough]
    split_ifs with ha
    · cases e <;> simp_all [Elementary.ends, Elementary.through]
      all_goals
        cases c <;> simp at ha
        omega
    · have hs := simpleThrough_ne s (x := (c, a - e.ends c)) (by simp only at h ha ⊢; omega)
      intro h'
      have h1 := congrArg Prod.fst h'
      have h2 := congrArg Prod.snd h'
      simp only at h1 h2 ha
      rw [h1] at h2
      exact hs (Prod.ext h1 (by simp only; omega))

/-- A strand of a diagram without points at the top may be run through backwards, and it does not
come back to the point of the bottom where it came in. -/
private theorem isMatched_symm_and_ne (hv : IsSliced v m 0) (ha : a < m)
    (h : IsMatched v (inl a) (inl b)) : IsMatched v (inl b) (inl a) ∧ a ≠ b := by
  have hx : (v.length, true, a).2.2 < lineLength v 0 (v.length, true, a).1 :=
    ha.trans_eq (lineLength_length hv).symm
  refine ⟨(reflTransGen_turn hv hx h).2, ?_⟩
  rintro rfl
  have hne (x : ℕ × Bool × ℕ) : x ≠ OneManifold.turn x := fun h => by
    simpa [OneManifold.turn] using congrArg (fun x => x.2.1) h
  have key (y) (hy : ReflTransGen (Passes v) (v.length, true, a) y) :
      y.2.2 < lineLength v 0 y.1 ∧ ReflTransGen (Passes v) y (OneManifold.turn y) := by
    induction hy with
    | refl => exact ⟨hx, h⟩
    | @tail y z _ hyz ih =>
      obtain ⟨hz, -⟩ := hyz.turn hv ih.1
      refine ⟨hz, ?_⟩
      rcases ih.2.cases_head with h | ⟨z', hz', h⟩
      · exact (hne y h).elim
      obtain rfl := passes_unique hyz hz'
      rcases h.cases_tail with h | ⟨u, hu, hu'⟩
      · obtain ⟨j, s, e, hs, rfl, rfl⟩ := hyz
        have he : e.2 < simpleEnds s e.1 := by
          have := ih.1
          rwa [simpleEnds_eq_lineLength hv hs]
        have h' := (congrArg Prod.snd h).symm
        exact (simpleThrough_ne s he (by simpa [OneManifold.turn] using h')).elim
      · have h1 := (hu'.turn hv (reflTransGen_turn hv hz hu).1).2
        rw [turn_turn] at h1
        obtain rfl := passes_unique hyz h1
        rwa [turn_turn]
  rcases (key _ h).2.cases_head with h | ⟨y, hy, -⟩
  · exact hne _ h
  · exact (exists_passes_iff (x := (v.length, false, a)) le_rfl).1 ⟨y, hy⟩ rfl

/-- The strands of a row with the piece `e` between `i` and `r` vertical strands. -/
private theorem simpleThrough_row (e : Elementary) (c : Bool) (ha : a < i + e.ends c + r) :
    simpleThrough (List.replicate i .id ++ e :: List.replicate r .id) (c, a) =
      if a < i then (!c, a)
      else if a < i + e.ends c then ((e.through (c, a - i)).1, i + (e.through (c, a - i)).2)
      else (!c, a - e.ends c + e.ends (!c)) := by
  split_ifs with h1 h2
  · exact simpleThrough_replicate_left _ _ _ _ h1
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h1)
    rw [simpleThrough_replicate_right, simpleThrough, if_pos (by simpa using h2)]
    simp
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h2)
    rw [add_assoc, simpleThrough_replicate_right, simpleThrough_cons_replicate _ _ _ _ (by omega)]
    simp only [Prod.mk.injEq, true_and]
    omega

/-- The strands of a row of vertical strands. -/
private theorem simpleThrough_id (c : Bool) (ha : a < i + 1 + r) :
    simpleThrough (List.replicate i .id ++ .id :: List.replicate r .id) (c, a) = (!c, a) := by
  rw [simpleThrough_row .id c ha]
  simp only [Elementary.ends, Elementary.through]
  grind

/-- The strands of a row with a crossing. -/
private theorem simpleThrough_cross {e : Elementary} (he : e = .crossPos ∨ e = .crossNeg) (c : Bool)
    (ha : a < i + 2 + r) :
    simpleThrough (List.replicate i .id ++ e :: List.replicate r .id) (c, a) =
      (!c, Equiv.swap i (i + 1) a) := by
  rcases he with rfl | rfl <;> rw [simpleThrough_row _ c ha] <;>
    simp only [Elementary.ends, Elementary.through, Equiv.swap_apply_def] <;> grind

/-- The strands of a row with a maximum, from below. -/
private theorem simpleThrough_max (ha : a < i + 2 + r) :
    simpleThrough (List.replicate i .id ++ .max :: List.replicate r .id) (false, a) =
      if a = i then (false, i + 1) else if a = i + 1 then (false, i) else
        (true, if a < i then a else a - 2) := by
  rw [simpleThrough_row .max false ha]
  simp only [Elementary.ends, Elementary.through]
  grind

/-- The strands of a row with a maximum, from above. -/
private theorem simpleThrough_max' (ha : a < i + r) :
    simpleThrough (List.replicate i .id ++ .max :: List.replicate r .id) (true, a) =
      (false, if a < i then a else a + 2) := by
  rw [simpleThrough_row .max true (by simpa [Elementary.ends] using ha)]
  simp only [Elementary.ends, Elementary.through]
  grind

/-- The strands of a row with a minimum, from below. -/
private theorem simpleThrough_min (ha : a < i + r) :
    simpleThrough (List.replicate i .id ++ .min :: List.replicate r .id) (false, a) =
      (true, if a < i then a else a + 2) := by
  rw [simpleThrough_row .min false (by simpa [Elementary.ends] using ha)]
  simp only [Elementary.ends, Elementary.through]
  grind

/-- The strands of a row with a minimum, from above. -/
private theorem simpleThrough_min' (ha : a < i + 2 + r) :
    simpleThrough (List.replicate i .id ++ .min :: List.replicate r .id) (true, a) =
      if a = i then (true, i + 1) else if a = i + 1 then (true, i) else
        (false, if a < i then a else a - 2) := by
  rw [simpleThrough_row .min true ha]
  simp only [Elementary.ends, Elementary.through]
  grind

/-- A strand passes through the last row of a diagram. -/
private theorem passes_last (s : List Elementary) (c : Bool) (a : ℕ) :
    Passes (v ++ [s]) (if c then v.length else v.length + 1, !c, a)
      (if (simpleThrough s (c, a)).1 then v.length else v.length + 1, simpleThrough s (c, a)) :=
  ⟨v.length, s, (c, a), by simp, rfl, rfl⟩

/-- The strands of the upper part of a diagram. -/
private theorem reflTransGen_upper {s : List Elementary} (h : IsMatched v (inl a) (inl b)) :
    ReflTransGen (Passes (v ++ [s])) (v.length, true, a) (v.length, false, b) :=
  ReflTransGen.lift id (fun _ _ h => h.append_right [s]) _ _ h

/-- A strand that turns round in the last row. -/
private theorem isMatched_of_false {s : List Elementary}
    (h : simpleThrough s (false, a) = (false, b)) : IsMatched (v ++ [s]) (inl a) (inl b) := by
  have h1 := passes_last (v := v) s false a
  rw [h] at h1
  simpa [IsMatched] using ReflTransGen.single h1

/-- A strand that passes up through the last row, through the upper part of the diagram and down. -/
private theorem isMatched_of_true {s : List Elementary} {a' b' : ℕ}
    (h : simpleThrough s (false, a) = (true, a')) (hv : IsMatched v (inl a') (inl b'))
    (h' : simpleThrough s (true, b') = (false, b)) : IsMatched (v ++ [s]) (inl a) (inl b) := by
  have h1 := passes_last (v := v) s false a
  have h2 := passes_last (v := v) s true b'
  rw [h] at h1
  rw [h'] at h2
  simpa [IsMatched] using (ReflTransGen.head h1 (reflTransGen_upper hv)).tail h2

/-- A strand that turns round at a minimum of the last row between two passages through the upper
part of the diagram. -/
private theorem isMatched_of_min {s : List Elementary} {a' b' a'' b'' : ℕ}
    (h : simpleThrough s (false, a) = (true, a')) (hv : IsMatched v (inl a') (inl b'))
    (hs : simpleThrough s (true, b') = (true, a'')) (hv' : IsMatched v (inl a'') (inl b''))
    (h' : simpleThrough s (true, b'') = (false, b)) : IsMatched (v ++ [s]) (inl a) (inl b) := by
  have h1 := passes_last (v := v) s false a
  have h2 := passes_last (v := v) s true b'
  have h3 := passes_last (v := v) s true b''
  rw [h] at h1
  rw [hs] at h2
  rw [h'] at h3
  simpa [IsMatched] using
    ((ReflTransGen.head h1 (reflTransGen_upper hv)).tail h2).trans
      ((reflTransGen_upper hv').tail h3)

/-- **The matching below one more piece.**  Let `v` be the part of a sliced diagram above a line
with `m` points, and let `f` be the matching of these points by the strands of `v`, in the numbering
of the proofs from `1`.  If the next row has the piece `e` between `i` and `r` vertical strands,
then the matching of the points below this row, computed from `f` in the proofs, is the official
one-manifold underlying the diagram with this row. -/
theorem isMatched_append_iff (hv : IsSliced v m 0)
    (hf : ∀ a < m, ∀ b, IsMatched v (inl a) (inl b) ↔ f (a + 1) = b + 1) (e : Elementary) (u : Bool)
    (hm : i + e.ends true + r = m) (ha : a < i + e.ends false + r) :
    IsMatched (v ++ [List.replicate i .id ++ e :: List.replicate r .id]) (inl a) (inl b) ↔
      Piece.pairingBelow (e, i + 1, u) f (a + 1) = b + 1 := by
  have hs : IsSliced (v ++ [List.replicate i .id ++ e :: List.replicate r .id])
      (i + e.ends false + r) 0 := by
    refine isSliced_append_singleton hv ?_ _ ?_ <;>
      simp only [simpleEnds_replicate_append, simpleEnds_cons, simpleEnds_replicate] <;> omega
  suffices h : ∃ c, IsMatched (v ++ [List.replicate i .id ++ e :: List.replicate r .id]) (inl a)
      (inl c) ∧ Piece.pairingBelow (e, i + 1, u) f (a + 1) = c + 1 by
    obtain ⟨c, h, h'⟩ := h
    obtain ⟨d, -, hd⟩ := existsUnique_isMatched hs ha
    rw [hd, h', (hd c).1 h]
    omega
  have hval (a : ℕ) (ha : a < m) : ∃ b < m, IsMatched v (inl a) (inl b) ∧ f (a + 1) = b + 1 := by
    obtain ⟨b, hb, h⟩ := existsUnique_isMatched hv ha
    exact ⟨b, hb, (h b).2 rfl, (hf a ha b).1 ((h b).2 rfl)⟩
  cases e
  case id =>
    simp only [Elementary.ends] at hm ha
    obtain ⟨b, hb, h, hfb⟩ := hval a (by omega)
    exact ⟨b, isMatched_of_true (simpleThrough_id false ha) h (simpleThrough_id true (by omega)),
      hfb⟩
  case crossPos | crossNeg =>
    simp only [Elementary.ends] at hm ha
    have hlt : Equiv.swap i (i + 1) a < m := by
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    have hsucc (a : ℕ) : Equiv.swap (i + 1) (i + 1 + 1) (a + 1) = Equiv.swap i (i + 1) a + 1 := by
      simp only [Equiv.swap_apply_def]
      split_ifs <;> omega
    obtain ⟨b, hb, h, hfb⟩ := hval _ hlt
    refine ⟨Equiv.swap i (i + 1) b, isMatched_of_true (simpleThrough_cross (by simp) false ha) h
      (simpleThrough_cross (by simp) true (by omega)), ?_⟩
    rw [Piece.pairingBelow, crossingPairing, hsucc, hfb, hsucc]
  case max =>
    simp only [Elementary.ends] at hm ha
    rw [Piece.pairingBelow, maximumPairing]
    have h1 := simpleThrough_max ha
    by_cases hi : a = i
    · exact ⟨i + 1, isMatched_of_false (by rw [h1, if_pos hi]), by simp [hi]⟩
    by_cases hi' : a = i + 1
    · exact ⟨i, isMatched_of_false (by rw [h1, if_neg hi, if_pos hi']), by simp [hi']⟩
    rw [if_neg hi, if_neg hi'] at h1
    obtain ⟨b, hb, h, hfb⟩ := hval (if a < i then a else a - 2) (by split_ifs <;> omega)
    refine ⟨if b < i then b else b + 2, isMatched_of_true h1 h (simpleThrough_max' (by omega)), ?_⟩
    have hd : dropEnds (i + 1) (a + 1) = (if a < i then a else a - 2) + 1 := by
      rw [dropEnds]
      split_ifs <;> omega
    rw [if_neg (by omega), if_neg (by omega), hd, hfb, shiftUp]
    split_ifs <;> omega
  case min =>
    simp only [Elementary.ends] at hm ha
    rw [Piece.pairingBelow, minimumPairing]
    have hup : shiftUp (i + 1) (a + 1) = (if a < i then a else a + 2) + 1 := by
      rw [shiftUp]
      split_ifs <;> omega
    have hdown {b : ℕ} (hb : b ≠ i) (hb' : b ≠ i + 1) :
        dropEnds (i + 1) (b + 1) = (if b < i then b else b - 2) + 1 := by
      rw [dropEnds]
      split_ifs <;> omega
    have h1 := simpleThrough_min ha
    obtain ⟨b, hb, h, hfb⟩ := hval (if a < i then a else a + 2) (by split_ifs <;> omega)
    have hab := isMatched_symm_and_ne hv (by split_ifs <;> omega) h
    have huniq {a b c : ℕ} (ha : a < m) (h : IsMatched v (inl a) (inl b))
        (h' : IsMatched v (inl a) (inl c)) : b = c := by
      obtain ⟨d, -, hd⟩ := existsUnique_isMatched hv ha
      rw [(hd b).1 h, (hd c).1 h']
    have h2 := simpleThrough_min' (i := i) (r := r) (a := b) (by omega)
    rw [hup, hfb]
    by_cases hi : b = i
    · subst hi
      obtain ⟨b', hb', h', hfb'⟩ := hval (b + 1) (by omega)
      have hab' := isMatched_symm_and_ne hv (by omega) h'
      have hne : b' ≠ b := by
        rintro rfl
        have := huniq hb hab.1 hab'.1
        split_ifs at this <;> omega
      refine ⟨if b' < b then b' else b' - 2,
        isMatched_of_min h1 h (by rw [h2, if_pos rfl]) h' ?_, ?_⟩
      · rw [simpleThrough_min' (by omega), if_neg hne, if_neg hab'.2.symm]
      · rw [if_pos rfl, hfb', hdown hne hab'.2.symm]
    by_cases hi' : b = i + 1
    · subst hi'
      obtain ⟨b', hb', h', hfb'⟩ := hval i (by omega)
      have hab' := isMatched_symm_and_ne hv (by omega) h'
      have hne : b' ≠ i + 1 := by
        rintro rfl
        have := huniq hb hab.1 hab'.1
        split_ifs at this <;> omega
      refine ⟨if b' < i then b' else b' - 2,
        isMatched_of_min h1 h (by rw [h2, if_neg hi, if_pos rfl]) h' ?_, ?_⟩
      · rw [simpleThrough_min' (by omega), if_neg hab'.2.symm, if_neg hne]
      · rw [if_neg (by omega), if_pos rfl, hfb', hdown hab'.2.symm hne]
    refine ⟨if b < i then b else b - 2,
      isMatched_of_true h1 h (by rw [h2, if_neg hi, if_neg hi']), ?_⟩
    rw [if_neg (by omega), if_neg (by omega), hdown hi hi']

/-- The lower part of a sliced diagram is sliced. -/
private theorem isSliced_of_append {w : List (List Elementary)} {n : ℕ} :
    ∀ {v : List (List Elementary)} {t : ℕ}, IsSliced (v ++ w) n t → IsSliced v m t → IsSliced w n m
  | [], t, h, h' => by
    obtain rfl : m = t := h'
    exact h
  | _ :: _, _, h, h' => isSliced_of_append h.2 h'.2

/-- **The matching below a word of pieces.**  Let `v` be the part of a sliced diagram above a line
with `m` points, and let `f` be the matching of these points by the strands of `v`.  For a word `w`
of pieces, with the rows `u` in which these pieces stand between vertical strands, the matching `f`
is carried in the proofs to a matching of the points below the rows.  It is the official
one-manifold underlying the diagram with these rows. -/
theorem isMatched_pairingBelow_iff (hv : IsSliced v m 0)
    (hf : ∀ a < m, ∀ b, IsMatched v (inl a) (inl b) ↔ f (a + 1) = b + 1) {w : List Piece}
    {u : List (List Elementary)}
    (hw : List.Forall₂ (fun x s => ∃ i r, x.2.1 = i + 1 ∧
      s = List.replicate i .id ++ x.1 :: List.replicate r .id) w u) {n : ℕ}
    (hu : IsSliced (v ++ u) n 0) (ha : a < n) :
    IsMatched (v ++ u) (inl a) (inl b) ↔ pairingBelow w f (a + 1) = b + 1 := by
  induction hw generalizing v m f with
  | nil =>
    rw [List.append_nil] at hu ⊢
    obtain rfl : n = m := (lineLength_length hu).symm.trans (lineLength_length hv)
    exact hf a ha b
  | @cons x s w u hx hw ih =>
    obtain ⟨i, r, hi, rfl⟩ := hx
    obtain ⟨e, c, d⟩ := x
    obtain rfl : c = i + 1 := hi
    have h := (isSliced_of_append hu hv).1
    simp only [simpleEnds_replicate_append, simpleEnds_cons, simpleEnds_replicate] at h
    rw [List.append_cons] at hu ⊢
    exact ih (isSliced_append_singleton hv (by
      simp only [simpleEnds_replicate_append, simpleEnds_cons, simpleEnds_replicate, h]) _ rfl)
      (fun a ha b => isMatched_append_iff hv hf e d (by omega) (by
        simpa only [simpleEnds_replicate_append, simpleEnds_cons, simpleEnds_replicate, add_assoc]
          using ha)) hu

/-- The part of a sliced diagram above a line is sliced. -/
private theorem isSliced_take : ∀ {w : List (List Elementary)} {n t j : ℕ}, IsSliced w n t →
    j < w.length → IsSliced (w.take j) (simpleEnds (layer w j) true) t
  | _ :: _, _, _, 0, h, _ => h.1
  | _ :: _, _, _, _ + 1, h, hj => ⟨h.1, isSliced_take h.2 (Nat.lt_of_succ_lt_succ hj)⟩

/-- The pieces read off from rows with one crossing, maximum or minimum each. -/
private theorem forall₂_pieceOfRow : ∀ {u : List (List Elementary)} {o : List (List Bool)},
    (∀ s ∈ u, s.countP (fun e => e ≠ Elementary.id) = 1) → u.length ≤ o.length →
      List.Forall₂ (fun x s => ∃ i r, x.2.1 = i + 1 ∧
        s = List.replicate i .id ++ x.1 :: List.replicate r .id)
          ((u.zip o).map fun r => pieceOfRow r.1 r.2) u
  | [], _, _, _ => by simp
  | s :: u, [], _, h => by simp at h
  | s :: u, l :: o, hu, h => by
    obtain ⟨r, -, hr⟩ := StateSum.exists_eq_replicate (hu s List.mem_cons_self)
    rw [List.zip_cons_cons, List.map_cons]
    refine .cons ⟨StateSum.turnAt s, r, pieceIndex_eq_turnAt s, ?_⟩
      (forall₂_pieceOfRow (fun s hs => hu s (List.mem_cons_of_mem _ hs)) (by simpa using h))
    exact hr.trans (by rw [pieceOfRow, pieceKind_eq_turnPiece])

/-- **The matchings on the lines of a marked sliced diagram.**  The strands above the line `j` of a
marked sliced diagram match its points.  The matching computed in the proofs from the first `j`
pieces of the diagram is the official one-manifold underlying the part of the diagram above the
line. -/
theorem isMatched_take_iff (D : MarkedSlicedDiagram) {j : ℕ} (hj : j < D.word.length) (f : ℕ → ℕ)
    (ha : a < simpleEnds (layer D.word j) true) :
    IsMatched (D.word.take j) (inl a) (inl b) ↔
      pairingBelow (D.pieces.take j) f (a + 1) = b + 1 := by
  have hlen : D.dir.length = D.word.length + 1 := length_eq_of_isOrientation D.oriented
  have h : D.word.dropLast.take j = D.word.take j := by
    rw [List.dropLast_eq_take, List.take_take, min_eq_left (by omega)]
  have hp := List.forall₂_take j (forall₂_pieceOfRow (u := D.word.dropLast) (o := D.dir.tail)
    (fun s hs => D.closed.2 s (List.mem_of_mem_dropLast hs)) (by simp [hlen]))
  rw [h] at hp
  exact isMatched_pairingBelow_iff (v := []) rfl (fun a ha => absurd ha (Nat.not_lt_zero a)) hp
    (isSliced_take D.closed.1 hj) ha

end Published2.Links.BorderedKnot
