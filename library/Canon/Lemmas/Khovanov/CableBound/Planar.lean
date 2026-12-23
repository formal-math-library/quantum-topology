/-
Planar changes of words in Morse position.
-/
import Canon.Lemmas.Khovanov.CableBound.Drawing

/-!
# Planar changes of words

A change of a part of a word is a move of a bidegree when every cube drawn by a word with the
old part has, in every bidegree, the rank of a cube drawn by the word with the new part in the
moved bidegree.  Two pieces with no common strand commute, a zigzag straightens and a crossing
turns over a maximum or under a minimum; these planar moves keep the crossings.

## Main definitions and results

* `KhovanovB.PlatWord.Moves`: the relation, with `Moves.trans` and `Moves.append`.
* `KhovanovB.PlatWord.Planar`: changes that keep the crossings, with `Planar.moves`.
* `KhovanovB.PlatWord.planar_commute`, `KhovanovB.PlatWord.planar_commute'`: distant pieces.
* `KhovanovB.PlatWord.planar_zigzag_left`, `KhovanovB.PlatWord.planar_zigzag_right`: zigzags.
* `KhovanovB.PlatWord.planar_turn_peak`, `KhovanovB.PlatWord.planar_turn_valley`: a crossing
  turned over a maximum or under a minimum, with inverses.
-/

namespace KhovanovB

namespace PlatWord

/-- Replacing the part `p` by `p'` in any word moves every bidegree by `d`. -/
def Moves (p p' : List Piece) (d : ℤ × ℤ) : Prop :=
  ∀ (w₁ w₂ : List Piece) (n : ℕ) (C : PermCube n), C.Draws (w₁ ++ p ++ w₂) →
    ∃ (n' : ℕ) (C' : PermCube n'), C'.Draws (w₁ ++ p' ++ w₂) ∧
      ∀ i k, C.rank i k = C'.rank (i + d.1) (k + d.2)

theorem Moves.refl (p : List Piece) : Moves p p 0 := fun w₁ w₂ n C h =>
  ⟨n, C, h, fun i k => by simp⟩

theorem Moves.trans {p p' p'' : List Piece} {d d' : ℤ × ℤ} (h : Moves p p' d)
    (h' : Moves p' p'' d') : Moves p p'' (d + d') := fun w₁ w₂ n C hC => by
  obtain ⟨n', C', hC', e⟩ := h w₁ w₂ n C hC
  obtain ⟨n'', C'', hC'', e'⟩ := h' w₁ w₂ n' C' hC'
  exact ⟨n'', C'', hC'', fun i k => by
    rw [e, e', Prod.fst_add, Prod.snd_add, add_assoc, add_assoc]⟩

/-- A move inside a longer part. -/
theorem Moves.append {p p' : List Piece} {d : ℤ × ℤ} (h : Moves p p' d) (u v : List Piece) :
    Moves (u ++ p ++ v) (u ++ p' ++ v) d := fun w₁ w₂ n C hC => by
  obtain ⟨n', C', hC', e⟩ := h (w₁ ++ u) (v ++ w₂) n C (by simpa [List.append_assoc] using hC)
  exact ⟨n', C', by simpa [List.append_assoc] using hC', e⟩

/-- A change of a part that keeps the crossings and the names at its two ends. -/
def Planar (p p' : List Piece) : Prop :=
  ∀ (α : Type) (o : Bool) (l N : List α) (C₀ : Multiset (Quad α)) (k : List α),
    Reads o p l N C₀ k → ∃ N', Reads o p' l N' C₀ k ∧ (∀ x ∈ N, x ∈ l ++ N') ∧
      ∀ (β : Type) (L M : List β) (C₁ : Multiset (Quad β)) (K : List β),
        L.length = l.length → Reads o p' L M C₁ K →
        ∃ N₁ C₂, Reads o p L N₁ C₂ K ∧
          ∀ f : α → β, l.map f = L → N.map f = N₁ → N'.map f = M

/-- A planar change moved to the right is a planar change. -/
theorem Planar.shift {p₀ : Piece} {p p' : List Piece} (h : Planar (p₀ :: p) p') (i : ℕ) :
    Planar ((p₀ :: p).map (Piece.shift i)) (p'.map (Piece.shift i)) := by
  intro α o l N C₀ k hr
  obtain ⟨A, l', hA, rfl⟩ := hr.exists_eq_append
  obtain ⟨k', rfl, hr'⟩ := (reads_shift i hA).1 hr
  obtain ⟨N', hr'', hcov, hback⟩ := h α _ l' N C₀ k' hr'
  refine ⟨N', (reads_shift i hA).2 ⟨k', rfl, hr''⟩, fun x hx => ?_, ?_⟩
  · rcases List.mem_append.1 (hcov x hx) with hx | hx <;> simp [hx]
  · intro β L M C₁ K hl hM
    rw [List.length_append, hA] at hl
    obtain ⟨A₂, L₂, hA₂, rfl⟩ : ∃ A₂ L₂, A₂.length = i ∧ L = A₂ ++ L₂ :=
      ⟨L.take i, L.drop i, by simp [hl], (List.take_append_drop i L).symm⟩
    obtain ⟨K', rfl, hM'⟩ := (reads_shift i hA₂).1 hM
    obtain ⟨N₁, C₂, hN₁, hf⟩ := hback β _ M C₁ K' (by simpa [hA₂] using hl) hM'
    refine ⟨N₁, C₂, (reads_shift i hA₂).2 ⟨K', rfl, hN₁⟩, fun f hfl hfN => hf f ?_ hfN⟩
    rw [List.map_append] at hfl
    exact (List.append_inj hfl (by simp [hA, hA₂])).2

/-- A planar change keeps every bidegree. -/
theorem Planar.moves {p p' : List Piece} (h : Planar p p') : Moves p p' 0 := fun w₁ w₂ n C hC =>
  ⟨n, C, hC.congr p' fun l N C₀ k hr => h C.Pt false l N C₀ k hr, fun i k => by simp⟩

/-- The number of strands that a piece takes from above. -/
def Piece.inSize : Piece → ℕ
  | .cross _ _ => 2
  | .peak _ => 0
  | .valley _ => 2

/-- The number of strands that a piece hands down. -/
def Piece.outSize : Piece → ℕ
  | .cross _ _ => 2
  | .peak _ => 2
  | .valley _ => 0

/-- Whether a piece is in the leftmost place. -/
def Piece.IsLeft : Piece → Prop
  | .cross i _ => i = 0
  | .peak i => i = 0
  | .valley i => i = 0

theorem Piece.bodd_sizes : ∀ p : Piece, p.inSize.bodd = false ∧ p.outSize.bodd = false
  | .cross _ _ => by simp [Piece.inSize, Piece.outSize]
  | .peak _ => by simp [Piece.inSize, Piece.outSize]
  | .valley _ => by simp [Piece.inSize, Piece.outSize]

variable {α : Type*}

/-- A piece in the leftmost place only touches the strands that it takes. -/
theorem Step.split {o : Bool} {P : Piece} (hP : P.IsLeft) {l N : List α}
    {C : Multiset (Quad α)} {k : List α} (h : Step o P l N C k) :
    ∃ A A' B, l = A ++ B ∧ k = A' ++ B ∧ A.length = P.inSize ∧ A'.length = P.outSize ∧
      ∀ B', Step o P (A ++ B') N C (A' ++ B') := by
  cases P <;> cases hP
  · obtain ⟨a, b, c, d, B, rfl, rfl, rfl, rfl⟩ := step_cross_zero.1 h
    exact ⟨[a, b], [c, d], B, rfl, rfl, rfl, rfl, fun B' =>
      step_cross_zero.2 ⟨a, b, c, d, B', rfl, rfl, rfl, rfl⟩⟩
  · obtain ⟨x, rfl, rfl, rfl⟩ := step_peak_zero.1 h
    exact ⟨[], [x, x], l, rfl, rfl, rfl, rfl, fun B' => step_peak_zero.2 ⟨x, rfl, rfl, rfl⟩⟩
  · obtain ⟨x, rfl, rfl, rfl⟩ := step_valley_zero.1 h
    exact ⟨[x, x], [], k, rfl, rfl, rfl, rfl, fun B' => step_valley_zero.2 ⟨x, rfl, rfl, rfl⟩⟩

/-- A piece beyond strands that another takes or hands down. -/
theorem step_shift_of_even {o : Bool} {Q : Piece} {j : ℕ} (hj : j.bodd = false) {A l N : List α}
    {C : Multiset (Quad α)} {k : List α} (hA : A.length = j) :
    Step o (Q.shift j) (A ++ l) N C k ↔ ∃ k', k = A ++ k' ∧ Step o Q l N C k' := by
  have h := reads_shift (α := α) j (o := o) (w := [Q]) (l := l) (N := N) (C := C) (m := k) hA
  simpa [reads_singleton, hj] using h

/-- Distant pieces: the left one may come second. -/
theorem planar_commute {P : Piece} (hP : P.IsLeft) (Q : Piece) :
    Planar [P, Q.shift P.outSize] [Q.shift P.inSize, P] := by
  intro α o l N C₀ k hr
  obtain ⟨N₁, C₁, k₁, N₂, C₂, hp, hq, rfl, rfl⟩ := hr
  rw [reads_singleton] at hq
  obtain ⟨A, A', B, rfl, rfl, hA, hA', hloc⟩ := hp.split hP
  obtain ⟨m', rfl, hq'⟩ := (step_shift_of_even P.bodd_sizes.2 hA').1 hq
  refine ⟨N₂ ++ N₁, ⟨N₂, C₂, A ++ m', N₁, C₁,
    (step_shift_of_even P.bodd_sizes.1 hA).2 ⟨m', rfl, hq'⟩, reads_singleton.2 (hloc m'), rfl,
    add_comm _ _⟩, fun x hx => by simp only [List.mem_append] at hx ⊢; tauto, ?_⟩
  intro β L M D K hl hM
  obtain ⟨M₂, D₂, L₁, M₁, D₁, hQ, hPK, rfl, rfl⟩ := hM
  rw [reads_singleton] at hPK
  rw [List.length_append, hA] at hl
  have hL : (L.take P.inSize).length = P.inSize := by simp [hl]
  rw [← List.take_append_drop P.inSize L] at hQ
  obtain ⟨L', rfl, hQ'⟩ := (step_shift_of_even P.bodd_sizes.1 hL).1 hQ
  obtain ⟨AL, AL', BL, hLe, rfl, hAL, hAL', hlocL⟩ := hPK.split hP
  obtain ⟨rfl, rfl⟩ := List.append_inj hLe (hL.trans hAL.symm)
  refine ⟨M₁ ++ M₂, D₁ + D₂, ⟨M₁, D₁, AL' ++ L.drop P.inSize, M₂, D₂, ?_,
    reads_singleton.2 ((step_shift_of_even P.bodd_sizes.2 hAL').2 ⟨L', rfl, hQ'⟩), rfl, rfl⟩,
    fun f _ hf => ?_⟩
  · have h := hlocL (L.drop P.inSize)
    rwa [List.take_append_drop] at h
  · rw [List.map_append] at hf ⊢
    have e : N₁.length = M₁.length :=
      (hp.lengths (hlocL (L.drop P.inSize)) (by simp [hA, hl])).1
    obtain ⟨rfl, rfl⟩ := List.append_inj hf (by simpa using e)
    rfl

/-- Distant pieces: the left one may come first. -/
theorem planar_commute' {P : Piece} (hP : P.IsLeft) (Q : Piece) :
    Planar [Q.shift P.inSize, P] [P, Q.shift P.outSize] := by
  intro α o l N C₀ k hr
  obtain ⟨N₂, C₂, k₁, N₁, C₁, hq, hp, rfl, rfl⟩ := hr
  rw [reads_singleton] at hp
  have hl' : P.inSize ≤ l.length := hq.le_length
  have hA : (l.take P.inSize).length = P.inSize := by simp [hl']
  rw [← List.take_append_drop P.inSize l] at hq
  obtain ⟨m', rfl, hq'⟩ := (step_shift_of_even P.bodd_sizes.1 hA).1 hq
  obtain ⟨A, A', B, he, rfl, hA2, hA', hloc⟩ := hp.split hP
  obtain ⟨rfl, rfl⟩ := List.append_inj he (hA.trans hA2.symm)
  refine ⟨N₁ ++ N₂, ⟨N₁, C₁, A' ++ l.drop P.inSize, N₂, C₂, ?_,
    reads_singleton.2 ((step_shift_of_even P.bodd_sizes.2 hA').2 ⟨m', rfl, hq'⟩), rfl,
    add_comm _ _⟩, fun x hx => by simp only [List.mem_append] at hx ⊢; tauto, ?_⟩
  · have h := hloc (l.drop P.inSize)
    rwa [List.take_append_drop] at h
  intro β L M D K hl hM
  obtain ⟨M₁, D₁, L₁, M₂, D₂, hPK, hQ, rfl, rfl⟩ := hM
  rw [reads_singleton] at hQ
  obtain ⟨AL, AL', BL, rfl, rfl, hAL, hAL', hlocL⟩ := hPK.split hP
  obtain ⟨L', rfl, hQ'⟩ := (step_shift_of_even P.bodd_sizes.2 hAL').1 hQ
  refine ⟨M₂ ++ M₁, D₂ + D₁, ⟨M₂, D₂, AL ++ L', M₁, D₁,
    (step_shift_of_even P.bodd_sizes.1 hAL).2 ⟨L', rfl, hQ'⟩, reads_singleton.2 (hlocL L'), rfl,
    rfl⟩, fun f _ hf => ?_⟩
  rw [List.map_append] at hf ⊢
  have hd : (l.drop P.inSize).length = BL.length := by
    simp only [List.length_append, hAL] at hl
    simp only [List.length_drop]
    omega
  have e : N₂.length = M₂.length := (hq'.lengths hQ' hd).1
  obtain ⟨rfl, rfl⟩ := List.append_inj hf (by simpa using e)
  rfl

/-- A zigzag to the right straightens. -/
theorem planar_zigzag_right : Planar [.peak 1, .valley 0] [] := by
  intro α o l N C₀ k hr
  simp only [Reads, step_succ o (.peak 0), show Piece.peak 1 = (Piece.peak 0).shift 1 from rfl,
    step_peak_zero, step_valley_zero] at hr
  obtain ⟨_, _, _, _, _, ⟨a, l', m', rfl, rfl, x, rfl, rfl, rfl⟩, ⟨_, _, _, _, _,
    ⟨y, rfl, rfl, h⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ := hr
  simp only [List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨[], ⟨rfl, by simp, rfl⟩, fun z hz => by simp at hz ⊢; exact Or.inl hz, ?_⟩
  rintro β (_ | ⟨b, L⟩) M D K hl ⟨rfl, rfl, rfl⟩
  · simp at hl
  · refine ⟨[b], 0, ?_, fun f _ _ => rfl⟩
    exact ⟨[b], 0, b :: b :: b :: L, [], 0,
      (step_succ o (.peak 0) ..).2 ⟨b, L, b :: b :: L, rfl, rfl, step_peak_zero.2 ⟨b, rfl, rfl,
        rfl⟩⟩, reads_singleton.2 (step_valley_zero.2 ⟨b, rfl, rfl, rfl⟩), rfl, by simp⟩

/-- A zigzag to the left straightens. -/
theorem planar_zigzag_left : Planar [.peak 0, .valley 1] [] := by
  intro α o l N C₀ k hr
  simp only [Reads, step_succ o (.valley 0),
    show Piece.valley 1 = (Piece.valley 0).shift 1 from rfl,
    step_peak_zero, step_valley_zero] at hr
  obtain ⟨_, _, _, _, _, ⟨x, rfl, rfl, rfl⟩, ⟨_, _, _, _, _,
    ⟨a, l', m', h, rfl, y, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ := hr
  simp only [List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨[], ⟨rfl, by simp, rfl⟩, fun z hz => by simp at hz ⊢; exact Or.inl hz, ?_⟩
  rintro β (_ | ⟨b, L⟩) M D K hl ⟨rfl, rfl, rfl⟩
  · simp at hl
  · refine ⟨[b], 0, ?_, fun f _ _ => rfl⟩
    exact ⟨[b], 0, b :: b :: b :: L, [], 0, step_peak_zero.2 ⟨b, rfl, rfl, rfl⟩,
      reads_singleton.2 ((step_succ o (.valley 0) ..).2 ⟨b, b :: b :: L, L, rfl, rfl,
        step_valley_zero.2 ⟨b, rfl, rfl, rfl⟩⟩), rfl, by simp⟩

theorem quadOf_turn (o v : Bool) (a x c d : α) :
    quadOf (!o) (!v) c a d x = quadOf o v a x c d := by
  cases o <;> cases v <;> simp [quadOf, Sym2.eq_swap]

/-- A crossing turns over a maximum. -/
theorem planar_turn_peak (v : Bool) :
    Planar [.peak 1, .cross 0 v] [.peak 0, .cross 1 (!v)] := by
  intro α o l N C₀ k hr
  simp only [Reads, step_succ o (.peak 0), show Piece.peak 1 = (Piece.peak 0).shift 1 from rfl,
    step_peak_zero, step_cross_zero] at hr
  obtain ⟨_, _, _, _, _, ⟨a, l', m', rfl, rfl, x, rfl, rfl, rfl⟩, ⟨_, _, _, _, _,
    ⟨a', b', c, d, B, h, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ := hr
  simp only [List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨[c, d, x], ⟨[c], 0, c :: c :: a :: l', [d, x], _, step_peak_zero.2 ⟨c, rfl, rfl, rfl⟩,
    reads_singleton.2 ((step_succ o (.cross 0 (!v)) ..).2 ⟨c, c :: a :: l', d :: x :: l', rfl, rfl,
      step_cross_zero.2 ⟨c, a, d, x, l', rfl, rfl, rfl, rfl⟩⟩), rfl, ?_⟩,
    fun z hz => by simp at hz ⊢; tauto, ?_⟩
  · rw [quadOf_turn]
    simp
  · rintro β (_ | ⟨a', L⟩) M D K hl hM
    · simp at hl
    · simp only [Reads, step_succ o (.cross 0 (!v)),
        show Piece.cross 1 (!v) = (Piece.cross 0 (!v)).shift 1 from rfl, step_peak_zero,
        step_cross_zero] at hM
      obtain ⟨_, _, _, _, _, ⟨y, rfl, rfl, rfl⟩, ⟨_, _, _, _, _,
        ⟨c', l₂, m₂, h, rfl, p, q, d', x', B, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩,
        rfl, rfl⟩ := hM
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      refine ⟨[x', y, d'], _, ⟨[x'], 0, a' :: x' :: x' :: L, [y, d'], _,
        (step_succ o (.peak 0) ..).2 ⟨a', L, x' :: x' :: L, rfl, rfl,
          step_peak_zero.2 ⟨x', rfl, rfl, rfl⟩⟩,
        reads_singleton.2 (step_cross_zero.2 ⟨a', x', y, d', x' :: L, rfl, rfl, rfl, rfl⟩), rfl,
        rfl⟩, fun f _ hf => ?_⟩
      simp only [List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append,
        List.cons.injEq, and_true] at hf ⊢
      tauto

/-- A crossing turns back over a maximum. -/
theorem planar_turn_peak' (v : Bool) :
    Planar [.peak 0, .cross 1 v] [.peak 1, .cross 0 (!v)] := by
  intro α o l N C₀ k hr
  simp only [Reads, step_succ o (.cross 0 v),
    show Piece.cross 1 v = (Piece.cross 0 v).shift 1 from rfl, step_peak_zero,
    step_cross_zero] at hr
  obtain ⟨_, _, _, _, _, ⟨c, rfl, rfl, rfl⟩, ⟨_, _, _, _, _,
    ⟨c', l₁, m₁, h, rfl, p, a, d, x, B, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩,
    rfl, rfl⟩ := hr
  simp only [List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨[x, c, d], ⟨[x], 0, a :: x :: x :: B, [c, d], _,
    (step_succ o (.peak 0) ..).2 ⟨a, B, x :: x :: B, rfl, rfl,
      step_peak_zero.2 ⟨x, rfl, rfl, rfl⟩⟩,
    reads_singleton.2 (step_cross_zero.2 ⟨a, x, c, d, x :: B, rfl, rfl, rfl, rfl⟩), rfl, ?_⟩,
    fun z hz => by simp at hz ⊢; tauto, ?_⟩
  · rw [show quadOf (!o) v c a d x = quadOf o (!v) a x c d by
      simpa using quadOf_turn o (!v) a x c d]
    simp
  · intro β L M D K hl hM
    simp only [Reads, step_succ o (.peak 0), show Piece.peak 1 = (Piece.peak 0).shift 1 from rfl,
      step_peak_zero, step_cross_zero] at hM
    obtain ⟨_, _, _, _, _, ⟨a', L', m', rfl, rfl, y, rfl, rfl, rfl⟩, ⟨_, _, _, _, _,
      ⟨a'', b', c', d', B', h, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ := hM
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨[c', d', y], _, ⟨[c'], 0, c' :: c' :: a' :: L', [d', y], _,
      step_peak_zero.2 ⟨c', rfl, rfl, rfl⟩,
      reads_singleton.2 ((step_succ o (.cross 0 v) ..).2 ⟨c', c' :: a' :: L', d' :: y :: L', rfl,
        rfl, step_cross_zero.2 ⟨c', a', d', y, L', rfl, rfl, rfl, rfl⟩⟩), rfl, rfl⟩,
      fun f _ hf => ?_⟩
    simp only [List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append,
      List.cons.injEq, and_true] at hf ⊢
    tauto

theorem quadOf_turn_valley (o v : Bool) (a b c z : α) :
    quadOf (!o) (!v) b z a c = quadOf o v a b c z := by
  cases o <;> cases v <;> simp [quadOf, Sym2.eq_swap]

/-- A crossing turns under a minimum. -/
theorem planar_turn_valley (v : Bool) :
    Planar [.cross 0 v, .valley 1] [.cross 1 (!v), .valley 0] := by
  intro α o l N C₀ k hr
  simp only [Reads, step_succ o (.valley 0),
    show Piece.valley 1 = (Piece.valley 0).shift 1 from rfl, step_valley_zero,
    step_cross_zero] at hr
  obtain ⟨_, _, _, _, _, ⟨a, b, c, d, B, rfl, rfl, rfl, rfl⟩, ⟨_, _, _, _, _,
    ⟨c', l₁, m₁, h, rfl, z, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ := hr
  simp only [List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨[a, c], ⟨[a, c], _, a :: a :: c :: m₁, [], _,
    (step_succ o (.cross 0 (!v)) ..).2 ⟨a, b :: d :: m₁, a :: c :: m₁, rfl, rfl,
      step_cross_zero.2 ⟨b, d, a, c, m₁, rfl, rfl, rfl, rfl⟩⟩,
    reads_singleton.2 (step_valley_zero.2 ⟨a, rfl, rfl, rfl⟩), rfl, ?_⟩,
    fun x hx => by simp at hx ⊢; tauto, ?_⟩
  · rw [quadOf_turn_valley]
    simp
  · intro β L M D K hl hM
    simp only [Reads, step_succ o (.cross 0 (!v)),
      show Piece.cross 1 (!v) = (Piece.cross 0 (!v)).shift 1 from rfl, step_valley_zero,
      step_cross_zero] at hM
    obtain ⟨_, _, _, _, _, ⟨a', l', m', rfl, rfl, b', z', p, q, B', rfl, rfl, rfl, rfl⟩,
      ⟨_, _, _, _, _, ⟨y, rfl, rfl, h⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ := hM
    simp only [List.cons.injEq] at h
    obtain ⟨ha, hp, rfl⟩ := h
    subst ha hp
    refine ⟨[q, z'], _, ⟨[q, z'], _, q :: z' :: z' :: B', [], _,
      step_cross_zero.2 ⟨_, b', q, z', z' :: B', rfl, rfl, rfl, rfl⟩,
      reads_singleton.2 ((step_succ o (.valley 0) ..).2 ⟨q, z' :: z' :: B', B', rfl, rfl,
        step_valley_zero.2 ⟨z', rfl, rfl, rfl⟩⟩), rfl, rfl⟩, fun f hfl hf => ?_⟩
    simp only [List.map_cons, List.map_nil, List.append_nil,
      List.cons.injEq, and_true] at hf hfl ⊢
    tauto

/-- A crossing turns back under a minimum. -/
theorem planar_turn_valley' (v : Bool) :
    Planar [.cross 1 v, .valley 0] [.cross 0 (!v), .valley 1] := by
  intro α o l N C₀ k hr
  simp only [Reads, step_succ o (.cross 0 v),
    show Piece.cross 1 v = (Piece.cross 0 v).shift 1 from rfl, step_valley_zero,
    step_cross_zero] at hr
  obtain ⟨_, _, _, _, _, ⟨a, l', m', rfl, rfl, b, z, p, q, B, rfl, rfl, rfl, rfl⟩,
    ⟨_, _, _, _, _, ⟨y, rfl, rfl, h⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ := hr
  simp only [List.cons.injEq] at h
  obtain ⟨ha, hp, rfl⟩ := h
  subst ha hp
  refine ⟨[q, z], ⟨[q, z], _, q :: z :: z :: B, [], _,
    step_cross_zero.2 ⟨_, b, q, z, z :: B, rfl, rfl, rfl, rfl⟩,
    reads_singleton.2 ((step_succ o (.valley 0) ..).2 ⟨q, z :: z :: B, B, rfl, rfl,
      step_valley_zero.2 ⟨z, rfl, rfl, rfl⟩⟩), rfl, ?_⟩,
    fun x hx => by simp at hx ⊢; tauto, ?_⟩
  · rw [show ∀ a, quadOf (!o) v b z a q = quadOf o (!v) a b q z from fun a => by
      simpa using quadOf_turn_valley o (!v) a b q z]
    simp
  · intro β L M D K hl hM
    simp only [Reads, step_succ o (.valley 0),
      show Piece.valley 1 = (Piece.valley 0).shift 1 from rfl, step_valley_zero,
      step_cross_zero] at hM
    obtain ⟨_, _, _, _, _, ⟨a', b', c', d', B', rfl, rfl, rfl, rfl⟩, ⟨_, _, _, _, _,
      ⟨c'', l₁, m₁, h, rfl, z', rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ := hM
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨[a', c'], _, ⟨[a', c'], _, a' :: a' :: c' :: m₁, [], _,
      (step_succ o (.cross 0 v) ..).2 ⟨a', b' :: d' :: m₁, a' :: c' :: m₁, rfl, rfl,
        step_cross_zero.2 ⟨b', d', a', c', m₁, rfl, rfl, rfl, rfl⟩⟩,
      reads_singleton.2 (step_valley_zero.2 ⟨a', rfl, rfl, rfl⟩), rfl, rfl⟩, fun f hfl hf => ?_⟩
    simp only [List.map_cons, List.map_nil, List.append_nil,
      List.cons.injEq, and_true] at hf hfl ⊢
    tauto

end PlatWord

end KhovanovB
