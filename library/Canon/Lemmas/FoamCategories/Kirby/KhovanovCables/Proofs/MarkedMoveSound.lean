/-
Moves of marked words keep the marked crossings and the points at their corners.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.MarkedMove
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TurnbackDots

/-!
# Marked moves keep the marked crossings

Words that are related by a move of marked words have homotopy equivalent complexes, up to a shift,
by maps that keep the smoothings of the marked crossings and the points at their corners.

## Main definitions

* `FoamCat.MarkedWord.marks`, `FoamCat.markSpot`: the spots at the marked crossings.

## Main results

* `FoamCat.MarkedMove.exists_spotEquiv`: moves of marked words.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open PlanarPiece

variable {k : Type} [CommRing k] {n a b b' c : ℕ}

/-- What is kept at a crossing: its smoothing, or the point at one of its four corners, below or
above and on the left or on the right. -/
abbrev Corner : Type := Option (Bool × Bool)

/-- The spots at the piece number `m.1` at the place `m.2`. -/
def Corner.spot (m : ℕ × ℕ) : Corner → WordSpot
  | none => .inl m.1
  | some (e, e') => .inr (m.1 + e.toNat, m.2 + e'.toNat)

theorem Corner.spot_up (m : ℕ × ℕ) (l : ℕ) : ∀ c : Corner, c.spot (m.1 + l, m.2) = (c.spot m).up l
  | none => rfl
  | some (_, _) => congrArg (fun l => Sum.inr (l, _)) (Nat.add_right_comm _ _ _)

/-- The marked pieces of a word, each by its number and its place. -/
def MarkedWord.marks : MarkedWord → List (ℕ × ℕ)
  | [] => []
  | (p, m) :: W => (if m then [(0, p.place)] else []) ++ (marks W).map (Prod.map (· + 1) id)

variable (k) in
/-- The spots at the crossings in the list `M` of pieces of a word; none if the list ends before. -/
def markSpot (n : ℕ) (w : List PlanarPiece) (M : List (ℕ × ℕ)) (j : ℕ × Corner) :
    Spot (wordComplex k n w) :=
  M[j.1]?.elim (.inl fun _ _ => false) fun m => wordSpot k n w (j.2.spot m)

theorem IsRimPair.shift {X : TangleKom k (n + b)} {X' : TangleKom k (n + b')} {s : Spot X}
    {s' : Spot X'} (H : IsRimPair X X' s s') (h q : ℤ) :
    IsRimPair (X.shift h q) (X'.shift h q) (s.shift h q) (s'.shift h q) := by
  cases H with
  | bottom y =>
    exact (congrArg₂ (IsRimPair _ _) (congrArg Sum.inr (bottomDot_shift X y h q))
      (congrArg Sum.inr (bottomDot_shift X' y h q))).mpr (.bottom y)
  | top y =>
    exact (congrArg₂ (IsRimPair _ _) (congrArg Sum.inr (topDot_shift X y h q))
      (congrArg Sum.inr (topDot_shift X' y h q))).mpr (.top y)
  | state v => exact .state fun i => v (i - h)

/-- Equivalent complexes, with no spots. -/
theorem IsShiftEquiv.spotEquiv {d : ℤ} {X : TangleKom k (n + b)} {X' : TangleKom k (n + b')}
    (h : IsShiftEquiv k d X X') (r q : ℤ) :
    SpotEquiv False (X := X.shift r q) (X' := X'.shift (r + d) (q + d)) (ι := Empty)
      (fun i => i.elim) fun i => i.elim := by
  obtain ⟨rfl, -⟩ := id h
  obtain ⟨E⟩ := h.shifted rfl rfl r q
  exact SpotEquiv.iff.2 ⟨E.hom, E.inv,
    ⟨(HomotopyCategory.eq_of_homotopy _ _ E.homotopyHomInvId), False.elim⟩,
    ⟨(HomotopyCategory.eq_of_homotopy _ _ E.homotopyInvHomId), False.elim⟩,
    fun i => i.elim, fun i => i.elim⟩

/-- **A turnback and a marked crossing exchange.** -/
theorem isRimPair_exchange {t : PlanarPiece} (ht : t.crossings = 0) {i i' : ℕ} (hn : i + 2 ≤ n)
    (hp : t.place + t.ins ≤ n) (h : i + 2 ≤ t.place ∧ i' = i ∨
      t.place + t.ins ≤ i ∧ i' + t.ins = i + t.outs) (o : Bool) (j : ℕ × Corner) :
    IsRimPair (wordComplex k n [t, .cross i' o]) (wordComplex k n [.cross i o, t])
      (markSpot k n [t, .cross i' o] [(1, i')] j) (markSpot k n [.cross i o, t] [(0, i)] j) := by
  obtain ⟨_ | j, _ | ⟨e, e'⟩⟩ := j
  · have h₁ := wordSpot_turnback_cross (k := k) (n := n) ht (.cross i' o)
    have h₂ := wordSpot_cross_turnback (k := k) (n := n) ht (.cross i o)
    exact (congrArg₂ (IsRimPair _ _) h₁ h₂).mpr (.state fun i => decide (i = 1))
  · have he : e'.toNat ≤ 1 := by cases e' <;> simp
    have hy := topDot_turnback (k := k) ht hp (x := i + e'.toNat) (y := i' + e'.toNat) (by omega)
      (by omega)
    cases e with
    | false =>
      have h₁ : wordSpot k n [t, .cross i' o] (.inr (1, i' + e'.toNat)) =
          .inr (bottomDot _ (i + e'.toNat)) :=
        (wordSpot_cons_up n t _ (.inr (0, _))).trans ((congrArg (Spot.upper · _)
          (wordSpot_bottom _ _ _)).trans ((upper_bottomDot _ _ _).trans
            ((congrArg (fun A => Spot.lower _ (.inr A)) hy).trans (lower_bottomDot _ _ _))))
      exact (congrArg₂ (IsRimPair _ _) h₁ (wordSpot_bottom n _ _)).mpr (.bottom _)
    | true =>
      have h₀ : wordSpot k n [t] (.inr (0, i + e'.toNat)) = .inr (topRimDot _ (i' + e'.toNat)) :=
        (wordSpot_bottom _ _ _).trans ((lower_bottomDot _ _ _).symm.trans
          ((congrArg (fun A => Spot.lower _ (.inr A)) hy.symm).trans
            ((upper_bottomDot _ _ _).symm.trans ((congrArg (fun A => Spot.upper (.inr A) _)
              (topDot_straight _).symm).trans (upper_topDot _ _ _)))))
      have h₁ : wordSpot k n [.cross i o, t] (.inr (1, i + e'.toNat)) =
          .inr (topRimDot _ (i' + e'.toNat)) :=
        (wordSpot_cons_up n (.cross i o) _ (.inr (0, _))).trans ((congrArg (Spot.upper · _)
          h₀).trans (upper_topDot _ _ _))
      exact (congrArg₂ (IsRimPair _ _) (wordSpot_top n [t, .cross i' o] _) h₁).mpr (.top _)
  · exact .state fun _ => false
  · exact .state fun _ => false

theorem SpotEquiv.of_strict {strict : Prop} {ι : Type} {X : TangleKom k (n + b)}
    {X' : TangleKom k (n + b')} {S : ι → Spot X} {S' : ι → Spot X'} (h : SpotEquiv True S S') :
    SpotEquiv strict S S' := by
  obtain ⟨e, f, g, h⟩ := h
  exact ⟨e, f, g, .of_eq (h.hom_inv.2 trivial), .of_eq (h.inv_hom.2 trivial), h.keeps, h.keeps_inv⟩

theorem isRimPair_bottom_shift (X : TangleKom k (n + b)) (X' : TangleKom k (n + b')) (y : ℕ)
    (r q r' q' : ℤ) : IsRimPair (X.shift r q) (X'.shift r' q')
      (Spot.shift (.inr (bottomDot X y)) r q) (Spot.shift (.inr (bottomDot X' y)) r' q') :=
  (congrArg₂ (IsRimPair _ _) (congrArg Sum.inr (bottomDot_shift X y r q))
    (congrArg Sum.inr (bottomDot_shift X' y r' q'))).mpr (.bottom y)

theorem markSpot_cons (n : ℕ) (p : PlanarPiece) (w : List PlanarPiece) (M : List (ℕ × ℕ))
    (j : ℕ × Corner) : markSpot k n (p :: w) (M.map (Prod.map (· + 1) id)) j =
      (markSpot k (p.after n) w M j).upper (pieceComplex k n p) := by
  obtain ⟨j, c⟩ := j
  rw [markSpot, markSpot, List.getElem?_map]
  rcases M[j]? with _ | m
  · rfl
  · exact (congrArg (wordSpot k n (p :: w)) (c.spot_up m 1)).trans (wordSpot_cons_up n p w _)

/-- One piece more below. -/
theorem SpotEquiv.cons {p : PlanarPiece} {w w' : List PlanarPiece} {M M' : List (ℕ × ℕ)}
    {r q r' q' : ℤ} (h : SpotEquiv False (fun j => (markSpot k (p.after n) w M j).shift r q)
      fun j => (markSpot k (p.after n) w' M' j).shift r' q') (m : Bool) :
    SpotEquiv False
      (fun j => (markSpot k n (p :: w) ((if m then [(0, p.place)] else []) ++
        M.map (Prod.map (· + 1) id)) j).shift r q)
      fun j => (markSpot k n (p :: w') ((if m then [(0, p.place)] else []) ++
        M'.map (Prod.map (· + 1) id)) j).shift r' q' := by
  let A (w : List PlanarPiece) (M : List (ℕ × ℕ)) :
      (ℕ × Corner) ⊕ ℕ → Spot (wordComplex k (p.after n) w) :=
    Sum.elim (markSpot k _ w M) fun y => .inr (bottomDot _ y)
  let B : Unit → Spot (pieceComplex k n p) := fun _ => .inl fun i _ => decide (i = 1)
  have h₁ : SpotEquiv False (fun i => (A w M i).shift r q) fun i => (A w' M' i).shift r' q' :=
    h.extend fun
      | .inl j => Or.inl ⟨j, rfl, rfl⟩
      | .inr y => Or.inr (isRimPair_bottom_shift _ _ y r q r' q')
  have h₂ := ((spotEquiv_splitShift (A w M) B (add_zero r) (add_zero q)).of_strict.symm.trans
    (h₁.stack (SpotEquiv.refl fun j => (B j).shift 0 0))).trans
      (spotEquiv_splitShift (A w' M') B (add_zero r') (add_zero q')).of_strict
  refine h₂.extend ?_
  have key : ∀ j, (∃ i, (Sum.elim (fun i => (A w M i).upper (pieceComplex k n p))
      (fun j => Spot.lower _ (B j)) i).shift r q =
        (markSpot k n (p :: w) (M.map (Prod.map (· + 1) id)) j).shift r q ∧
      (Sum.elim (fun i => (A w' M' i).upper (pieceComplex k n p))
        (fun j => Spot.lower _ (B j)) i).shift r' q' =
        (markSpot k n (p :: w') (M'.map (Prod.map (· + 1) id)) j).shift r' q') := fun j =>
    ⟨.inl (.inl j), congrArg (Spot.shift · r q) (markSpot_cons n p w M j).symm,
      congrArg (Spot.shift · r' q') (markSpot_cons n p w' M' j).symm⟩
  cases m with
  | false => exact fun j => Or.inl (key j)
  | true =>
    rintro ⟨_ | j, c⟩
    · rcases c with _ | ⟨_ | _, e'⟩
      · exact Or.inl ⟨.inr (), rfl, rfl⟩
      · right
        have h₃ := isRimPair_bottom_shift (wordComplex k n (p :: w)) (wordComplex k n (p :: w'))
          (p.place + e'.toNat) r q r' q'
        exact h₃
      · refine Or.inl ⟨.inl (.inr (p.place + e'.toNat)), ?_, ?_⟩
        · exact congrArg (fun s => (Spot.upper s _).shift r q) (wordSpot_bottom _ w _).symm
        · exact congrArg (fun s => (Spot.upper s _).shift r' q') (wordSpot_bottom _ w' _).symm
    · exact Or.inl (key (j, c))

theorem Corner.isIn_spot {m : ℕ × ℕ} {l : ℕ} (h : m.1 < l) : ∀ c : Corner, (c.spot m).IsIn l
  | none => h
  | some (false, _) => h.le
  | some (true, _) => h

/-- The marked crossings of a word cut in two. -/
theorem spotEquiv_append (n : ℕ) (v w : List PlanarPiece) {M : List (ℕ × ℕ)}
    (hM : ∀ m ∈ M, m.1 < v.length) (N : List (ℕ × ℕ)) (r q : ℤ) : SpotEquiv False
      (fun i => (Sum.elim (markSpot k n (v ++ w) (N.map (Prod.map (· + v.length) id)))
        (markSpot k n (v ++ w) M) i).shift r q)
      (Sum.elim (fun j => ((markSpot k (wordAfter n v) w N j).shift 0 0).upper
          ((wordComplex k n v).shift r q)) fun j =>
        Spot.lower ((wordComplex k (wordAfter n v) w).shift 0 0)
          ((markSpot k n v M j).shift r q)) := by
  have h := (((spotEquiv_wordSplit (k := k) n v w (fun x : WordSpot => x)
    (B := fun x : WordPlace v.length => x.1) fun x => x.2).shift r q).trans
      (spotEquiv_splitShift _ _ (zero_add r) (zero_add q)).symm).of_strict (strict := False)
  refine h.extend ?_
  rintro (⟨j, c⟩ | ⟨j, c⟩)
  · simp only [Sum.elim_inl, markSpot, List.getElem?_map]
    rcases N[j]? with _ | m
    · exact Or.inr (.state fun _ => false)
    · exact Or.inl ⟨.inl (c.spot m),
        congrArg (fun x => (wordSpot k n (v ++ w) x).shift r q) (c.spot_up m _).symm, rfl⟩
  · simp only [Sum.elim_inr, markSpot]
    rcases hj : M[j]? with _ | m
    · exact Or.inr (.state fun _ => false)
    · exact Or.inl ⟨.inr ⟨c.spot m, c.isIn_spot (hM m (List.mem_of_getElem? hj))⟩, rfl, rfl⟩

/-- A word on top. -/
theorem SpotEquiv.append {v v' : List PlanarPiece} {M M' : List (ℕ × ℕ)} {r q r' q' : ℤ}
    (h : SpotEquiv False (fun j => (markSpot k n v M j).shift r q)
      fun j => (markSpot k n v' M' j).shift r' q') (hM : ∀ m ∈ M, m.1 < v.length)
    (hM' : ∀ m ∈ M', m.1 < v'.length) (hl : M.length = M'.length) (w : List PlanarPiece)
    (N : List (ℕ × ℕ)) :
    SpotEquiv False
      (fun j => (markSpot k n (v ++ w) (M ++ N.map (Prod.map (· + v.length) id)) j).shift r q)
      fun j =>
        (markSpot k n (v' ++ w) (M' ++ N.map (Prod.map (· + v'.length) id)) j).shift r' q' := by
  have h₁ := h.stack_family (fun b => (wordComplex k b w).shift 0 0)
    fun b j => (markSpot k b w N j).shift 0 0
  have h₂ := ((spotEquiv_append n v w hM N r q).trans h₁).trans
    (spotEquiv_append n v' w hM' N r' q').symm
  refine h₂.extend ?_
  rintro ⟨j, c⟩
  left
  by_cases hj : j < M.length
  · refine ⟨.inr (j, c), congrArg (Spot.shift · r q) ?_, congrArg (Spot.shift · r' q') ?_⟩
    · simp only [Sum.elim_inr, markSpot, List.getElem?_append_left hj]
    · simp only [Sum.elim_inr, markSpot, List.getElem?_append_left (hl ▸ hj)]
  · rw [not_lt] at hj
    refine ⟨.inl (j - M.length, c), congrArg (Spot.shift · r q) ?_,
      congrArg (Spot.shift · r' q') ?_⟩
    · simp only [Sum.elim_inl, markSpot, List.getElem?_append_right hj]
    · simp only [Sum.elim_inl, markSpot, List.getElem?_append_right (hl ▸ hj), hl]

namespace MarkedWord

theorem marks_plain : ∀ w : List PlanarPiece, (plain w).marks = []
  | [] => rfl
  | _ :: w => congrArg (List.map _) (marks_plain w)

theorem marks_append : ∀ W V : MarkedWord,
    (W ++ V).marks = W.marks ++ V.marks.map (Prod.map (· + W.length) id)
  | [], V => (List.map_id _).symm
  | (p, m) :: W, V => by
    rw [List.cons_append, marks, marks, marks_append W V, List.map_append, List.map_map,
      List.append_assoc]
    rfl

theorem lt_of_mem_marks : ∀ {W : MarkedWord}, ∀ m ∈ W.marks, m.1 < W.length
  | [], _, h => absurd h List.not_mem_nil
  | (p, b) :: W, m, h => by
    rcases List.mem_append.1 h with h | h
    · cases b
      · simp at h
      · obtain rfl := List.mem_singleton.1 h
        exact Nat.succ_pos _
    · obtain ⟨m, h', rfl⟩ := List.mem_map.1 h
      exact Nat.succ_lt_succ (lt_of_mem_marks m h')

end MarkedWord

open MarkedWord

variable (k) in
/-- **Moves of marked words keep the marked crossings** and their corners: the complexes, moved in
both degrees by half the crossings lost, are homotopy equivalent by maps that keep these spots. -/
theorem MarkedMove.exists_spotEquiv {W W' : MarkedWord} (h : MarkedMove n W W') :
    W.marks.length = W'.marks.length ∧
      ∃ d : ℤ, (wordCrossings W.word : ℤ) = wordCrossings W'.word + 2 * d ∧ ∀ r q : ℤ,
        SpotEquiv False (fun j => (markSpot k n W.word W.marks j).shift r q)
          fun j => (markSpot k n W'.word W'.marks j).shift (r + d) (q + d) := by
  induction h with
  | @plain n w w' h =>
    obtain ⟨d, hd, e⟩ := h.exists_isShiftEquiv (k := k)
    have hw : ∀ w : List PlanarPiece, (MarkedWord.plain w).word = w := fun w => by
      simp [Function.comp_def]
    rw [marks_plain, marks_plain, hw, hw]
    exact ⟨rfl, d, hd, fun r q => (e.spotEquiv r q).extend fun _ => Or.inr (.state fun _ => false)⟩
  | @right n t i o ht h =>
    have e := isShiftEquiv_exchange (k := k) t (.cross i o) (n := n) (by simpa [ins, place] using h)
    refine ⟨rfl, 0, by simp [PlanarPiece.crossings, Nat.add_comm], fun r q =>
      (e.spotEquiv r q).extend fun j => Or.inr ?_⟩
    rw [add_zero, add_zero]
    exact (isRimPair_exchange ht (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) o j).shift r q
  | @left n t i o ht h h' =>
    obtain ⟨t', rfl⟩ : ∃ t' : PlanarPiece, t = t'.move (i + 2) := by
      rcases t with a | a | ⟨a, o'⟩
      · exact ⟨.cup (a - (i + 2)), congrArg PlanarPiece.cup (Nat.add_sub_of_le h).symm⟩
      · exact ⟨.cap (a - (i + 2)), congrArg PlanarPiece.cap (Nat.add_sub_of_le h).symm⟩
      · exact absurd ht (by simp [PlanarPiece.crossings])
    have e := (isShiftEquiv_exchange (k := k) (.cross i o) t' (n := n)
      (by
        simp only [place_move, ins_move] at h'
        exact (Nat.add_assoc _ _ _).symm.trans_le h')).symm
    refine ⟨rfl, 0, by simp [Nat.add_comm], fun r q =>
      (neg_zero (G := ℤ) ▸ e.spotEquiv r q).extend fun j => Or.inr ?_⟩
    rw [add_zero, add_zero]
    exact (isRimPair_exchange ht (by simp only [place_move, ins_move] at h'; omega) h'
      (Or.inl ⟨h, rfl⟩) o j).shift r q
  | refl n W => exact ⟨rfl, 0, by simp, fun r q => by
      rw [add_zero, add_zero]
      exact .refl _⟩
  | symm _ ih =>
    obtain ⟨hl, d, hd, e⟩ := ih
    refine ⟨hl.symm, -d, by omega, fun r q => ?_⟩
    have := (e (r + -d) (q + -d)).symm
    rwa [neg_add_cancel_right, neg_add_cancel_right] at this
  | trans _ _ ih ih' =>
    obtain ⟨hl, d, hd, e⟩ := ih
    obtain ⟨hl', d', hd', e'⟩ := ih'
    refine ⟨hl.trans hl', d + d', by omega, fun r q => ?_⟩
    rw [← add_assoc, ← add_assoc]
    exact (e r q).trans (e' _ _)
  | @cons n p W W' hp _ ih =>
    obtain ⟨hl, d, hd, e⟩ := ih
    refine ⟨?_, d, ?_, fun r q => (e r q).cons p.2⟩
    · simp [marks, hl]
    · simp only [word, List.map_cons, wordCrossings_cons] at hd ⊢
      omega
  | @append n W W' V _ ih =>
    obtain ⟨hl, d, hd, e⟩ := ih
    have hW : ∀ {W : MarkedWord}, ∀ m ∈ W.marks, m.1 < W.word.length := fun m hm => by
      rw [List.length_map]
      exact lt_of_mem_marks m hm
    refine ⟨?_, d, ?_, fun r q => ?_⟩
    · simp [marks_append, hl]
    · simp only [word, List.map_append, wordCrossings_append] at hd ⊢
      omega
    · have := (e r q).append hW hW hl V.word V.marks
      rw [List.length_map, List.length_map] at this
      rw [marks_append, marks_append, word, word, List.map_append, List.map_append]
      exact this

end FoamCat

end
