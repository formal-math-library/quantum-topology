import Canon.Lemmas.Checks.PlatPicture
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.SlabRow
import Canon.Lemmas.Kontsevich.Combinatorial.PlatSlabs
import Canon.Lemmas.Links3.SlicedStretch

/-!
# The slab word of a plat draws the plat closure

`Kontsevich.Plat.platSlabs W` is the plat of a word `W` as a word of cups, crossings and caps with
directions, one at each height, read upwards.  `Braid.platClosure n W` is the plat closure as a
combinatorial link diagram.  The picture drawn by the slabs is this diagram.

## Main results

* `map_slabRow_platSlabs`: the rows of the slabs, read downwards.
* `iso_platClosure`: the link diagram that they draw is the plat closure.
-/

namespace Published3.Links.PlatSlabs

open Diagram Diagram.Sliced FoamCat Checks.PlatPicture Kontsevich.Plat Braid
open Kontsevich.CutWalk (slabRow)
open Published3.SlicedStretch

variable {n : ℕ}

/-- The plat of a word with one cap or cup in each row. -/
def tallRows (n : ℕ) (W : List (Fin (2 * n - 1) × Bool)) : List (List Elementary) :=
  (List.range n).map (fun i => sliceRow 0 .max (2 * i)) ++
    (W.map (letterRow n) ++ (List.range n).reverse.map fun i => sliceRow 0 .min (2 * i))

/-- The number of strands in a word of pairs. -/
theorem length_pairWord (j : ℕ) : (pairWord j).length = 2 * j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pairWord, List.length_cons, List.length_cons, ih]; ring

/-- The row of the slab of a letter. -/
theorem slabRow_letterSlab (W : List (Fin (2 * n - 1) × Bool)) (a : Fin (2 * n - 1) × Bool) :
    slabRow (letterSlab (strandSigns W) a) = letterRow n a := by
  have ha := a.1.isLt
  have hl : (strandSigns W).length = 2 * n := List.length_ofFn
  rw [slabRow, letterRow, sliceRow, letterSlab, List.length_take, List.length_drop, hl,
    min_eq_left (by omega), show 2 * n - (a.1.val + 2) = 2 * n - 2 - a.1.val by omega]
  simp [Kontsevich.CutWalk.piece, crossPiece]

/-- The rows of the slabs of a plat, read downwards. -/
theorem map_slabRow_platSlabs (W : List (Fin (2 * n - 1) × Bool)) :
    (platSlabs W).reverse.map slabRow = tallRows n W := by
  have h : ∀ V : List (Fin (2 * n - 1) × Bool),
      (letterSlabs V).reverse.map slabRow = V.map (letterRow n) := by
    intro V
    induction V with
    | nil => rfl
    | cons a V ih =>
      rw [letterSlabs, List.reverse_append, List.map_append, ih, List.reverse_singleton,
        List.map_singleton, slabRow_letterSlab]
      rfl
  have hcap : ∀ i, slabRow (capSlab i) = sliceRow 0 .max (2 * i) := fun i => by
    rw [slabRow, capSlab, length_pairWord]
    rfl
  have hcup : ∀ i, slabRow (cupSlab i) = sliceRow 0 .min (2 * i) := fun i => by
    rw [slabRow, cupSlab, length_pairWord]
    rfl
  rw [platSlabs, List.reverse_append, List.reverse_append, List.map_append, List.map_append, h,
    capSlabs, cupSlabs, tallRows, List.append_assoc]
  simp [← List.map_reverse, hcap, hcup, Function.comp_def]

/-- The ends of a piece with `m` vertical strands on its right. -/
theorem sliceRow_spec {R : List (List Elementary)} {j m : ℕ} {e : Elementary}
    (h : R[j]? = some (sliceRow 0 e m)) (b : Bool) :
    (∀ p, IsEnd R (j, b, p) ↔ p < e.ends b + m) ∧
      (∀ p < e.ends b, isCrossEnd R (j, b, p) = e.isCross ∧
        Sliced.exit R (j, b, p) = (j, e.through (b, p))) ∧
      ∀ r < m, isCrossEnd R (j, b, e.ends b + r) = false ∧
        Sliced.exit R (j, b, e.ends b + r) = (j, !b, e.ends (!b) + r) := by
  have hid : ∀ (k : ℕ) (c : Bool), simpleEnds (List.replicate k Elementary.id) c = k :=
    fun k c => by rw [simpleEnds_replicate, show Elementary.id.ends c = 1 from rfl, mul_one]
  have h0 : ∀ c, simpleEnds [] c = 0 := fun _ => rfl
  refine ⟨fun p => ?_, fun p hp => ?_, fun r hr => ?_⟩
  · rw [IsEnd, layer_eq_of_getElem? h]
    show p < simpleEnds ([] ++ e :: List.replicate m .id) b ↔ _
    rw [simpleEnds_append_cons, hid, h0, zero_add]
  · have h1 := isCrossEnd_of_piece (s₁ := []) h b hp
    have h2 := exit_eq R j [] _ e h b p hp
    rw [h0, zero_add] at h1 h2
    refine ⟨h1, h2.trans ?_⟩
    rw [h0, zero_add]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hr
    have hrow : sliceRow 0 e (r + t + 1) =
        (e :: List.replicate r .id) ++ .id :: List.replicate t .id := by
      rw [sliceRow, show r + t + 1 = r + (t + 1) by omega, List.replicate_add, List.replicate_succ]
      rfl
    have hs : ∀ c, simpleEnds (e :: List.replicate r Elementary.id) c = e.ends c + r := fun c => by
      show simpleEnds ([] ++ e :: List.replicate r .id) c = _
      rw [simpleEnds_append_cons, hid, h0, zero_add]
    rw [hrow] at h
    have h1 := isCrossEnd_of_piece h b (loc := 0) Nat.one_pos
    have h2 := exit_eq R j _ _ _ h b 0 Nat.one_pos
    rw [hs, Nat.add_zero] at h1 h2
    refine ⟨h1, h2.trans ?_⟩
    rw [show Elementary.id.through (b, 0) = (!b, 0) from rfl, hs]
    rfl

variable (W : List (Fin (2 * n - 1) × Bool))

/-- The number of rows. -/
theorem length_tallRows : (tallRows n W).length = n + (W.length + n) := by
  simp [tallRows]

/-- The rows of the caps. -/
theorem getElem?_tallRows_cap {i : ℕ} (hi : i < n) :
    (tallRows n W)[i]? = some (sliceRow 0 .max (2 * i)) := by
  rw [tallRows, List.getElem?_append_left (by simpa), List.getElem?_map,
    List.getElem?_range hi]
  rfl

/-- The rows of the letters. -/
theorem getElem?_tallRows_letter {c : ℕ} (hc : c < W.length) :
    (tallRows n W)[n + c]? = some (letterRow n W[c]) := by
  rw [tallRows, List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
  simp [hc]

/-- The rows of the cups. -/
theorem getElem?_tallRows_cup {i : ℕ} (hi : i < n) :
    (tallRows n W)[n + W.length + i]? = some (sliceRow 0 .min (2 * (n - 1 - i))) := by
  rw [tallRows, List.getElem?_append_right (by simp; omega),
    List.getElem?_append_right (by simp; omega), List.getElem?_map]
  simp only [List.length_map, List.length_range]
  rw [show n + W.length + i - n - W.length = i by omega, List.getElem?_reverse (by simpa)]
  simp only [List.length_range]
  rw [List.getElem?_range (by omega)]
  rfl

/-- The picture with one cap or cup in each row is a sliced link diagram. -/
theorem isSliced_tallRows : IsSliced (tallRows n W) 0 0 := by
  have hends : ∀ (e : Elementary) (m : ℕ) (b : Bool),
      simpleEnds (sliceRow 0 e m) b = e.ends b + m := fun e m b => by
      rw [sliceRow, simpleEnds_append_cons, simpleEnds_replicate, simpleEnds_replicate,
        show Elementary.id.ends b = 1 from rfl, zero_mul, mul_one, zero_add]
  have hcap : ∀ (k : ℕ) (R : List (List Elementary)), IsSliced R 0 (2 * k) →
      IsSliced ((List.range k).map (fun i => sliceRow 0 .max (2 * i)) ++ R) 0 0 := by
    intro k
    induction k with
    | zero => exact fun R h => h
    | succ k ih =>
      intro R h
      rw [List.range_succ, List.map_append, List.append_assoc]
      refine ih _ ⟨(hends _ _ _).trans (zero_add _), ?_⟩
      rwa [hends, show Elementary.max.ends false + 2 * k = 2 * (k + 1) from by
        rw [mul_add, add_comm]; rfl]
  have hcup : ∀ k : ℕ,
      IsSliced ((List.range k).reverse.map fun i => sliceRow 0 .min (2 * i)) 0 (2 * k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.reverse_append]
      refine ⟨(hends _ _ _).trans ?_, ?_⟩
      · rw [mul_add, add_comm]
        rfl
      · rwa [hends, show Elementary.min.ends false + 2 * k = 2 * k from zero_add _]
  refine hcap n _ ?_
  induction W with
  | nil => exact hcup n
  | cons x V ih => exact ⟨simpleEnds_letterRow x true, (simpleEnds_letterRow x false).symm ▸ ih⟩

/-! ### The two pictures -/

/-- The end, in the picture with one cap or cup in each row, of the piece at an end of the picture
with one row of caps and one row of cups. -/
def lift (n N : ℕ) : ℕ × Bool × ℕ → ℕ × Bool × ℕ
  | (j, true, a) => if j ≤ N then (n + j - 1, true, a) else (n + N + a / 2, true, a % 2)
  | (j, false, a) => if j = 0 then (n - 1 - a / 2, false, a % 2) else (n + j - 1, false, a)

/-- The line of the second picture at the height of the line above the row `j` of the first. -/
def line (n N j : ℕ) : ℕ := min (j - n) N

/-- The number of strands of the second picture to the left of those on the line above the row `j`
of the first picture. -/
def shift (n N j : ℕ) : ℕ := 2 * (n - j) + 2 * (j - (n + N))

/-- The end at which the strand that enters a piece of the picture with one cap or cup in each row
enters a piece of the picture with one row of caps and one row of cups. -/
def drop (n N : ℕ) : ℕ × Bool × ℕ → ℕ × Bool × ℕ
  | (j, true, a) => (line n N j + 1, true, a + shift n N j)
  | (j, false, a) => (line n N (j + 1), false, a + shift n N (j + 1))

/-- The ends of the picture with one cap or cup in each row. -/
theorem isEnd_tallRows_iff {j a : ℕ} {b : Bool} : IsEnd (tallRows n W) (j, b, a) ↔
    j < 2 * n + W.length ∧ a + shift n W.length (if b then j else j + 1) < 2 * n := by
  have e1 : Elementary.max.ends true = 0 := rfl
  have e2 : Elementary.max.ends false = 2 := rfl
  have e3 : Elementary.min.ends true = 2 := rfl
  have e4 : Elementary.min.ends false = 0 := rfl
  rcases lt_or_ge j n with hj | hj
  · rw [(sliceRow_spec (getElem?_tallRows_cap W hj) b).1]
    cases b <;> simp only [e1, e2, shift, if_true, if_false, Bool.false_eq_true] <;> omega
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hj
  rcases lt_or_ge c W.length with hc | hc
  · rw [IsEnd, layer_eq_of_getElem? (getElem?_tallRows_letter W hc), simpleEnds_letterRow]
    cases b <;> simp only [shift, if_true, if_false, Bool.false_eq_true] <;> omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [← Nat.add_assoc]
  rcases lt_or_ge i n with hi | hi
  · rw [(sliceRow_spec (getElem?_tallRows_cup W hi) b).1]
    cases b <;> simp only [e3, e4, shift, if_true, if_false, Bool.false_eq_true] <;> omega
  · refine iff_of_false (fun h => ?_) (by omega)
    have := lt_length_of_lt_simpleEnds h
    rw [length_tallRows] at this
    simp only at this
    omega

/-- The ends of the picture with one row of caps and one row of cups. -/
theorem isEnd_platRows_iff {j a : ℕ} {b : Bool} : IsEnd (platRows n W) (j, b, a) ↔
    (if b then 0 < j ∧ j ≤ W.length + 1 else j ≤ W.length) ∧ a < 2 * n := by
  constructor
  · intro h
    obtain ⟨⟨l, p, s⟩, hx, e⟩ := exists_toEnd_eq W h
    obtain ⟨hl, hp⟩ := (Braid.PlatModel.mem_platPoints W _).1 hx
    cases s <;> cases b <;> simp [toEnd] at e hl hp ⊢ <;> omega
  · intro h
    cases b
    · exact (toEnd_spec W (x := (j, a, false))
        (Braid.PlatModel.mk_mem_platPoints W _ h.1 h.2)).1
    · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by have := h.1.1; omega⟩
      exact (toEnd_spec W (x := (l, a, true))
        (Braid.PlatModel.mk_mem_platPoints W _ (Nat.le_of_succ_le_succ h.1.2) h.2)).1

/-- The rows of the letters are the same in both pictures. -/
theorem layer_tallRows_letter {c : ℕ} (hc : c < W.length) :
    layer (tallRows n W) (n + c) = layer (platRows n W) (c + 1) := by
  rw [layer_eq_of_getElem? (getElem?_tallRows_letter W hc),
    layer_eq_of_getElem? (getElem?_platRows_succ W ⟨c, hc⟩)]
  rfl

/-- In the rows of the letters the pieces are at the same places in both pictures. -/
theorem lift_letter {N c : ℕ} (hc : c < N) (x : Bool × ℕ) : lift n N (c + 1, x) = (n + c, x) := by
  obtain ⟨b, a⟩ := x
  cases b
  · rfl
  · exact if_pos hc

/-- An end that belongs to no crossing belongs to no crossing of the second kind. -/
theorem isNegEnd_eq_false {R : List (List Elementary)} {x : ℕ × Bool × ℕ}
    (h : isCrossEnd R x = false) : isNegEnd R x = false := by
  unfold isCrossEnd at h
  unfold isNegEnd
  rcases hp : pieceAt R x with _ | ⟨i, e, p⟩
  · rfl
  · rw [hp] at h
    cases e
    case crossNeg => exact h
    all_goals rfl

/-- Rows without crossings on top of a word move the ends of its crossings down. -/
theorem dartEnds_append (S R : List (List Elementary)) (h : ∀ s ∈ S, dartEnds [s] = []) :
    dartEnds (S ++ R) = (dartEnds R).map fun g => (g.1 + S.length, g.2) := by
  induction S with
  | nil => exact (List.map_id _).symm
  | cons s S ih =>
    rw [List.cons_append, dartEnds_cons, h s List.mem_cons_self, List.nil_append,
      ih fun s hs => h s (List.mem_cons_of_mem _ hs), List.map_map]
    rfl

/-- The ends of the crossings of the rows of the letters do not depend on the rows without
crossings below them. -/
theorem dartEnds_letters {R : List (List Elementary)} (h : dartEnds R = []) :
    dartEnds (W.map (letterRow n) ++ R) = dartEnds (W.map (letterRow n)) := by
  induction W with
  | nil => exact h
  | cons x V ih =>
    rw [List.map_cons, List.cons_append, dartEnds_cons, ih, ← dartEnds_cons]

/-- **The pieces of the two pictures.** The picture with one cap or cup in each row has the pieces
of the picture with one row of caps and one row of cups, joined by longer strands. -/
theorem isStretch_tallRows :
    IsStretch (platRows n W) (tallRows n W) (lift n W.length) (drop n W.length) where
  isEnd_lift := by
    rintro ⟨j, b, a⟩ hg
    rw [isEnd_platRows_iff] at hg
    cases b <;> simp only [if_true, if_false, Bool.false_eq_true] at hg <;> simp only [lift] <;>
      split_ifs <;> rw [isEnd_tallRows_iff] <;>
      simp only [shift, if_true, if_false, Bool.false_eq_true] <;> omega
  isEnd_drop := by
    rintro ⟨j, b, a⟩ hg
    rw [isEnd_tallRows_iff] at hg
    cases b <;> rw [drop, isEnd_platRows_iff] <;>
      simp only [if_true, if_false, Bool.false_eq_true] at hg ⊢ <;> simp only [line] <;> omega
  drop_lift := by
    rintro ⟨j, b, a⟩ hg
    rw [isEnd_platRows_iff] at hg
    cases b <;> simp only [if_true, if_false, Bool.false_eq_true] at hg <;> simp only [lift] <;>
      split_ifs <;> simp only [drop, line, shift, Prod.mk.injEq, true_and] <;> omega
  drop_cross := by
    rintro ⟨j, b, a⟩ hg
    rw [isEnd_tallRows_iff] at hg
    cases b
    · rfl
    · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by
        simp only [shift, if_true] at hg
        omega⟩
      rfl
  exit_lift := by
    rintro ⟨j, b, a⟩ hg
    rw [isEnd_platRows_iff] at hg
    have hmax : Elementary.max.through (false, a % 2) = (false, 1 - a % 2) := rfl
    have hmin : Elementary.min.through (true, a % 2) = (true, 1 - a % 2) := rfl
    have hmate : PlatModel.platMate a / 2 = a / 2 ∧ PlatModel.platMate a % 2 = 1 - a % 2 := by
      unfold PlatModel.platMate
      split_ifs <;> omega
    have h2 := Nat.mod_lt a two_pos
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · cases b
      · rw [(turnRow_spec (b := false) rfl (getElem?_platRows_zero W) hg.2).2.2]
        simp only [lift, if_true, hmate]
        rw [((sliceRow_spec (getElem?_tallRows_cap W (by omega)) false).2.1 _ h2).2, hmax]
      · simp at hg
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rcases lt_or_ge c W.length with hc | hc
    · rw [lift_letter hc, Sliced.exit, Sliced.exit, lift_letter hc, layer_tallRows_letter W hc]
    · cases b
      · simp only [if_false, Bool.false_eq_true] at hg
        omega
      · obtain rfl : c = W.length := by
          simp only [if_true] at hg
          omega
        rw [(turnRow_spec (b := true) rfl (getElem?_platRows_last W) hg.2).2.2]
        simp only [lift, Nat.not_succ_le_self, if_false, hmate]
        rw [((sliceRow_spec (getElem?_tallRows_cup W (by omega)) true).2.1 _ h2).2, hmin]
  vertical := by
    rintro ⟨j, b, a⟩ hg
    rw [isEnd_tallRows_iff] at hg
    have e1 : Elementary.max.ends true = 0 := rfl
    have e2 : Elementary.max.ends false = 2 := rfl
    have e3 : Elementary.min.ends true = 2 := rfl
    have e4 : Elementary.min.ends false = 0 := rfl
    rcases lt_or_ge j n with hj | hj
    · obtain ⟨-, -, h⟩ := sliceRow_spec (getElem?_tallRows_cap W hj) b
      cases b <;> simp only [shift, if_true, if_false, Bool.false_eq_true] at hg <;>
        simp only [Bool.not_true, Bool.not_false, e1, e2, Nat.zero_add] at h
      · rcases lt_or_ge a 2 with ha | ha
        · left
          rw [drop, lift, if_pos (by simp only [line]; omega)]
          simp only [shift, Prod.mk.injEq, true_and]
          omega
        · right
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ha
          obtain ⟨h1, h2⟩ := h r (by omega)
          refine ⟨h1, by rw [h2]; rfl, ?_⟩
          rw [h2]
          simp only [drop, Sliced.cross, line, shift, if_false, Bool.false_eq_true, Prod.mk.injEq,
            true_and]
          omega
      · right
        obtain ⟨h1, h2⟩ := h a (by omega)
        refine ⟨h1, by rw [h2]; rfl, ?_⟩
        rw [h2]
        simp only [drop, Sliced.cross, line, shift, if_true, Prod.mk.injEq, true_and]
        omega
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hj
    rcases lt_or_ge c W.length with hc | hc
    · left
      cases b
      · rw [drop, lift, if_neg (by simp only [line]; omega)]
        simp only [line, shift, Prod.mk.injEq, true_and]
        omega
      · rw [drop, lift, if_pos (by simp only [line]; omega)]
        simp only [line, shift, Prod.mk.injEq, true_and]
        omega
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hc
    rw [← Nat.add_assoc] at hg ⊢
    have hi : i < n := by omega
    obtain ⟨-, -, h⟩ := sliceRow_spec (getElem?_tallRows_cup W hi) b
    cases b <;> simp only [shift, if_true, if_false, Bool.false_eq_true] at hg <;>
      simp only [Bool.not_true, Bool.not_false, e3, e4, Nat.zero_add] at h
    · right
      obtain ⟨h1, h2⟩ := h a (by omega)
      refine ⟨h1, by rw [h2]; rfl, ?_⟩
      rw [h2]
      simp only [drop, Sliced.cross, line, shift, if_false, Bool.false_eq_true, Prod.mk.injEq,
        true_and]
      omega
    · rcases lt_or_ge a 2 with ha | ha
      · left
        rw [drop, lift, if_neg (by simp only [line]; omega)]
        simp only [shift, Prod.mk.injEq, true_and]
        omega
      · right
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ha
        obtain ⟨h1, h2⟩ := h r (by omega)
        refine ⟨h1, by rw [h2]; rfl, ?_⟩
        rw [h2]
        simp only [drop, Sliced.cross, line, shift, if_true, Prod.mk.injEq, true_and]
        omega
  dartEnds_eq := by
    have hflat : dartEnds (platRows n W) =
        (dartEnds (W.map (letterRow n) ++ [List.replicate n .min])).map bump := by
      rw [platRows, dartEnds_cons, dartEnds_replicate rfl, List.nil_append]
    have hturn : ∀ (e : Elementary) (m : ℕ), e.isCross = false → dartEnds [sliceRow 0 e m] = [] :=
      fun e m he => by
        have hid : Elementary.id.isCross = false := rfl
        rw [← List.length_eq_zero_iff, length_dartEnds]
        simp [sliceRow, List.countP_replicate, he, hid]
    have hcups : dartEnds ((List.range n).reverse.map fun i => sliceRow 0 .min (2 * i)) = [] := by
      have := dartEnds_append ((List.range n).reverse.map fun i => sliceRow 0 .min (2 * i)) []
        (by simpa using fun i _ => hturn .min (2 * i) rfl)
      rwa [List.append_nil] at this
    rw [tallRows, dartEnds_append _ _ (by simpa using fun i _ => hturn .max (2 * i) rfl),
      dartEnds_letters W hcups, ← dartEnds_letters W (dartEnds_replicate (e := .min) rfl n), hflat,
      List.map_map]
    refine List.map_congr_left fun g hg => ?_
    have hm : bump g ∈ dartEnds (platRows n W) := hflat ▸ List.mem_map_of_mem hg
    obtain ⟨h1, h2⟩ := mem_dartEnds_iff.1 hm
    obtain ⟨j, b, a⟩ := g
    rw [bump, isEnd_platRows_iff] at h1
    have hj : j < W.length := by
      by_contra hj
      cases b
      · simp only [if_false, Bool.false_eq_true] at h1
        omega
      · obtain rfl : j = W.length := by
          simp only [if_true] at h1
          omega
        rw [bump, (turnRow_spec (b := true) rfl (getElem?_platRows_last W) h1.2).2.1] at h2
        exact Bool.false_ne_true h2
    rw [Function.comp_apply, bump, lift_letter hj, List.length_map, List.length_range, add_comm]
  isNegEnd_lift := by
    rintro ⟨j, b, a⟩ hg
    rw [isEnd_platRows_iff] at hg
    have h2 := Nat.mod_lt a two_pos
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · cases b
      · rw [isNegEnd_eq_false (turnRow_spec (b := false) rfl (getElem?_platRows_zero W) hg.2).2.1,
          isNegEnd_eq_false]
        exact ((sliceRow_spec (getElem?_tallRows_cap W (by omega)) false).2.1 _ h2).1
      · simp at hg
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rcases lt_or_ge c W.length with hc | hc
    · rw [lift_letter hc, isNegEnd, isNegEnd, pieceAt, pieceAt, layer_tallRows_letter W hc]
    · cases b
      · simp only [if_false, Bool.false_eq_true] at hg
        omega
      · obtain rfl : c = W.length := by
          simp only [if_true] at hg
          omega
        rw [isNegEnd_eq_false (turnRow_spec (b := true) rfl (getElem?_platRows_last W) hg.2).2.1,
          isNegEnd_eq_false]
        rw [lift, if_neg (Nat.not_succ_le_self _)]
        exact ((sliceRow_spec (getElem?_tallRows_cup W (by omega)) true).2.1 _ h2).1

/-- **The slab word of a plat draws the plat closure**: the link diagram read off the picture of
the slabs, from the top down and without the directions, is up to relabelling the plat closure of
the word. -/
theorem iso_platClosure : (toPD ((platSlabs W).reverse.map slabRow)).Iso (platClosure n W) := by
  rw [map_slabRow_platSlabs]
  have h : ((List.finRange W.length).map fun c => (c, (3 : ZMod 4))).map Prod.fst =
      List.finRange W.length := by
    rw [List.map_map]
    exact List.map_id _
  exact (isStretch_tallRows W).iso_toPD (isSliced_platRows W) (isSliced_tallRows W)
    (isLabelling_endLabel W) (h.symm ▸ List.nodup_finRange _)
    (fun c => h.symm ▸ List.mem_finRange c) (length_freeLeaders W)

end Published3.Links.PlatSlabs
