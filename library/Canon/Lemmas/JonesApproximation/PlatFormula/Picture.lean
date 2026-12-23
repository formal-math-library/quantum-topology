import Canon.Lemmas.Braid.PlatMoves.CancelWalks
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.TemperleyLieb.ClosureCircles
import Canon.Lemmas.JonesApproximation.PlatFormula.StrandContraction

/-!
# The smoothed picture of a plat closure

The picture of the plat closure of a braid word on `2n` strands is cut by horizontal lines, one
above each letter and one below the word; its half-edges are the germs of curve at the points of
the lines (`Braid.PlatModel.platPoints`). When every crossing is smoothed, horizontally or
vertically, each half-edge begins a piece of curve without crossings: a vertical segment between
two lines, a cap above the first line, a cup below the last line, or one of the two arcs that
replace a crossing.

## Main definitions

* `Braid.PlatModel.smoothAcross w hz`: the other end of the piece of curve that begins at a
  half-edge, when the crossing at the level `l` is smoothed horizontally if `hz l` is true and
  vertically otherwise.
* `Braid.PlatModel.horizontal w s`: the levels that a state `s` of the plat closure smooths
  horizontally.
* `Braid.PlatModel.PlatPoint w`, `PlatPoint.across`, `PlatPoint.flip`: the half-edges as a finite
  type with its two involutions.

## Main statements

* `Braid.PlatModel.numCircles_across_flip`: the closed curves of the smoothed picture are as
  many as the circles of the state of the plat closure.
-/

namespace Braid.PlatModel

variable {n : ℕ} (w : List (Fin (2 * n - 1) × Bool)) (hz : ℕ → Bool)

/-- The other end of the piece of curve that begins at a half-edge of the smoothed picture of a
plat closure. The crossing of the letter at the level `l` is smoothed horizontally if `hz l` is
true: its two upper ends are joined, and its two lower ends are joined. Otherwise it is smoothed
vertically: the upper end and the lower end on each side are joined. Away from the crossings the
pieces are the vertical segments, the caps and the cups of the plat closure. -/
def smoothAcross : ℕ × ℕ × Bool → ℕ × ℕ × Bool
  | (l, p, true) =>
    match w[l]? with
    | some x =>
      if hz l = true ∧ p = x.1.val then (l, p + 1, true)
      else if hz l = true ∧ p = x.1.val + 1 then (l, p - 1, true)
      else (l + 1, p, false)
    | none => (l, platMate p, true)
  | (l, p, false) =>
    match l with
    | 0 => (0, platMate p, false)
    | l + 1 =>
      match w[l]? with
      | some x =>
        if hz l = true ∧ p = x.1.val then (l + 1, p + 1, false)
        else if hz l = true ∧ p = x.1.val + 1 then (l + 1, p - 1, false)
        else (l, p, true)
      | none => (l, p, true)

/-- The piece of curve below a line that lies above a letter. -/
theorem smoothAcross_below {l : ℕ} (hl : l < w.length) (p : ℕ) :
    smoothAcross w hz (l, p, true) =
      if hz l = true ∧ p = (w[l]).1.val then (l, p + 1, true)
      else if hz l = true ∧ p = (w[l]).1.val + 1 then (l, p - 1, true)
      else (l + 1, p, false) := by
  simp only [smoothAcross, List.getElem?_eq_getElem hl]

/-- The piece of curve below the last line is a cup. -/
theorem smoothAcross_cup {l : ℕ} (hl : w.length ≤ l) (p : ℕ) :
    smoothAcross w hz (l, p, true) = (l, platMate p, true) := by
  simp only [smoothAcross, List.getElem?_eq_none hl]

/-- The piece of curve above the first line is a cap. -/
theorem smoothAcross_cap (p : ℕ) : smoothAcross w hz (0, p, false) = (0, platMate p, false) :=
  rfl

/-- The piece of curve above a line that lies below a letter. -/
theorem smoothAcross_above {l : ℕ} (hl : l < w.length) (p : ℕ) :
    smoothAcross w hz (l + 1, p, false) =
      if hz l = true ∧ p = (w[l]).1.val then (l + 1, p + 1, false)
      else if hz l = true ∧ p = (w[l]).1.val + 1 then (l + 1, p - 1, false)
      else (l, p, true) := by
  simp only [smoothAcross, List.getElem?_eq_getElem hl]

/-- The letter at a level of the word crosses its own two positions only. -/
theorem platTouches_getElem {l : ℕ} (hl : l < w.length) (p : ℕ) :
    platTouches w l p = (p == (w[l]).1.val || p == (w[l]).1.val + 1) :=
  platTouches_eq w ⟨l, hl⟩ p

/-- The pieces of curve of the smoothed picture join half-edges of the picture. -/
theorem smoothAcross_mem {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w) :
    smoothAcross w hz x ∈ platPoints w := by
  obtain ⟨l, p, s⟩ := x
  rw [mem_platPoints] at hx
  obtain ⟨h1, h2⟩ := hx
  simp only at h1 h2
  have hm := platMate_lt h2
  cases s
  · cases l with
    | zero => exact mk_mem_platPoints w _ h1 hm
    | succ l =>
      have hl : l < w.length := by omega
      have hi := (w[l]).1.isLt
      rw [smoothAcross_above w hz hl]
      split_ifs with h3 h4
      · exact mk_mem_platPoints w _ h1 (by omega)
      · exact mk_mem_platPoints w _ h1 (by omega)
      · exact mk_mem_platPoints w _ (by omega) h2
  · by_cases hl : l < w.length
    · have hi := (w[l]).1.isLt
      rw [smoothAcross_below w hz hl]
      split_ifs with h3 h4
      · exact mk_mem_platPoints w _ h1 (by omega)
      · exact mk_mem_platPoints w _ h1 (by omega)
      · exact mk_mem_platPoints w _ (by omega) h2
    · rw [smoothAcross_cup w hz (by omega)]
      exact mk_mem_platPoints w _ h1 hm

/-- Every piece of curve of the smoothed picture leads back from its other end. -/
theorem smoothAcross_smoothAcross {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w) :
    smoothAcross w hz (smoothAcross w hz x) = x := by
  obtain ⟨l, p, s⟩ := x
  rw [mem_platPoints] at hx
  obtain ⟨h1, h2⟩ := hx
  simp only at h1 h2
  cases s
  · cases l with
    | zero => rw [smoothAcross_cap, smoothAcross_cap, platMate_platMate]
    | succ l =>
      have hl : l < w.length := by omega
      rw [smoothAcross_above w hz hl]
      split_ifs with h3 h4
      · rw [smoothAcross_above w hz hl, if_neg (by omega), if_pos ⟨h3.1, by omega⟩,
          Nat.add_sub_cancel]
      · rw [smoothAcross_above w hz hl, if_pos ⟨h4.1, by omega⟩]
        have : p - 1 + 1 = p := by omega
        rw [this]
      · rw [smoothAcross_below w hz hl, if_neg h3, if_neg h4]
  · by_cases hl : l < w.length
    · rw [smoothAcross_below w hz hl]
      split_ifs with h3 h4
      · rw [smoothAcross_below w hz hl, if_neg (by omega), if_pos ⟨h3.1, by omega⟩,
          Nat.add_sub_cancel]
      · rw [smoothAcross_below w hz hl, if_pos ⟨h4.1, by omega⟩]
        have : p - 1 + 1 = p := by omega
        rw [this]
      · rw [smoothAcross_above w hz hl, if_neg h3, if_neg h4]
    · rw [smoothAcross_cup w hz (by omega), smoothAcross_cup w hz (by omega), platMate_platMate]

/-- Away from the ends of the crossings the pieces of curve of the smoothed picture are the
pieces of strand of the plat closure. -/
theorem smoothAcross_of_not_isDart {x : ℕ × ℕ × Bool} (hx : platIsDart w x = false) :
    smoothAcross w hz x = platAcross w x := by
  obtain ⟨l, p, s⟩ := x
  cases s
  · cases l with
    | zero => rfl
    | succ l =>
      rw [platIsDart_succ_false] at hx
      by_cases hl : l < w.length
      · rw [platTouches_getElem w hl] at hx
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hx
        rw [smoothAcross_above w hz hl, if_neg (fun h => hx.1 h.2), if_neg (fun h => hx.2 h.2)]
        simp [platAcross]
      · simp [smoothAcross, platAcross, List.getElem?_eq_none (not_lt.mp hl)]
  · rw [platIsDart_true] at hx
    by_cases hl : l < w.length
    · rw [platTouches_getElem w hl] at hx
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hx
      rw [smoothAcross_below w hz hl, if_neg (fun h => hx.1 h.2), if_neg (fun h => hx.2 h.2)]
      simp [platAcross, hl]
    · rw [smoothAcross_cup w hz (not_lt.mp hl)]
      simp [platAcross, hl]

/-! ### The ends of the crossings -/

/-- The levels that a state of the plat closure smooths horizontally: those at which the state
takes the value of the flag of the letter. -/
def horizontal (s : (platClosure n w).State) (l : ℕ) : Bool :=
  if h : l < w.length then s ⟨l, h⟩ == (w.get ⟨l, h⟩).2 else false

/-- A state smooths the level of a crossing horizontally exactly if it takes the value of the
flag of the letter there. -/
theorem horizontal_eq_true_iff (s : (platClosure n w).State) (c : Fin w.length) :
    horizontal w s c.val = true ↔ s c = (w.get c).2 := by
  unfold horizontal
  rw [dif_pos c.isLt]
  exact beq_iff_eq

/-- In the plat closure the strand through the ends `1` and `3` of the crossing of a letter is
the overcrossing exactly if the letter is a generator. -/
theorem oddOver_platClosure (c : Fin w.length) : (platClosure n w).oddOver c = (w.get c).2 := by
  change (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == (w.get c).2) = (w.get c).2
  cases (w.get c).2 <;> rfl

/-- The smoothing of a state of the plat closure at the crossing of a letter: where the state
takes the value of the flag of the letter the ends `0` and `3` are joined and the ends `1` and
`2`; elsewhere the ends `0` and `1` and the ends `2` and `3`. -/
theorem smooth_platClosure (s : (platClosure n w).State) (c : Fin w.length) (i : ZMod 4) :
    (platClosure n w).smooth s (c, i) =
      (c, if s c = (w.get c).2 then 3 - i else if i = 0 then 1 else if i = 1 then 0
        else if i = 2 then 3 else 2) := by
  have key : ∀ (b t : Bool) (i : ZMod 4),
      (if (decide (i = 1 ∨ i = 3) == b) = t then i + 1 else i - 1) =
        if t = b then 3 - i else if i = 0 then 1 else if i = 1 then 0
          else if i = 2 then 3 else 2 := by decide
  refine (Diagram.PD.smooth_apply (platClosure n w) s c i).trans (congrArg (Prod.mk c) ?_)
  rw [oddOver_platClosure]
  exact key _ _ i

/-- On the ends of the crossings the pieces of curve of the smoothed picture are the smoothing
arcs of the state. -/
theorem smoothAcross_platDart (s : (platClosure n w).State) (d : Fin w.length × ZMod 4) :
    smoothAcross w (horizontal w s) (platDart w d) =
      platDart w ((platClosure n w).smooth s d) := by
  obtain ⟨c, i⟩ := d
  have hc := c.isLt
  have hz := horizontal_eq_true_iff w s c
  have hget : w[c.val] = w.get c := rfl
  have e3 : (3 : ZMod 4) - 0 = 3 := by decide
  have e2 : (3 : ZMod 4) - 1 = 2 := by decide
  have e1 : (3 : ZMod 4) - 2 = 1 := by decide
  have e0 : (3 : ZMod 4) - 3 = 0 := by decide
  refine Eq.trans ?_ (congrArg (platDart w) (smooth_platClosure w s c i).symm)
  have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  by_cases h : s c = (w.get c).2
  · rw [if_pos h]
    rcases h4 with rfl | rfl | rfl | rfl
    · rw [e3, platDart_zero, platDart_three, smoothAcross_above w _ hc, hget,
        if_neg (fun h' => by have := h'.2; omega), if_pos ⟨hz.2 h, rfl⟩, Nat.add_sub_cancel]
    · rw [e2, platDart_one, platDart_two, smoothAcross_below w _ hc, hget,
        if_neg (fun h' => by have := h'.2; omega), if_pos ⟨hz.2 h, rfl⟩, Nat.add_sub_cancel]
    · rw [e1, platDart_two, platDart_one, smoothAcross_below w _ hc, hget,
        if_pos ⟨hz.2 h, rfl⟩]
    · rw [e0, platDart_three, platDart_zero, smoothAcross_above w _ hc, hget,
        if_pos ⟨hz.2 h, rfl⟩]
  · rw [if_neg h]
    have hz' : ¬ horizontal w s c.val = true := fun h' => h (hz.1 h')
    rcases h4 with rfl | rfl | rfl | rfl
    · rw [if_pos rfl, platDart_zero, platDart_one, smoothAcross_above w _ hc,
        if_neg (fun h' => hz' h'.1), if_neg (fun h' => hz' h'.1)]
    · rw [if_neg (by decide), if_pos rfl, platDart_one, platDart_zero, smoothAcross_below w _ hc,
        if_neg (fun h' => hz' h'.1), if_neg (fun h' => hz' h'.1)]
    · rw [if_neg (by decide), if_neg (by decide), if_pos rfl, platDart_two, platDart_three,
        smoothAcross_below w _ hc, if_neg (fun h' => hz' h'.1), if_neg (fun h' => hz' h'.1)]
    · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), platDart_three,
        platDart_two, smoothAcross_above w _ hc, if_neg (fun h' => hz' h'.1),
        if_neg (fun h' => hz' h'.1)]

/-! ### The half-edges as a finite type -/

/-- The half-edges of the picture of the plat closure of `w`, as a finite type. -/
abbrev PlatPoint : Type :=
  {x : ℕ × ℕ × Bool // x ∈ platPoints w}

namespace PlatPoint

variable {w}

/-- The other end of the piece of curve of the smoothed picture that begins at a half-edge. -/
def across (hz : ℕ → Bool) (x : PlatPoint w) : PlatPoint w :=
  ⟨smoothAcross w hz x.1, smoothAcross_mem w hz x.2⟩

/-- The half-edge at the same point on the other side of the line. -/
def flip (x : PlatPoint w) : PlatPoint w :=
  ⟨platFlip x.1, platFlip_mem w x.2⟩

/-- An end of a crossing, as a half-edge of the picture. -/
def ofDart (d : Fin w.length × ZMod 4) : PlatPoint w :=
  ⟨platDart w d, (platDart_spec w d).1⟩

/-- A piece of curve of the smoothed picture leads back from its other end. -/
theorem across_across (hz : ℕ → Bool) (x : PlatPoint w) : across hz (across hz x) = x :=
  Subtype.ext (smoothAcross_smoothAcross w hz x.2)

/-- Passing to the other side of a line twice leads back. -/
theorem flip_flip (x : PlatPoint w) : flip (flip x) = x :=
  Subtype.ext (platFlip_platFlip x.1)

/-- Different ends of crossings are different half-edges. -/
theorem ofDart_injective : Function.Injective (ofDart (w := w)) := fun _ _ h =>
  platDart_injective w (congrArg Subtype.val h)

/-- The half-edges that are ends of crossings. -/
theorem mem_range_ofDart_iff (x : PlatPoint w) :
    x ∈ Set.range (ofDart (w := w)) ↔ platIsDart w x.1 = true := by
  constructor
  · rintro ⟨d, rfl⟩
    exact (platDart_spec w d).2.1
  · intro h
    obtain ⟨hlt, hd⟩ := exists_platDart_platSlot w h
    exact ⟨_, Subtype.ext hd⟩

/-- On the ends of the crossings the pieces of curve of the smoothed picture are the smoothing
arcs of the state. -/
theorem across_ofDart (s : (platClosure n w).State) (d : Fin w.length × ZMod 4) :
    across (horizontal w s) (ofDart d) = ofDart ((platClosure n w).smooth s d) :=
  Subtype.ext (smoothAcross_platDart w s d)

/-- As long as the walk along the strands of the plat closure meets no end of a crossing, it is
the walk through the smoothed picture. -/
theorem val_iterate (hz : ℕ → Bool) (x : PlatPoint w) (k : ℕ)
    (h : ∀ j < k, platIsDart w ((platStep w)^[j] x.1) = false) :
    ((fun y => flip (across hz y))^[k] x).1 = (platStep w)^[k] x.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change platFlip (smoothAcross w hz ((fun y => flip (across hz y))^[k] x).1) = _
    rw [ih fun j hj => h j (by omega), smoothAcross_of_not_isDart w hz (h k (by omega))]
    rfl

/-- The walk through the smoothed picture from the other side of an end of a crossing first
meets an end of a crossing at the other end of its arc in the plat closure. -/
theorem exists_iterate_eq_ofDart_edge (hz : ℕ → Bool) (d : Fin w.length × ZMod 4) :
    ∃ k, (fun y => flip (across hz y))^[k] (flip (ofDart d)) =
        ofDart ((platClosure n w).edge d) ∧
      ∀ j < k, (fun y => flip (across hz y))^[j] (flip (ofDart d)) ∉
        Set.range (ofDart (w := w)) := by
  obtain ⟨k, h1, -, h3⟩ := reach_edge w d
  refine ⟨k, Subtype.ext ?_, fun j hj => ?_⟩
  · exact (val_iterate hz (flip (ofDart d)) k h3).trans h1
  · rw [mem_range_ofDart_iff, val_iterate hz (flip (ofDart d)) j fun i hi => h3 i (by omega)]
    exact fun h => Bool.noConfusion ((h3 j hj).symm.trans h)

end PlatPoint

/-! ### The columns that no letter crosses -/

/-- No letter of the word crosses the column of the position `p` or the column of its partner
`platMate p`: the cap and the cup of this pair of positions make a closed curve without
crossings. -/
def IsFreeColumn (p : ℕ) : Prop :=
  ∀ t, platTouches w t p = false ∧ platTouches w t (platMate p) = false

variable {w}

/-- The partner of a free column is free. -/
theorem IsFreeColumn.platMate {p : ℕ} (h : IsFreeColumn w p) : IsFreeColumn w (platMate p) :=
  fun t => ⟨(h t).2, by rw [platMate_platMate]; exact (h t).1⟩

/-- The column of an end of a crossing is not free. -/
theorem not_isFreeColumn_of_isDart {l p : ℕ} {s : Bool} (h : platIsDart w (l, p, s) = true) :
    ¬ IsFreeColumn w p := by
  intro hf
  cases s
  · rw [platIsDart_false, Bool.and_eq_true] at h
    rw [(hf (l - 1)).1] at h
    exact Bool.noConfusion h.2
  · rw [platIsDart_true, (hf l).1] at h
    exact Bool.noConfusion h

/-- The partner of a position lies in the same pair of positions. -/
theorem platMate_div_two (p : ℕ) : platMate p / 2 = p / 2 := by
  unfold platMate
  split_ifs <;> omega

variable (w)

open Classical in
/-- The pair of positions of a half-edge if no letter crosses its columns, and nothing
otherwise. -/
noncomputable def freeLabel (x : PlatPoint w) : Option ℕ :=
  if IsFreeColumn w x.1.2.1 then some (x.1.2.1 / 2) else none

variable {w}

/-- A half-edge in a position whose column is not free has no label. -/
theorem freeLabel_of_not {x : PlatPoint w} (h : ¬ IsFreeColumn w x.1.2.1) :
    freeLabel w x = none :=
  if_neg h

/-- Two half-edges in the same position have the same label. -/
theorem freeLabel_congr {x y : PlatPoint w} (h : x.1.2.1 = y.1.2.1) :
    freeLabel w x = freeLabel w y := by
  unfold freeLabel
  rw [h]

/-- Two half-edges in partner positions have the same label. -/
theorem freeLabel_of_platMate {x y : PlatPoint w} (h : y.1.2.1 = platMate x.1.2.1) :
    freeLabel w x = freeLabel w y := by
  unfold freeLabel
  rw [h, platMate_div_two]
  by_cases hf : IsFreeColumn w x.1.2.1
  · rw [if_pos hf, if_pos hf.platMate]
  · rw [if_neg hf, if_neg fun hf' => hf (by have := hf'.platMate; rwa [platMate_platMate] at this)]

/-- An end of a crossing has no label. -/
theorem freeLabel_of_isDart {x : PlatPoint w} (h : platIsDart w x.1 = true) :
    freeLabel w x = none :=
  freeLabel_of_not (not_isFreeColumn_of_isDart (l := x.1.1) (s := x.1.2.2) h)

/-- The label is the same on the two sides of a line. -/
theorem freeLabel_flip (x : PlatPoint w) : freeLabel w x.flip = freeLabel w x :=
  freeLabel_congr rfl

/-- The label is the same at the two ends of a piece of curve of the smoothed picture. -/
theorem freeLabel_across (hz : ℕ → Bool) (x : PlatPoint w) :
    freeLabel w (x.across hz) = freeLabel w x := by
  obtain ⟨⟨l, p, s⟩, hx⟩ := x
  have hx' := (mem_platPoints w _).1 hx
  obtain ⟨h1, h2⟩ := hx'
  simp only at h1 h2
  -- the two ends of a horizontal smoothing arc are in columns that the letter crosses
  have key : ∀ (t : ℕ) (ht : t < w.length) (y y' : PlatPoint w),
      (y.1.2.1 = (w[t]).1.val ∨ y.1.2.1 = (w[t]).1.val + 1) →
      (y'.1.2.1 = (w[t]).1.val ∨ y'.1.2.1 = (w[t]).1.val + 1) →
      freeLabel w y' = freeLabel w y := by
    intro t ht y y' hy hy'
    have e : ∀ z : PlatPoint w, (z.1.2.1 = (w[t]).1.val ∨ z.1.2.1 = (w[t]).1.val + 1) →
        freeLabel w z = none := by
      intro z hz'
      refine freeLabel_of_not fun hf => ?_
      have h3 := (hf t).1
      rw [platTouches_getElem w ht] at h3
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h3
      omega
    rw [e y hy, e y' hy']
  cases s
  · cases l with
    | zero => exact (freeLabel_of_platMate (x := ⟨(0, p, false), hx⟩) rfl).symm
    | succ l =>
      have hl : l < w.length := by omega
      have e := smoothAcross_above w hz hl p
      split_ifs at e with h3 h4
      · exact key l hl _ _ (Or.inl h3.2) (Or.inr (by
          change (smoothAcross w hz (l + 1, p, false)).2.1 = _
          rw [e]
          simp only
          omega))
      · exact key l hl _ _ (Or.inr h4.2) (Or.inl (by
          change (smoothAcross w hz (l + 1, p, false)).2.1 = _
          rw [e]
          simp only
          omega))
      · exact freeLabel_congr (by
          change (smoothAcross w hz (l + 1, p, false)).2.1 = _
          rw [e])
  · by_cases hl : l < w.length
    · have e := smoothAcross_below w hz hl p
      split_ifs at e with h3 h4
      · exact key l hl _ _ (Or.inl h3.2) (Or.inr (by
          change (smoothAcross w hz (l, p, true)).2.1 = _
          rw [e]
          simp only
          omega))
      · exact key l hl _ _ (Or.inr h4.2) (Or.inl (by
          change (smoothAcross w hz (l, p, true)).2.1 = _
          rw [e]
          simp only
          omega))
      · exact freeLabel_congr (by
          change (smoothAcross w hz (l, p, true)).2.1 = _
          rw [e])
    · refine (freeLabel_of_platMate (x := ⟨(l, p, true), hx⟩) ?_).symm
      change (smoothAcross w hz (l, p, true)).2.1 = _
      rw [smoothAcross_cup w hz (not_lt.mp hl)]

/-- Half-edges on one closed curve of the smoothed picture have the same label. -/
theorem freeLabel_eq_of_rel (hz : ℕ → Bool) {x y : PlatPoint w}
    (h : (StateCircles.circleSetoid (PlatPoint.across hz) PlatPoint.flip).r x y) :
    freeLabel w x = freeLabel w y :=
  (StateCircles.forall_circleSetoid_iff _ _ (freeLabel w)).2
    ⟨freeLabel_across hz, freeLabel_flip⟩ x y h

/-! ### The closed curves without crossings -/

variable (w)

/-- The pairs of positions `2k`, `2k + 1` that no letter of the word crosses, in increasing
order. -/
def freePairs : List ℕ :=
  (List.range n).filter fun k =>
    w.all fun x => x.1.val + 1 != 2 * k && x.1.val != 2 * k && x.1.val != 2 * k + 1

variable {w}

/-- The pairs of positions that no letter crosses, in terms of the columns. -/
theorem mem_freePairs {k : ℕ} : k ∈ freePairs w ↔ k < n ∧ IsFreeColumn w (2 * k) := by
  unfold freePairs
  rw [List.mem_filter, List.mem_range,
    all_bne_iff_platTouches w (p := 2 * k) (q := 2 * k + 1) rfl]
  refine and_congr_right fun _ => ?_
  have hm : platMate (2 * k) = 2 * k + 1 := platMate_of_even (by omega)
  unfold IsFreeColumn
  rw [hm]
  constructor
  · rintro ⟨h1, h2⟩ t
    by_cases ht : t < w.length
    · exact ⟨h1 t ht, h2 t ht⟩
    · exact ⟨platTouches_of_le w (not_lt.mp ht) _, platTouches_of_le w (not_lt.mp ht) _⟩
  · intro h
    exact ⟨fun t _ => (h t).1, fun t _ => (h t).2⟩

variable (w)

/-- A half-edge on the closed curve of the `i`-th pair of positions that no letter crosses: the
one below the first line in the left position of the pair. -/
def freePoint (i : Fin (freePairs w).length) : PlatPoint w :=
  ⟨(0, 2 * (freePairs w).get i, true), mk_mem_platPoints w _ (Nat.zero_le _) (by
    have := (mem_freePairs.1 (List.get_mem (freePairs w) i)).1
    omega)⟩

variable {w}

/-- The label of the half-edge chosen on the closed curve of a pair that no letter crosses. -/
theorem freeLabel_freePoint (i : Fin (freePairs w).length) :
    freeLabel w (freePoint w i) = some ((freePairs w).get i) := by
  have h := (mem_freePairs.1 (List.get_mem (freePairs w) i)).2
  have e : (freePoint w i).1.2.1 = 2 * (freePairs w).get i := rfl
  unfold freeLabel
  rw [e, if_pos h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

/-- The walk through the smoothed picture from a half-edge of a pair that no letter crosses
meets no end of a crossing. -/
theorem iterate_freePoint_notMem (hz : ℕ → Bool) (i : Fin (freePairs w).length) (j : ℕ) :
    (fun y => PlatPoint.flip (PlatPoint.across hz y))^[j] (freePoint w i) ∉
      Set.range (PlatPoint.ofDart (w := w)) := by
  intro hmem
  rw [PlatPoint.mem_range_ofDart_iff] at hmem
  have h1 := freeLabel_eq_of_rel hz (StateCircles.rel_iterate (PlatPoint.across hz)
    PlatPoint.flip (freePoint w i) j)
  rw [freeLabel_freePoint, freeLabel_of_isDart hmem] at h1
  exact Option.some_ne_none _ h1

/-- The closed curves of different pairs that no letter crosses are different. -/
theorem freePoint_injective_of_rel (hz : ℕ → Bool) (i i' : Fin (freePairs w).length)
    (h : (StateCircles.circleSetoid (PlatPoint.across hz) PlatPoint.flip).r
      (freePoint w i) (freePoint w i')) : i = i' := by
  have h1 := freeLabel_eq_of_rel hz h
  rw [freeLabel_freePoint, freeLabel_freePoint] at h1
  exact (List.Nodup.get_inj_iff (List.Nodup.filter _ List.nodup_range)).1 (Option.some.inj h1)

/-- A half-edge from which the walk along the strands of the plat closure meets no end of a
crossing lies in a column that no letter crosses, and so does its partner. -/
theorem isFreeColumn_of_not_reach {l p : ℕ} {s : Bool} (hl : l ≤ w.length)
    (h : ∀ y, ¬ Reach w (l, p, s) y) : IsFreeColumn w p := by
  cases s
  · rcases reach_up_cases (w := w) (l := l) (l' := 0) p (Nat.zero_le _) with
      ⟨hf1, hr1⟩ | ⟨t, -, -, hr⟩
    · rcases reach_down_cases (w := w) (l := 0) (l' := w.length) (platMate p) (Nat.zero_le _)
        le_rfl with ⟨hf2, hr2⟩ | ⟨t, -, -, hr⟩
      · rcases reach_up_cases (w := w) (l := w.length) (l' := l) p hl with
          ⟨hf3, -⟩ | ⟨t, -, -, hr⟩
        · intro t
          refine ⟨?_, ?_⟩
          · by_cases ht : t < w.length
            · by_cases htl : t < l
              · exact hf1 t (Nat.zero_le _) htl
              · exact hf3 t (not_lt.mp htl) ht
            · exact platTouches_of_le w (not_lt.mp ht) _
          · by_cases ht : t < w.length
            · exact hf2 t (Nat.zero_le _) ht
            · exact platTouches_of_le w (not_lt.mp ht) _
        · refine absurd ?_ (h (t + 1, p, false))
          rw [hr1, reach_cap_iff, hr2, reach_cup_iff, platMate_platMate]
          exact (hr _).2 rfl
      · refine absurd ?_ (h (t, platMate p, true))
        rw [hr1, reach_cap_iff]
        exact (hr _).2 rfl
    · exact absurd ((hr _).2 rfl) (h _)
  · rcases reach_down_cases (w := w) (l := l) (l' := w.length) p hl le_rfl with
      ⟨hf1, hr1⟩ | ⟨t, -, -, hr⟩
    · rcases reach_up_cases (w := w) (l := w.length) (l' := 0) (platMate p) (Nat.zero_le _) with
        ⟨hf2, hr2⟩ | ⟨t, -, -, hr⟩
      · rcases reach_down_cases (w := w) (l := 0) (l' := l) p (Nat.zero_le _) hl with
          ⟨hf3, -⟩ | ⟨t, -, -, hr⟩
        · intro t
          refine ⟨?_, ?_⟩
          · by_cases ht : t < w.length
            · by_cases htl : t < l
              · exact hf3 t (Nat.zero_le _) htl
              · exact hf1 t (not_lt.mp htl) ht
            · exact platTouches_of_le w (not_lt.mp ht) _
          · by_cases ht : t < w.length
            · exact hf2 t (Nat.zero_le _) ht
            · exact platTouches_of_le w (not_lt.mp ht) _
        · refine absurd ?_ (h (t, p, true))
          rw [hr1, reach_cup_iff, hr2, reach_cap_iff, platMate_platMate]
          exact (hr _).2 rfl
      · refine absurd ?_ (h (t + 1, platMate p, false))
        rw [hr1, reach_cup_iff]
        exact (hr _).2 rfl
    · exact absurd ((hr _).2 rfl) (h _)

/-- In a column that no letter crosses, every half-edge lies on the closed curve of the
half-edge below the first line. -/
theorem rel_zero_of_forall_not_touches (hz : ℕ → Bool) {p : ℕ} (hp : p < 2 * n)
    (hf : ∀ t, platTouches w t p = false) (l : ℕ) (hl : l ≤ w.length) (s : Bool) :
    (StateCircles.circleSetoid (PlatPoint.across hz) PlatPoint.flip).r
      ⟨(l, p, s), mk_mem_platPoints w s hl hp⟩
      ⟨(0, p, true), mk_mem_platPoints w true (Nat.zero_le _) hp⟩ := by
  induction l generalizing s with
  | zero =>
    cases s
    · exact StateCircles.Contraction.rel_snd (PlatPoint.across hz) PlatPoint.flip
        ⟨(0, p, false), mk_mem_platPoints w false hl hp⟩
    · exact StateCircles.Contraction.rel_refl _ _ _
  | succ l ih =>
    have hd : platIsDart w (l + 1, p, false) = false := by
      rw [platIsDart_succ_false]
      exact hf l
    have e : smoothAcross w hz (l + 1, p, false) = (l, p, true) := by
      rw [smoothAcross_of_not_isDart w hz hd]
      simp [platAcross]
    have h1 : (StateCircles.circleSetoid (PlatPoint.across hz) PlatPoint.flip).r
        ⟨(l + 1, p, false), mk_mem_platPoints w false hl hp⟩
        ⟨(l, p, true), mk_mem_platPoints w true (by omega) hp⟩ := by
      have h2 := StateCircles.Contraction.rel_fst (PlatPoint.across hz) PlatPoint.flip
        ⟨(l + 1, p, false), mk_mem_platPoints w false hl hp⟩
      have e' : PlatPoint.across hz ⟨(l + 1, p, false), mk_mem_platPoints w false hl hp⟩ =
          ⟨(l, p, true), mk_mem_platPoints w true (by omega) hp⟩ := Subtype.ext e
      rwa [e'] at h2
    cases s
    · exact StateCircles.Contraction.rel_trans h1 (ih (by omega) true)
    · exact StateCircles.Contraction.rel_trans
        (StateCircles.Contraction.rel_snd (PlatPoint.across hz) PlatPoint.flip
          ⟨(l + 1, p, true), mk_mem_platPoints w true hl hp⟩)
        (StateCircles.Contraction.rel_trans h1 (ih (by omega) true))

/-- Below the first line, the half-edges in partner positions lie on one closed curve: they
are joined by a cap. -/
theorem rel_platMate (hz : ℕ → Bool) {p : ℕ} (hp : p < 2 * n) :
    (StateCircles.circleSetoid (PlatPoint.across hz) PlatPoint.flip).r
      (⟨(0, p, true), mk_mem_platPoints w true (Nat.zero_le _) hp⟩ : PlatPoint w)
      ⟨(0, platMate p, true), mk_mem_platPoints w true (Nat.zero_le _) (platMate_lt hp)⟩ := by
  have h1 := StateCircles.Contraction.rel_snd (PlatPoint.across hz) PlatPoint.flip
    (⟨(0, p, true), mk_mem_platPoints w true (Nat.zero_le _) hp⟩ : PlatPoint w)
  have h2 := StateCircles.Contraction.rel_fst (PlatPoint.across hz) PlatPoint.flip
    (⟨(0, p, false), mk_mem_platPoints w false (Nat.zero_le _) hp⟩ : PlatPoint w)
  have h3 := StateCircles.Contraction.rel_snd (PlatPoint.across hz) PlatPoint.flip
    (⟨(0, platMate p, false), mk_mem_platPoints w false (Nat.zero_le _) (platMate_lt hp)⟩ :
      PlatPoint w)
  exact StateCircles.Contraction.rel_trans h1 (StateCircles.Contraction.rel_trans h2 h3)

/-- A half-edge from which the walk through the smoothed picture meets no end of a crossing
lies on the closed curve of a pair of positions that no letter crosses. -/
theorem exists_rel_freePoint (hz : ℕ → Bool) (x : PlatPoint w)
    (hx : ∀ j, (fun y => PlatPoint.flip (PlatPoint.across hz y))^[j] x ∉
      Set.range (PlatPoint.ofDart (w := w))) :
    ∃ i, (StateCircles.circleSetoid (PlatPoint.across hz) PlatPoint.flip).r x
      (freePoint w i) := by
  have hno : ∀ y, ¬ Reach w x.1 y := by
    rintro y ⟨k, h1, h2, h3⟩
    apply hx k
    rw [PlatPoint.mem_range_ofDart_iff, PlatPoint.val_iterate hz x k h3, h1]
    exact h2
  obtain ⟨⟨l, p, s⟩, hmem⟩ := x
  obtain ⟨hl, hp⟩ := (mem_platPoints w _).1 hmem
  simp only at hl hp
  have hfree : IsFreeColumn w p := isFreeColumn_of_not_reach hl hno
  have h0 := rel_zero_of_forall_not_touches hz hp (fun t => (hfree t).1) l hl s
  rcases Nat.mod_two_eq_zero_or_one p with hpar | hpar
  · have hk : p / 2 ∈ freePairs w := mem_freePairs.2 ⟨by omega, by
      have e : 2 * (p / 2) = p := by omega
      rw [e]
      exact hfree⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hk
    refine ⟨i, ?_⟩
    have e : freePoint w i = ⟨(0, p, true), mk_mem_platPoints w true (Nat.zero_le _) hp⟩ := by
      refine Subtype.ext ?_
      change (0, 2 * (freePairs w).get i, true) = (0, p, true)
      rw [hi]
      have e : 2 * (p / 2) = p := by omega
      rw [e]
    rw [e]
    exact h0
  · have hm : platMate p = p - 1 := platMate_of_odd hpar
    have hk : p / 2 ∈ freePairs w := mem_freePairs.2 ⟨by omega, by
      have e : 2 * (p / 2) = platMate p := by omega
      rw [e]
      exact hfree.platMate⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hk
    refine ⟨i, ?_⟩
    have e : freePoint w i =
        ⟨(0, platMate p, true), mk_mem_platPoints w true (Nat.zero_le _) (platMate_lt hp)⟩ := by
      refine Subtype.ext ?_
      change (0, 2 * (freePairs w).get i, true) = (0, platMate p, true)
      rw [hi]
      have e : 2 * (p / 2) = platMate p := by omega
      rw [e]
    rw [e]
    exact StateCircles.Contraction.rel_trans h0 (rel_platMate hz hp)

/-- **The circles of a state of a plat closure, in the smoothed picture.** The closed curves of
the picture of the plat closure in which the crossings are smoothed as a state `s` prescribes
are as many as the circles of `s`. -/
theorem numCircles_across_flip (s : (platClosure n w).State) :
    StateCircles.numCircles (PlatPoint.across (w := w) (horizontal w s)) PlatPoint.flip =
      (platClosure n w).numCircles s := by
  rw [Diagram.PD.numCircles_eq]
  exact StateCircles.numCircles_eq_add_of_strands (PlatPoint.across (horizontal w s))
    PlatPoint.flip (platClosure n w).edge ((platClosure n w).smooth s) PlatPoint.ofDart
    PlatPoint.ofDart_injective (PlatPoint.across_across _) PlatPoint.flip_flip
    (PlatPoint.across_ofDart s) (PlatPoint.exists_iterate_eq_ofDart_edge _) (freePoint w)
    (iterate_freePoint_notMem _) (exists_rel_freePoint _) (freePoint_injective_of_rel _)

end Braid.PlatModel
