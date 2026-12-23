/-
Erasing the first letters of a braid word in its plat closure.
-/
import Canon.Lemmas.Braid.PlatMoves.Through
import Canon.Lemmas.Braid.PlatOrientation
import Canon.Lemmas.Links3.Diagram.EraseTwice

/-!
# Erasing the first letters of a braid word in its plat closure

Let `t` be a braid word on `2n` strands that carries the pairs of positions joined by the caps to
such pairs. If the strands of the plat closure of `t ++ v` are pulled straight through the crossings
of `t`, the result is the plat closure of `v`.

## Main result

* `Braid.PlatModel.erasesVia_tail`: the crossings of `t` are erased.
-/

namespace Braid.PlatModel

open Diagram

variable {n : ℕ}

section Through

variable (W : List (Fin (2 * n - 1) × Bool))

/-- The strand that passes the letter at a level on its way down. -/
theorem throughStep_down {l : ℕ} (hl : l < W.length) (p : ℕ) :
    throughStep W (l, p, true) = (l + 1, Equiv.swap W[l].1.val (W[l].1.val + 1) p, true) := by
  by_cases h1 : p = W[l].1.val
  · subst h1
    rw [Equiv.swap_apply_left]
    have h := throughStep_platDart W (⟨l, hl⟩, 2)
    rw [platDart_two] at h
    exact h
  by_cases h2 : p = W[l].1.val + 1
  · subst h2
    rw [Equiv.swap_apply_right]
    have h := throughStep_platDart W (⟨l, hl⟩, 1)
    rw [platDart_one] at h
    exact h
  · rw [throughStep_of_not_isDart W, platStep_of_lt W hl, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [platIsDart_true, platTouches, List.getElem?_eq_getElem hl]
    simp [h1, h2]

/-- The strand that passes the letter at a level on its way up. -/
theorem throughStep_up {l : ℕ} (hl : l < W.length) (p : ℕ) :
    throughStep W (l + 1, p, false) = (l, Equiv.swap W[l].1.val (W[l].1.val + 1) p, false) := by
  by_cases h1 : p = W[l].1.val
  · subst h1
    rw [Equiv.swap_apply_left]
    have h := throughStep_platDart W (⟨l, hl⟩, 3)
    rw [platDart_three] at h
    exact h
  by_cases h2 : p = W[l].1.val + 1
  · subst h2
    rw [Equiv.swap_apply_right]
    have h := throughStep_platDart W (⟨l, hl⟩, 0)
    rw [platDart_zero] at h
    exact h
  · rw [throughStep_of_not_isDart W, platStep_succ_false, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [platIsDart_succ_false, platTouches, List.getElem?_eq_getElem hl]
    simp [h1, h2]

/-- The walk that passes straight through the crossings of a list gets from one half-edge to another
and meets no end of another crossing before. -/
def Passes (cs : List (Fin W.length)) (x y : ℕ × ℕ × Bool) : Prop :=
  ∃ m, (∀ j < m, isOuterDart W cs ((throughStep W)^[j] x) = false) ∧ (throughStep W)^[m] x = y

variable {W} {cs : List (Fin W.length)} {x y z : ℕ × ℕ × Bool}

/-- No step at all. -/
theorem Passes.refl (x : ℕ × ℕ × Bool) : Passes W cs x x :=
  ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩

/-- One more step at the beginning, from a half-edge that is no end of another crossing. -/
theorem Passes.head (hx : isOuterDart W cs x = false) (h : Passes W cs (throughStep W x) y) :
    Passes W cs x y := by
  obtain ⟨m, h1, h2⟩ := h
  refine ⟨m + 1, fun j hj => ?_, h2⟩
  cases j with
  | zero => exact hx
  | succ j => exact h1 j (by omega)

/-- Two walks one after the other. -/
theorem Passes.trans (h : Passes W cs x y) (h' : Passes W cs y z) : Passes W cs x z := by
  obtain ⟨m, h1, h2⟩ := h
  induction m generalizing x with
  | zero =>
    obtain rfl : x = y := h2
    exact h'
  | succ m ih => exact .head (h1 0 (by omega)) (ih (fun j hj => h1 (j + 1) (by omega)) h2)

end Through

variable {t v : List (Fin (2 * n - 1) × Bool)} {cs : List (Fin (t ++ v).length)}

/-- The half-edges next to the first letters are no ends of other crossings. -/
theorem isOuterDart_eq_false (hcs : ∀ c, c ∈ cs ↔ c.val < t.length) {l p : ℕ} {s : Bool}
    (h : l < t.length ∨ l = t.length ∧ s = false) : isOuterDart (t ++ v) cs (l, p, s) = false := by
  by_cases hd : platIsDart (t ++ v) (l, p, s) = true
  · obtain ⟨hlt, -⟩ := exists_platDart_platSlot (t ++ v) hd
    unfold isOuterDart
    rw [hd, Bool.true_and, decide_eq_false_iff_not]
    refine fun hall => hall ⟨_, hlt⟩ ((hcs _).2 ?_) rfl
    cases s
    · have : l ≠ 0 := fun h0 => by
        subst h0
        exact Bool.noConfusion hd
      change l - 1 < t.length
      omega
    · change l < t.length
      simpa using h
  · exact isOuterDart_of_not_isDart _ (by simpa using hd)

/-- The first letters of a word. -/
theorem getElem_append_val {l : ℕ} (hl : l < t.length) (h : l < (t ++ v).length) :
    (t ++ v)[l] = t[l] := List.getElem_append_left hl

/-- From below the first letters the strands pass straight up to the top. -/
theorem passes_up (hcs : ∀ c, c ∈ cs ↔ c.val < t.length) {l : ℕ} (hl : l ≤ t.length) (p : ℕ) :
    Passes (t ++ v) cs (l, p, false)
      (0, platPerm ((t.take l).map fun x => x.1.val) p, false) := by
  induction l generalizing p with
  | zero => exact .refl _
  | succ l ih =>
    have h1 : l < (t ++ v).length := by simp; omega
    refine .head (isOuterDart_eq_false hcs (hl.lt_or_eq.imp_right fun h => ⟨h, rfl⟩)) ?_
    rw [throughStep_up _ h1, getElem_append_val (by omega),
      ← List.take_concat_get' t l (by omega), List.map_append, platPerm_append]
    simpa [platPerm] using ih (by omega) (Equiv.swap t[l].1.val (t[l].1.val + 1) p)

/-- From the top the strands pass straight down to the end of the first letters. -/
theorem passes_down (hcs : ∀ c, c ∈ cs ↔ c.val < t.length) {l : ℕ} (hl : l ≤ t.length) (p : ℕ) :
    Passes (t ++ v) cs (0, p, true)
      (l, (platPerm ((t.take l).map fun x => x.1.val))⁻¹ p, true) := by
  induction l with
  | zero => exact .refl _
  | succ l ih =>
    have h1 : l < (t ++ v).length := by simp; omega
    refine (ih (by omega)).trans (.head (isOuterDart_eq_false hcs (by omega)) ?_)
    rw [throughStep_down _ h1, getElem_append_val (by omega),
      ← List.take_concat_get' t l (by omega), List.map_append, platPerm_append]
    simpa [platPerm] using Passes.refl _

/-- **Passing over the top.** If the word `t` carries partner positions to partner positions, then
the strands that run up through its letters, over a cap and down again come back at the partner
position. -/
theorem passes_top (hcs : ∀ c, c ∈ cs ↔ c.val < t.length)
    (ht : ∀ p, platPerm (t.map fun x => x.1.val) (platMate p) =
      platMate (platPerm (t.map fun x => x.1.val) p)) (p : ℕ) :
    Passes (t ++ v) cs (t.length, p, false) (t.length, platMate p, true) := by
  have h1 := passes_up (v := v) hcs le_rfl p
  have h2 := passes_down (v := v) hcs le_rfl (platMate (platPerm (t.map fun x => x.1.val) p))
  rw [List.take_length] at h1 h2
  rw [← ht, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at h2
  have h0 : platIsDart (t ++ v) (0, platPerm (t.map fun x => x.1.val) p, false) = false := rfl
  refine h1.trans (.head (isOuterDart_of_not_isDart _ h0) ?_)
  rw [throughStep_of_not_isDart _ h0, platStep_false, if_neg (lt_irrefl _), ← ht]
  exact h2

/-- The crossing of the longer word that a crossing of its end `v` becomes. -/
def tail (t : List (Fin (2 * n - 1) × Bool)) {v : List (Fin (2 * n - 1) × Bool)}
    (x : Fin v.length) : Fin (t ++ v).length :=
  ⟨t.length + x.val, by simp⟩

/-- The letter at the crossing that a crossing of the end of a word becomes. -/
theorem get_tail (x : Fin v.length) : (t ++ v).get (tail t x) = v.get x := by
  simp [tail]

/-- The ends of the crossings of the end of a word, as half-edges of the picture of the word. -/
theorem platDart_tail (d : Fin v.length × ZMod 4) :
    platDart (t ++ v) (tail t d.1, d.2) =
      (t.length + (platDart v d).1, (platDart v d).2) := by
  obtain ⟨x, s⟩ := d
  have hg := get_tail (t := t) x
  have h4 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by revert s; decide
  rcases h4 with rfl | rfl | rfl | rfl
  · rw [platDart_zero, platDart_zero, hg]; rfl
  · rw [platDart_one, platDart_one, hg]; rfl
  · rw [platDart_two, platDart_two, hg]; rfl
  · rw [platDart_three, platDart_three, hg]; rfl

/-- The letters of the end of a word. -/
theorem platTouches_tail (l p : ℕ) : platTouches (t ++ v) (t.length + l) p = platTouches v l p := by
  rw [platTouches_append, if_neg (by omega), Nat.add_sub_cancel_left]

/-- The ends of the crossings of the end of a word are the ends of the crossings of that end. -/
theorem platIsDart_tail {l p : ℕ} {s : Bool} (h : l ≠ 0 ∨ s = true) :
    platIsDart (t ++ v) (t.length + l, p, s) = platIsDart v (l, p, s) := by
  cases s
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (h.resolve_right (by simp))
    rw [platIsDart_succ_false, ← platTouches_tail (t := t)]
    exact platIsDart_succ_false _ _ _
  · exact platTouches_tail l p

/-- **The arcs of the end of a word.** If `t` carries partner positions to partner positions, the
arcs of the plat closure of `t ++ v`, pulled straight through the crossings of `t`, are the arcs of
the plat closure of `v`. -/
theorem exits_tail (hcs : ∀ c, c ∈ cs ↔ c.val < t.length)
    (ht : ∀ p, platPerm (t.map fun x => x.1.val) (platMate p) =
      platMate (platPerm (t.map fun x => x.1.val) p)) (d : Fin v.length × ZMod 4) :
    (platClosure n (t ++ v)).Exits cs ((platClosure n (t ++ v)).edge (tail t d.1, d.2))
      (tail t ((platClosure n v).edge d).1, ((platClosure n v).edge d).2) := by
  refine exits_conj cs (fun d => (tail t d.1, d.2)) (fun d => by simp [hcs, tail])
    (fun y y' => y' = (t.length + y.1, y.2)) (fun d => ?_) ?_ ?_ d
  · rw [platDart_tail]
    rfl
  · rintro y _ rfl hy
    refine ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
    rintro d rfl
    exact platDart_tail d
  · rintro ⟨l, p, s⟩ _ rfl hy
    by_cases h : l ≠ 0 ∨ s = true
    · have hd := (platIsDart_tail (t := t) (p := p) h).trans hy
      refine ⟨1, fun j hj => ?_, ?_⟩
      · obtain rfl : j = 0 := by omega
        exact isOuterDart_of_not_isDart _ hd
      · change throughStep (t ++ v) (t.length + l, p, s) = _
        rw [throughStep_of_not_isDart _ hd]
        cases s
        · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (h.resolve_right (by simp))
          rw [platStep_succ_false]
          exact platStep_succ_false _ _ _
        · rw [platStep_true, platStep_true, List.length_append]
          by_cases hl : l < v.length
          · rw [if_pos hl, if_pos (by omega)]
            rfl
          · rw [if_neg hl, if_neg (by omega)]
    · push Not at h
      obtain ⟨rfl, h⟩ := h
      obtain rfl : s = false := by simpa using h
      exact passes_top hcs ht p

/-- A letter moves no position across the edges of the braid. -/
theorem swap_lt (x : Fin (2 * n - 1)) {p : ℕ} (hp : p < 2 * n) :
    Equiv.swap x.val (x.val + 1) p < 2 * n := by
  have := x.isLt
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- Inside the first letters every strand that runs down gets to their end. -/
theorem exists_passes_down (hcs : ∀ c, c ∈ cs ↔ c.val < t.length) {l : ℕ} (hl : l ≤ t.length)
    {p : ℕ} (hp : p < 2 * n) :
    ∃ q < 2 * n, Passes (t ++ v) cs (l, p, true) (t.length, q, true) := by
  induction hl using Nat.decreasingInduction generalizing p with
  | self => exact ⟨p, hp, .refl _⟩
  | of_succ l hl ih =>
    have h1 : l < (t ++ v).length := by simp; omega
    obtain ⟨q, hq, h⟩ := ih (swap_lt (t ++ v)[l].1 hp)
    refine ⟨q, hq, .head (isOuterDart_eq_false hcs (Or.inl hl)) ?_⟩
    rwa [throughStep_down _ h1]

/-- Inside the first letters every strand that runs up gets over a cap to their end. -/
theorem exists_passes_up (hcs : ∀ c, c ∈ cs ↔ c.val < t.length) {l : ℕ} (hl : l ≤ t.length)
    {p : ℕ} (hp : p < 2 * n) :
    ∃ q < 2 * n, Passes (t ++ v) cs (l, p, false) (t.length, q, true) := by
  induction l generalizing p with
  | zero =>
    have h0 : platIsDart (t ++ v) (0, p, false) = false := rfl
    obtain ⟨q, hq, h⟩ := exists_passes_down (v := v) hcs (Nat.zero_le _) (platMate_lt hp)
    refine ⟨q, hq, .head (isOuterDart_of_not_isDart _ h0) ?_⟩
    rwa [throughStep_of_not_isDart _ h0, platStep_false, if_neg (lt_irrefl _)]
  | succ l ih =>
    have h1 : l < (t ++ v).length := by simp; omega
    obtain ⟨q, hq, h⟩ := ih (by omega) (swap_lt (t ++ v)[l].1 hp)
    refine ⟨q, hq, .head
      (isOuterDart_eq_false hcs (hl.lt_or_eq.imp_right fun h => ⟨h, rfl⟩)) ?_⟩
    rwa [throughStep_up _ h1]

/-- From the end of the first letters a strand runs down to the first letter that touches it. -/
theorem exists_passes_tail {p : ℕ} (h : ∃ l, platTouches v l p = true) :
    ∃ d : Fin (t ++ v).length × ZMod 4, t.length ≤ d.1.val ∧
      Passes (t ++ v) cs (t.length, p, true) (platDart (t ++ v) d) := by
  classical
  have h1 : ∀ l ≤ Nat.find h,
      Passes (t ++ v) cs (t.length, p, true) (t.length + l, p, true) := fun l => by
    induction l with
    | zero => exact fun _ => .refl _
    | succ l ih =>
      intro hl
      have h2 : platTouches v l p = false := by simpa using Nat.find_min h (m := l) (by omega)
      have h3 : platIsDart (t ++ v) (t.length + l, p, true) = false :=
        (platTouches_tail l p).trans h2
      have h4 : l < v.length := by
        by_contra h5
        have h6 := Nat.find_spec h
        rw [platTouches, List.getElem?_eq_none (by omega)] at h6
        exact Bool.noConfusion h6
      refine (ih (by omega)).trans (.head (isOuterDart_of_not_isDart _ h3) ?_)
      rw [throughStep_of_not_isDart _ h3, platStep_of_lt _ (by simp; omega)]
      exact .refl _
  obtain ⟨hlt, hd⟩ := exists_platDart_platSlot (t ++ v)
    (x := (t.length + Nat.find h, p, true)) ((platTouches_tail _ p).trans (Nat.find_spec h))
  exact ⟨_, Nat.le_add_right _ _, hd ▸ h1 _ le_rfl⟩

/-- From every end of a crossing of the first letters the strand arrives at another crossing. -/
theorem exists_exits_tail (hcs : ∀ c, c ∈ cs ↔ c.val < t.length)
    (hv : ∀ p < 2 * n, ∃ l, platTouches v l p = true) {d : Fin (t ++ v).length × ZMod 4}
    (hd : d.1 ∈ cs) :
    ∃ d', (platClosure n (t ++ v)).Exits cs ((platClosure n (t ++ v)).edge d) d' := by
  have hlt := (hcs _).1 hd
  have hq : ∃ q < 2 * n,
      Passes (t ++ v) cs (platFlip (platDart (t ++ v) d)) (t.length, q, true) := by
    obtain ⟨c, s⟩ := d
    have hc := ((t ++ v).get c).1.isLt
    have h4 : ∀ s : ZMod 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by decide
    rcases h4 s with rfl | rfl | rfl | rfl
    · exact exists_passes_down hcs (p := ((t ++ v).get c).1.val + 1) hlt (by omega)
    · exact exists_passes_up hcs (p := ((t ++ v).get c).1.val + 1) hlt.le (by omega)
    · exact exists_passes_up hcs (p := ((t ++ v).get c).1.val) hlt.le (by omega)
    · exact exists_passes_down hcs (p := ((t ++ v).get c).1.val) hlt (by omega)
  obtain ⟨q, hq, h⟩ := hq
  obtain ⟨d', hd', h'⟩ := exists_passes_tail (cs := cs) (hv q hq)
  obtain ⟨k, hmin, hk⟩ := h.trans h'
  exact ⟨d', exits_of_walk _ cs k d d' (fun h => by have := (hcs _).1 h; omega) hk hmin⟩

/-- If every position is touched by a letter, the plat closure has no component without
crossings. -/
theorem loops_eq_zero {w : List (Fin (2 * n - 1) × Bool)}
    (hw : ∀ p < 2 * n, ∃ l, platTouches w l p = true) : (platClosure n w).loops = 0 := by
  refine List.length_eq_zero_iff.2 (List.filter_eq_nil_iff.2 fun k hk h => ?_)
  obtain ⟨l, hl⟩ := hw (2 * k) (by have := List.mem_range.1 hk; omega)
  unfold platTouches at hl
  cases hx : w[l]? with
  | none =>
    rw [hx] at hl
    exact Bool.noConfusion hl
  | some x =>
    rw [hx] at hl
    have h1 := List.all_eq_true.1 h x (List.mem_of_getElem? hx)
    simp at hl h1
    omega

/-- **Erasing the first letters.** Let the word `t` carry partner positions to partner positions,
and let every position be touched by a letter of `v`. Then the plat closure of `v` is that of
`t ++ v` with the crossings of `t` erased. -/
theorem erasesVia_tail (hnd : cs.Nodup) (hcs : ∀ c, c ∈ cs ↔ c.val < t.length)
    (ht : ∀ p, platPerm (t.map fun x => x.1.val) (platMate p) =
      platMate (platPerm (t.map fun x => x.1.val) p))
    (hv : ∀ p < 2 * n, ∃ l, platTouches v l p = true) :
    (platClosure n (t ++ v)).ErasesVia cs (platClosure n v) (tail t) fun _ => 0 := by
  have hclosed : (platClosure n (t ++ v)).closedStrands cs = 0 :=
    PD.closedStrands_eq_zero hnd fun c hc i => exists_exits_tail hcs hv (d := (c, i)) hc
  have hw : ∀ p < 2 * n, ∃ l, platTouches (t ++ v) l p = true := fun p hp => by
    obtain ⟨l, hl⟩ := hv p hp
    exact ⟨t.length + l, (platTouches_tail l p).trans hl⟩
  refine ⟨by rw [loops_eq_zero hv, loops_eq_zero hw, hclosed], fun x y h => ?_, fun b => ?_,
    fun x i => ?_, fun x i => ?_⟩
  · have := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel this)
  · refine (hcs b).trans ⟨fun hb x hx => ?_, fun hb => ?_⟩
    · have := congrArg Fin.val hx
      change t.length + x.val = b.val at this
      omega
    · by_contra hlt
      have h1 : b.val < t.length + v.length := b.isLt.trans_eq List.length_append
      exact hb ⟨b.val - t.length, by change _ < v.length; omega⟩
        (Fin.ext (Nat.add_sub_cancel' (not_lt.1 hlt)))
  · simp only [add_zero]
    exact PD.straightened_eq_of_exits hnd (fun h => absurd ((hcs _).1 h) (by simp [tail]))
      (exits_tail hcs ht (x, i))
  · rw [add_zero]
    exact congrArg (fun y : Fin (2 * n - 1) × Bool => decide (i = 1 ∨ i = 3) == y.2)
      (get_tail (t := t) (v := v) x)

end Braid.PlatModel
