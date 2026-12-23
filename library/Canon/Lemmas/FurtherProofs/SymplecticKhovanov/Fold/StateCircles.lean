/-
The circles of the folded closure of a braid word are the circles of the states of its diagram.
-/
import Canon.Lemmas.Dowlin.DesignedCircles
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.ArcWord

/-!
# The circles of the folded closure of a braid word

The closure of a braid word is folded: above the line of the points there is a crossingless
matching, and for every state of the closure diagram there is one below.  Every point lies on an arc
of the diagram, and two points lie on one circle of the two matchings exactly when their arcs lie on
one circle of the state.

A point is described by the position and the height in the braid of the strand that runs through it.
Labels of the points that agree along the arcs of the matchings are labels of positions and heights
that agree along the strands.

## Main definitions

* `SymplecticKhovanov.ArcWord.resolve w S`: the word with the smoothings of the state `S`.

## Main results

* `SymplecticKhovanov.ArcWord.exists_edge`: the circles.
-/

open Braid Function

namespace SymplecticKhovanov.ArcWord

variable {n : ℕ}

theorem le_length_upper (w : List (Fin (n - 1) × Bool)) : n ≤ (upper (nest n 0) w).length :=
  (length_nest n 0).ge.trans (length_le_length_upper _ w)

theorem fits_upper_nest (w : List (Fin (n - 1) × Bool)) : Fits (upper (nest n 0) w) := by
  have h := fits_nest (q := n) (r := 0) (u := []) (Nat.zero_le _) trivial
  rw [List.append_nil] at h
  exact fits_upper h (by rw [length_nest]; omega) w

theorem fits_lower_nest (w : List (Fin (n - 1) × Bool)) : Fits (lower (nest n 0) w) :=
  fits_lower (fits_upper_nest []) (by have := le_length_upper (n := n) []; omega) w

theorem partner_lower_skip (u : List ℕ) (w : List (Fin (n - 1) × Bool))
    (x : Fin (n - 1) × Bool) (y : ℕ) : partner (lower u (w ++ [x])) (skip n (2 * (n - x.1)) y) =
      skip n (2 * (n - x.1)) (partner (lower u w) y) := by
  have h1 := x.1.isLt
  have h2 : x.2.toNat ≤ 1 := Bool.toNat_le x.2
  have h3 (z : ℕ) : skip n (2 * (n - x.1)) z =
      skip (2 * n - 2 - x.1 + x.2.toNat) 2 (skip n (2 * (n - 1 - x.1)) z) := by
    rw [skip_skip (by omega) (by omega)]
    congr 1
    omega
  rw [lower_concat, h3, h3]
  change cup _ _ _ = _
  rw [cup_skip, partner_nest_skip]

/-- The lower arcs along a strand that passes a letter. -/
theorem partner_lower_strand (u : List ℕ) (w : List (Fin (n - 1) × Bool))
    {x : Fin (n - 1) × Bool} {p : ℕ} (h1 : (x.1 : ℕ) ≤ p) (h2 : p < n)
    (h : x.2 = false → p ≠ x.1 ∧ p ≠ x.1 + 1) :
    partner (lower u (w ++ [x])) (2 * n - 1 - p) = p + 2 * (n - x.1) ∧
      partner (lower u (w ++ [x])) (p + 2 * (n - x.1)) = 2 * n - 1 - p := by
  obtain ⟨i, b⟩ := x
  dsimp only at *
  have hi := i.isLt
  have key : ∀ y, y = 2 * n - 1 - p ∨ y = p + 2 * (n - i) →
      partner (lower u (w ++ [(i, b)])) y = 4 * n - 2 * i - 1 - y := by
    intro y hy
    rw [lower_concat]
    change cup (2 * n - 2 - i + b.toNat) (partner (nest (n - 1 - i) n ++ lower u w)) y = _
    generalize hj : 2 * n - 2 - (i : ℕ) + b.toNat = j
    have hj' : (b = true ∧ j = 2 * n - 1 - i) ∨ (p ≠ i ∧ p ≠ i + 1 ∧ j = 2 * n - 2 - i) := by
      cases b with
      | true => exact Or.inl ⟨rfl, by rw [← hj, Bool.toNat_true]; omega⟩
      | false => exact Or.inr ⟨(h rfl).1, (h rfl).2, hj.symm⟩
    by_cases h4 : y = j ∨ y = j + 1
    · unfold cup
      split_ifs <;> omega
    · obtain ⟨z, rfl, h5, h6⟩ : ∃ z, skip j 2 z = y ∧ n ≤ z ∧ z < n + 2 * (n - 1 - i) := by
        refine ⟨if y < j then y else y - 2, ?_⟩
        unfold skip
        split_ifs <;> omega
      rw [cup_skip, partner_nest _ h5 h6]
      unfold skip at *
      split_ifs at * <;> omega
  rw [key _ (Or.inl rfl), key _ (Or.inr rfl)]
  omega

/-- The lower arcs at a crossing at which the strands turn back. -/
theorem partner_lower_turn (u : List ℕ) (w : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) :
    partner (lower u (w ++ [(i, false)])) (2 * n - 1 - i) = 2 * n - 1 - (i + 1) ∧
      partner (lower u (w ++ [(i, false)])) (2 * n - 1 - (i + 1)) = 2 * n - 1 - i ∧
      partner (lower u (w ++ [(i, false)])) (i + 2 * (n - i)) = i + 1 + 2 * (n - i) ∧
      partner (lower u (w ++ [(i, false)])) (i + 1 + 2 * (n - i)) = i + 2 * (n - i) := by
  have hi := i.isLt
  have key (y : ℕ) : partner (lower u (w ++ [(i, false)])) y =
      cup (2 * n - 2 - i) (partner (nest (n - 1 - i) n ++ lower u w)) y := by
    rw [lower_concat]
    rfl
  have old (y : ℕ) (h1 : n ≤ y) (h2 : y < n + 2 * (n - 1 - i)) (h3 : 2 * n - 2 - i ≤ y) :
      partner (lower u (w ++ [(i, false)])) (y + 2) =
        skip (2 * n - 2 - i) 2 (4 * n - 3 - 2 * i - y) := by
    rw [key, ← skip_of_le (r := 2 * n - 2 - i) h3, cup_skip, partner_nest _ h1 h2]
    congr 1
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key, cup, if_neg (by omega), if_pos (by omega)]
    omega
  · rw [key, cup, if_pos (by omega)]
    omega
  · rw [show (i : ℕ) + 2 * (n - i) = 2 * n - 2 - i + 2 by omega, old _ (by omega) (by omega) le_rfl,
      skip_of_le (by omega)]
    omega
  · rw [show (i : ℕ) + 1 + 2 * (n - i) = 2 * n - 1 - i + 2 by omega,
      old _ (by omega) (by omega) (by omega), skip_of_le (by omega)]
    omega

/-- The lower arcs join the ends of the strands to the closing arcs. -/
theorem partner_lower_of_lt (w : List (Fin (n - 1) × Bool)) {p : ℕ} (hp : p < n) :
    partner (lower (nest n 0) w) p = 2 * (upper (nest n 0) w).length - 1 - p := by
  induction w using List.reverseRecOn with
  | nil =>
    have h1 := length_nest n 0
    have h2 := partner_nest (q := n) (r := 0) [] (Nat.zero_le p) (by omega)
    rw [List.append_nil] at h2
    change partner (nest n 0) p = 2 * (nest n 0).length - 1 - p
    omega
  | append_singleton w x ih =>
    have h1 := partner_lower_skip (nest n 0) w x p
    have h2 := le_length_upper w
    rw [skip_of_lt hp, ih, skip_of_le (by omega)] at h1
    rw [h1, length_upper_concat]
    omega

/-- The position and the height at which the strand through the point `y` runs; the word is read
from its last letter. -/
def place : List (Fin (n - 1) × Bool) → ℕ → ℕ × ℕ
  | [], y => (if y < n then y else 2 * n - 1 - y, 0)
  | x :: w, y => if y < n then (y, w.length + 1) else
      if y < 2 * n - x.1 then (2 * n - 1 - y, w.length + 1) else place w (y - 2 * (n - x.1))

theorem place_of_lt (w : List (Fin (n - 1) × Bool)) {y : ℕ} (h : y < n) :
    place w y = (y, w.length) := by
  cases w <;> simp [place, h]

theorem place_snd_le (w : List (Fin (n - 1) × Bool)) (y : ℕ) : (place w y).2 ≤ w.length := by
  induction w generalizing y with
  | nil => simp [place]
  | cons x w ih =>
    have := ih (y - 2 * (n - x.1))
    simp only [place, List.length_cons]
    split_ifs
    exacts [le_rfl, le_rfl, this.trans (Nat.le_succ _)]

/-- The new points of a letter that lie below it. -/
theorem place_below (w : List (Fin (n - 1) × Bool)) {x : Fin (n - 1) × Bool} {p : ℕ}
    (h1 : (x.1 : ℕ) ≤ p) (h2 : p < n) : place (x :: w) (2 * n - 1 - p) = (p, w.length + 1) := by
  rw [place, if_neg (by omega), if_pos (by omega)]
  congr 1
  omega

/-- The old points after one more letter. -/
theorem place_add (w : List (Fin (n - 1) × Bool)) {x : Fin (n - 1) × Bool} {y : ℕ}
    (h : (x.1 : ℕ) ≤ y) : place (x :: w) (y + 2 * (n - x.1)) = place w y := by
  have hx := x.1.isLt
  rw [place, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

/-- The closing arcs begin at the height `0`. -/
theorem place_closing (w : List (Fin (n - 1) × Bool)) {p : ℕ} (hp : p < n) :
    place w.reverse (2 * (upper (nest n 0) w).length - 1 - p) = (p, 0) := by
  induction w using List.reverseRecOn with
  | nil =>
    have h1 := length_nest n 0
    change place [] (2 * (nest n 0).length - 1 - p) = _
    rw [place, if_neg (by omega)]
    congr 1
    omega
  | append_singleton w x ih =>
    have h2 := le_length_upper w
    have hx := x.1.isLt
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, length_upper_concat,
      show 2 * (n - x.1 + (upper (nest n 0) w).length) - 1 - p =
        2 * (upper (nest n 0) w).length - 1 - p + 2 * (n - x.1) by omega,
      place_add _ (by omega), ih]

variable {α : Type*}

/-- The labels `f` above and `g` below a letter agree along the strands. -/
def Passes (x : Fin (n - 1) × Bool) (f g : ℕ → α) : Prop :=
  (∀ p < n, (x.2 = false → p ≠ x.1 ∧ p ≠ x.1 + 1) → g p = f p) ∧
    (x.2 = false → f x.1 = f (x.1 + 1) ∧ g x.1 = g (x.1 + 1))

/-- The labels `Φ` of positions and heights agree along the strands of a word. -/
def Follows (w : List (Fin (n - 1) × Bool)) (Φ : ℕ → ℕ → α) : Prop :=
  ∀ t (h : t < w.length), Passes w[t] (fun p => Φ p t) fun p => Φ p (t + 1)

theorem follows_concat {w : List (Fin (n - 1) × Bool)} {x : Fin (n - 1) × Bool} {Φ : ℕ → ℕ → α} :
    Follows (w ++ [x]) Φ ↔
      Follows w Φ ∧ Passes x (fun p => Φ p w.length) fun p => Φ p (w.length + 1) := by
  constructor
  · intro h
    refine ⟨fun t ht => ?_, ?_⟩
    · have := h t (by simp; omega)
      rwa [List.getElem_append_left ht] at this
    · simpa using h w.length (by simp)
  · rintro ⟨h1, h2⟩ t ht
    rcases Nat.lt_or_ge t w.length with h | h
    · rw [List.getElem_append_left h]
      exact h1 t h
    · obtain rfl : t = w.length := by simp at ht; omega
      simpa using h2

/-- The label of an old point after one more letter. -/
theorem label_skip {w : List (Fin (n - 1) × Bool)} {x : Fin (n - 1) × Bool} {Φ : ℕ → ℕ → α}
    (h : ∀ p < (x.1 : ℕ), Φ p (w.length + 1) = Φ p w.length) (y : ℕ) :
    (Φ (place (x :: w) (skip x.1 (2 * (n - x.1)) y)).1
      (place (x :: w) (skip x.1 (2 * (n - x.1)) y)).2) = Φ (place w y).1 (place w y).2 := by
  have hx := x.1.isLt
  rcases Nat.lt_or_ge y x.1 with h1 | h1
  · rw [skip_of_lt h1, place_of_lt _ (by omega), place_of_lt _ (by omega), List.length_cons]
    exact h _ h1
  · rw [skip_of_le h1, place_add _ h1]

/-- The upper arcs follow the strands. -/
theorem label_partner_upper {w : List (Fin (n - 1) × Bool)} {Φ : ℕ → ℕ → α} (h : Follows w Φ)
    {y : ℕ} (hy : y < 2 * (upper (nest n 0) w).length) :
    Φ (place w.reverse (partner (upper (nest n 0) w) y)).1
        (place w.reverse (partner (upper (nest n 0) w) y)).2 =
      Φ (place w.reverse y).1 (place w.reverse y).2 := by
  induction w using List.reverseRecOn generalizing y with
  | nil =>
    have h1 := length_nest n 0
    change y < 2 * (nest n 0).length at hy
    have h2 := partner_nest (q := n) (r := 0) [] (Nat.zero_le y) (by omega)
    rw [List.append_nil] at h2
    change Φ (place [] (partner (nest n 0) y)).1 (place [] (partner (nest n 0) y)).2 = _
    rw [h2]
    simp only [List.reverse_nil, place]
    congr 1
    split_ifs <;> omega
  | append_singleton w x ih =>
    have hx := x.1.isLt
    obtain ⟨h1, h2⟩ := follows_concat.1 h
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    by_cases hn : (x.1 : ℕ) ≤ y ∧ y < x.1 + 2 * (n - x.1)
    · rw [upper_concat, partner_nest _ hn.1 hn.2,
        show 2 * (x.1 : ℕ) + 2 * (n - x.1) - 1 - y = 2 * n - 1 - y by omega]
      rcases Nat.lt_or_ge y n with h3 | h3
      · rw [place_of_lt _ h3, place_below _ hn.1 h3, List.length_cons]
      · obtain ⟨p, h4, h5, rfl⟩ : ∃ p, (x.1 : ℕ) ≤ p ∧ p < n ∧ y = 2 * n - 1 - p :=
          ⟨2 * n - 1 - y, by omega⟩
        rw [show 2 * n - 1 - (2 * n - 1 - p) = p by omega, place_of_lt _ h5, place_below _ h4 h5,
          List.length_cons]
    · rw [length_upper_concat] at hy
      obtain ⟨z, hz, rfl⟩ := exists_skip_eq (m := 2 * (upper (nest n 0) w).length) hn (by omega)
        (by have := le_length_upper w; omega)
      have h4 : ∀ p < (x.1 : ℕ), Φ p (w.reverse.length + 1) = Φ p w.reverse.length := fun p hp => by
        rw [List.length_reverse]
        exact h2.1 p (by omega) fun _ => by omega
      rw [upper_concat, partner_nest_skip, label_skip h4, label_skip h4]
      exact ih h1 hz

/-- The lower arcs inside the braid follow the strands. -/
theorem label_partner_lower {w : List (Fin (n - 1) × Bool)} {Φ : ℕ → ℕ → α} (h : Follows w Φ)
    {y : ℕ} (h1 : n ≤ y) (h2 : y < 2 * (upper (nest n 0) w).length - n) :
    n ≤ partner (lower (nest n 0) w) y ∧
      Φ (place w.reverse (partner (lower (nest n 0) w) y)).1
          (place w.reverse (partner (lower (nest n 0) w) y)).2 =
        Φ (place w.reverse y).1 (place w.reverse y).2 := by
  induction w using List.reverseRecOn generalizing y with
  | nil =>
    have := length_nest n 0
    change y < 2 * (nest n 0).length - n at h2
    omega
  | append_singleton w x ih =>
    have hx := x.1.isLt
    obtain ⟨h3, h4⟩ := follows_concat.1 h
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    by_cases hn : y < n + 2 * (n - x.1)
    · obtain ⟨p, h5, h6, h7⟩ : ∃ p, (x.1 : ℕ) ≤ p ∧ p < n ∧
          (y = 2 * n - 1 - p ∨ y = p + 2 * (n - x.1)) := by
        rcases Nat.lt_or_ge y (2 * n - x.1) with h5 | h5
        · exact ⟨2 * n - 1 - y, by omega⟩
        · exact ⟨y - 2 * (n - x.1), by omega⟩
      have hb {q : ℕ} (h8 : (x.1 : ℕ) ≤ q) (h9 : q < n) :
          Φ (place (x :: w.reverse) (2 * n - 1 - q)).1 (place (x :: w.reverse) (2 * n - 1 - q)).2 =
            Φ q (w.length + 1) := by
        rw [place_below _ h8 h9, List.length_reverse]
      have ha {q : ℕ} (h8 : (x.1 : ℕ) ≤ q) (h9 : q < n) :
          Φ (place (x :: w.reverse) (q + 2 * (n - x.1))).1
            (place (x :: w.reverse) (q + 2 * (n - x.1))).2 = Φ q w.length := by
        rw [place_add _ h8, place_of_lt _ h9, List.length_reverse]
      by_cases h8 : x.2 = false → p ≠ x.1 ∧ p ≠ x.1 + 1
      · have h9 := partner_lower_strand (nest n 0) w h5 h6 h8
        have h10 := h4.1 p h6 h8
        rcases h7 with rfl | rfl
        · rw [h9.1, hb h5 h6, ha h5 h6]
          exact ⟨by omega, h10.symm⟩
        · rw [h9.2, hb h5 h6, ha h5 h6]
          exact ⟨by omega, h10⟩
      · obtain ⟨i, b⟩ := x
        obtain ⟨rfl, h9⟩ : b = false ∧ (p = i ∨ p = i + 1) := by
          cases b <;> simp at h8 ⊢
          omega
        have h10 := partner_lower_turn (nest n 0) w i
        have h11 := h4.2 rfl
        dsimp only at *
        rcases h9 with rfl | rfl <;> rcases h7 with rfl | rfl
        · rw [h10.1, hb le_rfl h6, hb (by omega) (by omega)]
          exact ⟨by omega, h11.2.symm⟩
        · rw [h10.2.2.1, ha le_rfl h6, ha (by omega) (by omega)]
          exact ⟨by omega, h11.1.symm⟩
        · rw [h10.2.1, hb le_rfl (by omega), hb (by omega) (by omega)]
          exact ⟨by omega, h11.2⟩
        · rw [h10.2.2.2, ha le_rfl (by omega), ha (by omega) (by omega)]
          exact ⟨by omega, h11.1⟩
    · rw [length_upper_concat] at h2
      obtain ⟨z, hz, rfl⟩ := exists_skip_eq (i := n) (l := 2 * (n - x.1)) (y := y)
        (m := 2 * (upper (nest n 0) w).length - n) (by omega) (by omega) (by omega)
      have hz' : n ≤ z := by
        by_contra hc
        rw [skip_of_lt (by omega)] at h1
        omega
      obtain ⟨h5, h6⟩ := ih h3 hz' hz
      rw [partner_lower_skip, skip_of_le h5, skip_of_le hz', place_add _ (by omega),
        place_add _ (by omega)]
      exact ⟨by omega, h6⟩

/-- Labels of the points that agree along the arcs come from labels along the strands. -/
theorem exists_follows {w : List (Fin (n - 1) × Bool)} {F : ℕ → α}
    (h1 : ∀ y < 2 * (upper (nest n 0) w).length, F (partner (upper (nest n 0) w) y) = F y)
    (h2 : ∀ y, n ≤ y → y < 2 * (upper (nest n 0) w).length - n →
      F (partner (lower (nest n 0) w) y) = F y) :
    ∃ Φ, Follows w Φ ∧
      ∀ y < 2 * (upper (nest n 0) w).length,
        F y = Φ (place w.reverse y).1 (place w.reverse y).2 := by
  induction w using List.reverseRecOn generalizing F with
  | nil =>
    refine ⟨fun p _ => F p, fun t ht => absurd ht (Nat.not_lt_zero t), fun y hy => ?_⟩
    have h3 := h1 y hy
    have h4 := length_nest n 0
    change y < 2 * (nest n 0).length at hy
    have h5 := partner_nest (q := n) (r := 0) [] (Nat.zero_le y) (by omega)
    rw [List.append_nil] at h5
    change F (partner (nest n 0) y) = _ at h3
    simp only [List.reverse_nil, place]
    split_ifs with h6
    · rfl
    · rw [← h3, h5]
      congr 1
      omega
  | append_singleton w x ih =>
    have hx := x.1.isLt
    have hl := le_length_upper w
    rw [length_upper_concat] at h1 h2
    have h3 {z : ℕ} (hz : z < 2 * (upper (nest n 0) w).length) : skip x.1 (2 * (n - x.1)) z <
        2 * (n - x.1 + (upper (nest n 0) w).length) := by
      unfold skip
      split_ifs <;> omega
    obtain ⟨Φ, h4, h5⟩ := @ih (fun z => F (skip x.1 (2 * (n - x.1)) z))
      (fun z hz => by
        have := h1 _ (h3 hz)
        rwa [upper_concat, partner_nest_skip] at this)
      fun z hz hz' => by
        have h6 := h2 (skip n (2 * (n - x.1)) z) (by rw [skip_of_le hz]; omega)
          (by rw [skip_of_le hz]; omega)
        have h7 := (label_partner_lower (w := w) (Φ := fun _ _ => ())
          (fun _ _ => ⟨fun _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩) hz hz').1
        rw [partner_lower_skip, skip_of_le h7, skip_of_le hz] at h6
        rwa [skip_of_le (by omega), skip_of_le (by omega)]
    have h6 {p : ℕ} (hp : p < n) : Φ p w.length = F (skip x.1 (2 * (n - x.1)) p) := by
      rw [h5 p (by omega), place_of_lt _ hp, List.length_reverse]
    have h7 {p : ℕ} (hp : (x.1 : ℕ) ≤ p) (hp' : p < n) : F (2 * n - 1 - p) = F p := by
      have h8 := h1 p (by omega)
      rw [upper_concat, partner_nest _ hp (by omega)] at h8
      rw [← h8]
      congr 1
      omega
    refine ⟨fun p t => if t ≤ w.length then Φ p t else F p, follows_concat.2 ⟨fun t ht => ?_, ?_⟩,
      fun y hy => ?_⟩
    · simp only [ht.le, Nat.succ_le_iff.2 ht, if_true]
      exact h4 t ht
    · simp only [le_rfl, if_true, Nat.not_succ_le_self, if_false]
      refine ⟨fun p hp h8 => ?_, fun h8 => ?_⟩
      · refine Eq.trans ?_ (h6 hp).symm
        rcases Nat.lt_or_ge p x.1 with h9 | h9
        · rw [skip_of_lt h9]
        · have h10 := h2 (2 * n - 1 - p) (by omega) (by omega)
          rw [(partner_lower_strand _ w h9 hp h8).1, h7 h9 hp] at h10
          rw [skip_of_le h9, h10]
      · obtain ⟨i, b⟩ := x
        dsimp only at *
        subst h8
        have h9 := partner_lower_turn (nest n 0) w i
        have h10 := h2 (i + 2 * (n - i)) (by omega) (by omega)
        have h11 := h2 (2 * n - 1 - i) (by omega) (by omega)
        rw [h9.2.2.1] at h10
        rw [h9.1, h7 le_rfl (by omega), h7 (by omega) (by omega)] at h11
        rw [h6 (by omega), h6 (by omega), skip_of_le le_rfl, skip_of_le (by omega)]
        exact ⟨h10.symm, h11.symm⟩
    · rw [length_upper_concat] at hy
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
      rcases Nat.lt_or_ge y n with h8 | h8
      · simp [place_of_lt _ h8]
      · rcases Nat.lt_or_ge y (2 * n - x.1) with h9 | h9
        · obtain ⟨p, h10, h11, rfl⟩ : ∃ p, (x.1 : ℕ) ≤ p ∧ p < n ∧ y = 2 * n - 1 - p :=
            ⟨2 * n - 1 - y, by omega⟩
          simp [place_below _ h10 h11, h7 h10 h11]
        · obtain ⟨z, h10, rfl⟩ : ∃ z, (x.1 : ℕ) ≤ z ∧ y = z + 2 * (n - x.1) :=
            ⟨y - 2 * (n - x.1), by omega⟩
          have h11 := place_snd_le w.reverse z
          rw [List.length_reverse] at h11
          refine Eq.trans ?_ (if_pos (place_add w.reverse h10 ▸ h11)).symm
          rw [place_add _ h10, ← h5 z (by omega), skip_of_le h10]

/-- The words only depend on the positions of the letters. -/
theorem upper_congr {w w' : List (Fin (n - 1) × Bool)} (h : w.map Prod.fst = w'.map Prod.fst) :
    upper (nest n 0) w = upper (nest n 0) w' := by
  have key (w : List (Fin (n - 1) × Bool)) : upper (nest n 0) w =
      (w.map Prod.fst).foldl (fun u (i : Fin (n - 1)) => nest (n - i) i ++ u) (nest n 0) := by
    rw [List.foldl_map]
    rfl
  rw [key, key, h]

theorem place_congr {w w' : List (Fin (n - 1) × Bool)} (h : w.map Prod.fst = w'.map Prod.fst) :
    place w = place w' := by
  induction w generalizing w' with
  | nil => cases w' with
    | nil => rfl
    | cons => simp at h
  | cons x w ih => cases w' with
    | nil => simp at h
    | cons x' w' =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h
      have hl := congrArg List.length h.2
      rw [List.length_map, List.length_map] at hl
      funext y
      rw [place, place, h.1, ih h.2, hl]

theorem place_fst_lt (w : List (Fin (n - 1) × Bool)) {y : ℕ}
    (hy : y < 2 * (upper (nest n 0) w).length) : (place w.reverse y).1 < n := by
  induction w using List.reverseRecOn generalizing y with
  | nil =>
    have := length_nest n 0
    change y < 2 * (nest n 0).length at hy
    simp only [List.reverse_nil, place]
    split_ifs <;> omega
  | append_singleton w x ih =>
    have hx := x.1.isLt
    rw [length_upper_concat] at hy
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, place]
    split_ifs with h1 h2
    · exact h1
    · simp only
      omega
    · exact ih (by omega)

/-- The positions of the letters, with the smoothings of the state `S`: at a crossing the strands
run down the braid unless the state has the sign of the letter. -/
def resolve (w : List (Fin (n - 1) × Bool)) (S : (closureDiagram w).State) :
    List (Fin (n - 1) × Bool) :=
  List.ofFn fun j : Fin w.length => ((w.get j).1, (w.get j).2 != S j)

theorem length_resolve (w : List (Fin (n - 1) × Bool)) (S : (closureDiagram w).State) :
    (resolve w S).length = w.length := List.length_ofFn

theorem getElem_resolve (w : List (Fin (n - 1) × Bool)) (S : (closureDiagram w).State)
    (t : Fin w.length) (h : t < (resolve w S).length) :
    (resolve w S)[(t : ℕ)] = ((w.get t).1, (w.get t).2 != S t) := by
  simp only [resolve, List.getElem_ofFn]

theorem map_fst_resolve (w : List (Fin (n - 1) × Bool)) (S : (closureDiagram w).State) :
    (resolve w S).map Prod.fst = w.map Prod.fst := by
  rw [resolve, List.map_ofFn, ← List.ofFn_get (w.map Prod.fst)]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- The four arcs at a letter. -/
theorem arcAt_letter (w : List (Fin (n - 1) × Bool)) (t : Fin w.length) {p q : Fin n}
    (hp : p.val = (w.get t).1) (hq : q.val = (w.get t).1 + 1) :
    arcAt w p t = (closureDiagram w).edgeOf (t, 2) ∧
      arcAt w q t = (closureDiagram w).edgeOf (t, 1) ∧
      arcAt w p (t + 1) = (closureDiagram w).edgeOf (t, 3) ∧
      arcAt w q (t + 1) = (closureDiagram w).edgeOf (t, 0) := by
  have h1 := (mem_lettersAt w p t).2 (Or.inl hp)
  have h2 := (mem_lettersAt w q t).2 (Or.inr hq)
  have h3 : q.val ≠ (w.get t).1 := by omega
  rw [arcAt_eq_edgeOf_above w h1, arcAt_eq_edgeOf_above w h2, arcAt_eq_edgeOf_below w h1,
    arcAt_eq_edgeOf_below w h2]
  rw [dartAt, dartAt, dartAt, dartAt, if_pos hp, if_neg h3, if_pos hp, if_neg h3]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Labels of the arcs agree at the smoothing of a crossing if they agree along its two arcs. -/
theorem forall_smooth_iff {D : Diagram.PD} {S : D.State} (g : D.Edge → α) {t : D.Crossing}
    {i j k l : ZMod 4} (hij : D.smooth S (t, i) = (t, j)) (hkl : D.smooth S (t, k) = (t, l))
    (h : ∀ m, m = i ∨ m = j ∨ m = k ∨ m = l) :
    (∀ m, g (D.edgeOf (D.smooth S (t, m))) = g (D.edgeOf (t, m))) ↔
      g (D.edgeOf (t, j)) = g (D.edgeOf (t, i)) ∧ g (D.edgeOf (t, l)) = g (D.edgeOf (t, k)) := by
  have hji := D.smooth_involutive S (t, i)
  have hlk := D.smooth_involutive S (t, k)
  rw [hij] at hji
  rw [hkl] at hlk
  constructor
  · intro H
    exact ⟨hij ▸ H i, hkl ▸ H k⟩
  · rintro ⟨h1, h2⟩ m
    rcases h m with rfl | rfl | rfl | rfl
    · rw [hij, h1]
    · rw [hji, h1]
    · rw [hkl, h2]
    · rw [hlk, h2]

/-- Labels of the arcs agree along the strands of a state if they agree at its smoothings. -/
theorem passes_iff (w : List (Fin (n - 1) × Bool)) (S : (closureDiagram w).State)
    (g : (closureDiagram w).Edge → α) (t : Fin w.length) {f f' : ℕ → α}
    (hf : ∀ p : Fin n, f p = g (arcAt w p t)) (hf' : ∀ p : Fin n, f' p = g (arcAt w p (t + 1))) :
    Passes ((w.get t).1, (w.get t).2 != S t) f f' ↔ ∀ i, g ((closureDiagram w).edgeOf
      ((closureDiagram w).smooth S (t, i))) = g ((closureDiagram w).edgeOf (t, i)) := by
  have hi := (w.get t).1.isLt
  have h := arcAt_letter w t (p := ⟨(w.get t).1, by omega⟩) (q := ⟨(w.get t).1 + 1, by omega⟩)
    rfl rfl
  have h1 := hf ⟨(w.get t).1, by omega⟩
  have h2 := hf ⟨(w.get t).1 + 1, by omega⟩
  have h3 := hf' ⟨(w.get t).1, by omega⟩
  have h4 := hf' ⟨(w.get t).1 + 1, by omega⟩
  rw [h.1] at h1
  rw [h.2.1] at h2
  rw [h.2.2.1] at h3
  rw [h.2.2.2] at h4
  have h5 (p : ℕ) (hp : p < n) (hp' : p ≠ (w.get t).1 ∧ p ≠ (w.get t).1 + 1) : f' p = f p := by
    have h6 := hf ⟨p, hp⟩
    have h7 := hf' ⟨p, hp⟩
    rw [← arcAt_succ_of_not_touches w fun h8 =>
      ((mem_lettersAt w p t).1 h8).elim hp'.1 hp'.2] at h7
    exact h7.trans h6.symm
  cases hb : (w.get t).2 != S t
  · obtain ⟨e1, e2⟩ := Grid.BraidGrid.smooth_dart' w S t hb
    rw [forall_smooth_iff g e1 e2 (by decide)]
    dsimp only at h1 h2 h3 h4
    rw [← h1, ← h2, ← h3, ← h4]
    exact ⟨fun H => ⟨(H.2 rfl).1, (H.2 rfl).2.symm⟩,
      fun H => ⟨fun p hp hp' => h5 p hp (hp' rfl), fun _ => ⟨H.1, H.2.symm⟩⟩⟩
  · obtain ⟨e1, e2⟩ := Grid.BraidGrid.smooth_dart w S t hb
    rw [forall_smooth_iff g e1 e2 (by decide)]
    dsimp only at h1 h2 h3 h4
    rw [← h1, ← h2, ← h3, ← h4]
    refine ⟨fun H => ⟨H.1 _ (by omega) (by simp), H.1 _ (by omega) (by simp)⟩,
      fun H => ⟨fun p hp _ => ?_, by simp⟩⟩
    by_cases hp' : p ≠ (w.get t).1 ∧ p ≠ (w.get t).1 + 1
    · exact h5 p hp hp'
    · rcases not_and_or.1 hp' with hp' | hp'
      · rw [not_not.1 hp']
        exact H.2
      · rw [not_not.1 hp']
        exact H.1

theorem follows_resolve (w : List (Fin (n - 1) × Bool)) (S : (closureDiagram w).State)
    (g : (closureDiagram w).Edge → α) {Φ : ℕ → ℕ → α}
    (h : ∀ (p : Fin n) (t : ℕ), t ≤ w.length → Φ p t = g (arcAt w p t)) :
    Follows (resolve w S) Φ ↔ ∀ d, g ((closureDiagram w).edgeOf ((closureDiagram w).smooth S d)) =
      g ((closureDiagram w).edgeOf d) := by
  have key (t : Fin w.length) := passes_iff w S g t (f := fun p => Φ p t)
    (f' := fun p => Φ p (t + 1)) (fun p => h p t t.isLt.le) fun p => h p (t + 1) t.isLt
  constructor
  · intro H
    have main (t : Fin w.length) := (key t).1 (by
      have := H t (by rw [length_resolve]; exact t.isLt)
      rwa [getElem_resolve] at this)
    exact fun d => main d.1 d.2
  · intro H t ht
    rw [length_resolve] at ht
    have := (key ⟨t, ht⟩).2 fun i => H (⟨t, ht⟩, i)
    rwa [← getElem_resolve w S ⟨t, ht⟩ (by rw [length_resolve]; exact ht)] at this

/-- Every strand passes through a point. -/
theorem exists_place (w : List (Fin (n - 1) × Bool)) {Φ : ℕ → ℕ → α}
    (h : ∀ t (ht : t < w.length), ∀ p < (w[t].1 : ℕ), Φ p (t + 1) = Φ p t) {p t : ℕ} (hp : p < n)
    (ht : t ≤ w.length) :
    ∃ y < 2 * (upper (nest n 0) w).length,
      Φ (place w.reverse y).1 (place w.reverse y).2 = Φ p t := by
  induction w using List.reverseRecOn with
  | nil =>
    have h1 := length_nest n 0
    refine ⟨p, ?_, ?_⟩
    · change p < 2 * (nest n 0).length
      omega
    · rw [List.reverse_nil, place_of_lt _ hp, Nat.le_zero.1 ht]
      rfl
  | append_singleton w x ih =>
    have hx := x.1.isLt
    have hl := le_length_upper w
    rw [List.length_append, List.length_singleton] at ht
    rw [length_upper_concat, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rcases Nat.lt_or_ge w.length t with h1 | h1
    · refine ⟨p, by omega, ?_⟩
      rw [place_of_lt _ hp, List.length_cons, List.length_reverse]
      congr 1
      omega
    · obtain ⟨y, hy, h2⟩ := ih (fun t ht p hp => by
        have := h t (by simp; omega) p
        rw [List.getElem_append_left ht] at this
        exact this hp) h1
      refine ⟨skip x.1 (2 * (n - x.1)) y, ?_, ?_⟩
      · unfold skip
        split_ifs <;> omega
      · refine (label_skip (fun p hp => ?_) y).trans h2
        rw [List.length_reverse]
        exact h w.length (by simp) p (by simpa using hp)

/-- Labels of the arcs that agree at the smoothings only depend on the circle. -/
theorem apply_eq_of_circleOf_eq {D : Diagram.PD} {S : D.State} {g : D.Edge → α}
    (hg : ∀ d, g (D.edgeOf (D.smooth S d)) = g (D.edgeOf d)) {e e' : D.Edge}
    (h : D.circleOf S e = D.circleOf S e') : g e = g e' := by
  rcases e with q | l <;> rcases e' with q' | l'
  · induction q using Quotient.inductionOn with
    | h d =>
    induction q' using Quotient.inductionOn with
    | h d' =>
    have hd := (D.dartCircle_eq_iff_circleSetoid S d d').1 h
    change g (D.edgeOf d) = g (D.edgeOf d')
    clear h
    induction hd with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact congrArg (fun e => g (Sum.inl e))
          (Quotient.sound' ((D.edgeSetoid_iff _ _).2 (Or.inr rfl)))
      · exact (hg x).symm
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · induction q using Quotient.inductionOn with
    | h d => exact absurd h (D.dartCircle_ne_loopCircle S d l')
  · induction q' using Quotient.inductionOn with
    | h d => exact absurd h.symm (D.dartCircle_ne_loopCircle S d l)
  · exact congrArg g (congrArg Sum.inr (D.loopCircle_injective S h))

/-- Labels of the points agree along the lower arcs if they do inside the braid and at its ends. -/
theorem apply_partner_lower {w : List (Fin (n - 1) × Bool)} {F : ℕ → α}
    (h1 : ∀ y, n ≤ y → y < 2 * (upper (nest n 0) w).length - n →
      F (partner (lower (nest n 0) w) y) = F y)
    (h2 : ∀ p < n, F (2 * (upper (nest n 0) w).length - 1 - p) = F p) {y : ℕ}
    (hy : y < 2 * (upper (nest n 0) w).length) : F (partner (lower (nest n 0) w) y) = F y := by
  have hl := le_length_upper w
  rcases Nat.lt_or_ge y n with h3 | h3
  · rw [partner_lower_of_lt w h3, h2 y h3]
  · rcases Nat.lt_or_ge y (2 * (upper (nest n 0) w).length - n) with h4 | h4
    · exact h1 y h3 h4
    · obtain ⟨p, hp, rfl⟩ : ∃ p < n, y = 2 * (upper (nest n 0) w).length - 1 - p :=
        ⟨2 * (upper (nest n 0) w).length - 1 - y, by omega⟩
      rw [h2 p hp, ← partner_lower_of_lt w hp, partner_partner]

/-- **The circles of the folded closure of a braid word are those of the states of its diagram.**
Every point of the folded picture lies on an arc of the diagram, every arc contains points, and in
every state two points lie on one circle if and only if their arcs do. -/
theorem exists_edge (w : List (Fin (n - 1) × Bool)) :
    ∃ e : Fin (2 * (upper (nest n 0) w).length) → (closureDiagram w).Edge, Surjective e ∧
      ∀ S x y, circles _ (upper (nest n 0) w) (lower (nest n 0) (resolve w S)) x y ↔
        (closureDiagram w).circleOf S (e x) = (closureDiagram w).circleOf S (e y) := by
  let e (x : Fin (2 * (upper (nest n 0) w).length)) : (closureDiagram w).Edge :=
    arcAt w ⟨(place w.reverse x).1, place_fst_lt w x.2⟩ (place w.reverse x).2
  have hle (x : ℕ) : (place w.reverse x).2 ≤ w.length := by
    simpa using place_snd_le w.reverse x
  refine ⟨e, fun a => ?_, fun S x y => ?_⟩
  · obtain ⟨p, t, ht, rfl⟩ := exists_eq_arcAt w a
    let Φ (p t : ℕ) : Option (closureDiagram w).Edge :=
      if h : p < n then some (arcAt w ⟨p, h⟩ t) else none
    obtain ⟨y, hy, h⟩ := exists_place w (Φ := Φ) (fun t ht p hp => by
      have := w[t].1.isLt
      simp only [Φ, show p < n by omega, dif_pos]
      rw [← arcAt_succ_of_not_touches w (t := ⟨t, ht⟩)]
      rw [mem_lettersAt]
      change ¬(p = w[t].1 ∨ p = w[t].1 + 1)
      omega) p.2 ht
    refine ⟨⟨y, hy⟩, ?_⟩
    simpa [Φ, place_fst_lt w hy] using h
  have hu : upper (nest n 0) (resolve w S) = upper (nest n 0) w := upper_congr (map_fst_resolve w S)
  have hp : place (resolve w S).reverse = place w.reverse :=
    place_congr (by rw [List.map_reverse, map_fst_resolve, List.map_reverse])
  constructor
  · intro h
    let Φ (p t : ℕ) : Option ((closureDiagram w).Circle S) :=
      if h : p < n then some ((closureDiagram w).circleOf S (arcAt w ⟨p, h⟩ t)) else none
    have hΦ : Follows (resolve w S) Φ :=
      (follows_resolve w S (fun e => some ((closureDiagram w).circleOf S e)) fun p t _ => by
        simp [Φ]).2 fun d => congrArg some ((closureDiagram w).dartCircle_smooth S d)
    have he (x : Fin (2 * (upper (nest n 0) w).length)) :
        Φ (place w.reverse x).1 (place w.reverse x).2 =
          some ((closureDiagram w).circleOf S (e x)) :=
      dif_pos (place_fst_lt w x.2)
    induction h with
    | rel x y h =>
      refine Option.some.inj ?_
      rw [← he, ← he]
      rcases h with h | h
      · have h1 := label_partner_upper hΦ (y := x) (by rw [hu]; exact x.2)
        rw [hu, h, hp] at h1
        exact h1.symm
      · have h1 := apply_partner_lower (w := resolve w S)
          (F := fun x => Φ (place w.reverse x).1 (place w.reverse x).2) (y := x)
          (fun y hy hy' => by
            have h1 := (label_partner_lower hΦ hy hy').2
            rwa [hp] at h1)
          (fun p hp' => by
            have h1 := place_closing w hp'
            simp only [hu, h1, place_of_lt _ hp', List.length_reverse, Φ, hp', dif_pos]
            rw [arcAt_length]) (by rw [hu]; exact x.2)
        rw [h] at h1
        exact h1.symm
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    have hlen : (lower (nest n 0) (resolve w S)).length = (upper (nest n 0) w).length := by
      rw [length_lower, hu]
    let F (x : ℕ) : Option (Quotient (circles (upper (nest n 0) w).length (upper (nest n 0) w)
        (lower (nest n 0) (resolve w S)))) :=
      if h : x < 2 * (upper (nest n 0) w).length then some (Quotient.mk _ ⟨x, h⟩) else none
    have hF1 (y : ℕ) (hy : y < 2 * (upper (nest n 0) w).length) :
        F (partner (upper (nest n 0) w) y) = F y := by
      have h1 := partner_lt (fits_upper_nest w) hy
      simp only [F, hy, h1, dif_pos]
      exact congrArg some (Quotient.sound (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl rfl))))
    have hF2 (y : ℕ) (hy : y < 2 * (upper (nest n 0) w).length) :
        F (partner (lower (nest n 0) (resolve w S)) y) = F y := by
      have h1 := partner_lt (fits_lower_nest (resolve w S)) (by rw [hlen]; exact hy)
      rw [hlen] at h1
      simp only [F, hy, h1, dif_pos]
      exact congrArg some (Quotient.sound (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inr rfl))))
    obtain ⟨Φ, h1, h2⟩ := exists_follows (w := resolve w S) (F := F) (by rwa [hu])
      fun y _ hy => hF2 y (by rw [hu] at hy; omega)
    rw [hu, hp] at h2
    have hs (p : Fin n) (t : Fin w.length) (ht : t ∉ lettersAt w p.val) :
        Φ p t = Φ p (t + 1) := by
      have h3 := h1 t (by rw [length_resolve]; exact t.isLt)
      rw [getElem_resolve] at h3
      exact (h3.1 p p.2 fun _ => not_or.1 fun h4 => ht ((mem_lettersAt w p t).2 h4)).symm
    have hc (p : Fin n) : Φ p w.length = Φ p 0 := by
      have h3 := le_length_upper w
      have h4 := p.isLt
      have h5 := hF2 p (by omega)
      rw [partner_lower_of_lt _ p.2, hu, h2 _ (by omega), h2 _ (by omega), place_closing w p.2,
        place_of_lt _ p.2, List.length_reverse] at h5
      exact h5.symm
    choose pE tE htE heE using exists_eq_arcAt w
    let g (a : (closureDiagram w).Edge) := Φ (pE a) (tE a)
    have hg (p : Fin n) (t : ℕ) (ht : t ≤ w.length) : Φ p t = g (arcAt w p t) :=
      (eq_of_arcAt_invariant w (fun p t => Φ p t) hs hc (htE _) ht (heE _).symm).symm
    have h3 := apply_eq_of_circleOf_eq ((follows_resolve w S g hg).1 h1) h
    rw [← hg _ _ (hle x), ← hg _ _ (hle y)] at h3
    have h4 : F x = F y := by rw [h2 x x.2, h2 y y.2, h3]
    simp only [F, x.2, y.2, dif_pos] at h4
    exact Quotient.exact (Option.some.inj h4)

end SymplecticKhovanov.ArcWord
