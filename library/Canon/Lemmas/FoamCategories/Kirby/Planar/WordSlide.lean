/-
Slides of dots along the strands of cabled crossings, cups and caps.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.PlaceSlide
import Canon.Lemmas.FoamCategories.Kirby.BlockSlide

/-!
# Slides through cables of a piece

In a grid of `A` strands crossing `B` strands a strand crosses all those of the other cable, so a
dot slides along it with the sign of that number.  Nested cups and caps have no crossing, so dots
slide freely along their strands and along those beside them.

## Main definitions

* `FoamCat.UpThrough`: a slide up through a word that carries on through any word above it.

## Main results

* `FoamCat.upThrough_grid`: strands through a grid.
* `FoamCat.upThrough_nestedCaps`, `FoamCat.slidesPlaces_nestedCaps`: strands and nested caps.
* `FoamCat.upThrough_nestedCups`, `FoamCat.slidesPlaces_nestedCups`: strands and nested cups.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open PlanarPiece

variable (k : Type) [CommRing k]

/-- A slide from the place `i` below a word to `m` above it across `e` crossings, which carries on
through every word above. -/
def UpThrough (n : ℕ) (w : List PlanarPiece) (i m e : ℕ) : Prop :=
  ∀ (v : List PlanarPiece) (l f : ℕ),
    SlidesPlaces (wordComplex k (wordAfter n w) v) (.inl m) (.inr l) f →
      SlidesPlaces (wordComplex k n (w ++ v)) (.inl i) (.inr l) (e + f)

variable {k} {n i m l e f : ℕ} {w w' : List PlanarPiece}

/-- Nothing happens in the empty word. -/
theorem upThrough_nil : UpThrough k n [] i i 0 := fun v l f h => by
  rw [Nat.zero_add]
  exact h

/-- A piece below a word. -/
theorem UpThrough.cons {p : PlanarPiece}
    (hp : SlidesPlaces (pieceComplex k n p) (.inl i) (.inr m) e)
    (h : UpThrough k (p.after n) w m l f) : UpThrough k n (p :: w) i l (e + f) :=
  fun v l' g hv => by
    rw [Nat.add_assoc]
    exact hp.stack_up (h v l' g hv)

/-- One word after another. -/
theorem UpThrough.append (h : UpThrough k n w i m e)
    (h' : UpThrough k (wordAfter n w) w' m l f) : UpThrough k n (w ++ w') i l (e + f) :=
  fun v l' g hv => by
    rw [wordAfter_append] at hv
    rw [List.append_assoc, Nat.add_assoc]
    exact h _ _ _ (h' _ _ _ hv)

/-- A slide through a word is one of its complex. -/
theorem UpThrough.slides (h : UpThrough k n w i m e) (hm : m < wordAfter n w) :
    SlidesPlaces (wordComplex k n w) (.inl i) (.inr m) e := by
  have := h [] m 0 (slidesPlaces_straight 0 0 hm)
  rwa [List.append_nil, Nat.add_zero] at this

/-- **A strand and a row of crossings**. -/
theorem upThrough_crossingRow (o : Bool) : ∀ {B d n j : ℕ}, d + B < n → j < n →
    UpThrough k n ((crossingRow o B).map (PlanarPiece.move d)) j
      (if j = d then d + B else if d < j ∧ j ≤ d + B then j - 1 else j)
      (if j = d then B else if d < j ∧ j ≤ d + B then 1 else 0)
  | 0, d, n, j, _, _ => by
    rw [show crossingRow o 0 = [] from rfl, List.map_nil]
    convert upThrough_nil (k := k) (n := n) (i := j) using 1 <;> split_ifs <;> omega
  | B + 1, d, n, j, hd, hj => by
    rw [map_move_crossingRow_succ]
    have h₁ := slidesPlaces_cross (k := k) (i := d) (show d + 1 < n by omega) o hj
    have h₂ : UpThrough k n _ _ _ _ := upThrough_crossingRow o (B := B) (d := d + 1) (n := n)
      (j := if j = d then d + 1 else if j = d + 1 then d else j) (by omega)
      (by split_ifs <;> omega)
    convert UpThrough.cons (p := .cross d o) h₁ h₂ using 1 <;> split_ifs <;> omega

/-- A moved grid keeps the number of strands. -/
theorem wordAfter_map_move_grid (o : Bool) {A B d n : ℕ} (h : d + A + B ≤ n) :
    wordAfter n ((grid o A B).map (PlanarPiece.move d)) = n := by
  obtain ⟨c, rfl⟩ : ∃ c, n = d + (A + B) + c := ⟨n - (d + (A + B)), by omega⟩
  obtain ⟨F, F'⟩ := fits_grid o A B
  rw [(F.move d).wordAfter_pad c, F.wordAfter_move, F']

/-- **The strands of a grid.** -/
theorem upThrough_grid (o : Bool) : ∀ {A B d n j : ℕ}, d + A + B ≤ n → j < n →
    UpThrough k n ((grid o A B).map (PlanarPiece.move d)) j
      (if d ≤ j ∧ j < d + A then j + B
        else if d + A ≤ j ∧ j < d + A + B then j - A else j)
      (if d ≤ j ∧ j < d + A then B else if d + A ≤ j ∧ j < d + A + B then A else 0)
  | 0, B, d, n, j, _, _ => by
    rw [show grid o 0 B = [] from rfl, List.map_nil]
    convert upThrough_nil (k := k) (n := n) (i := j) using 1 <;> split_ifs <;> omega
  | A + 1, B, d, n, j, hd, hj => by
    have hm : ((grid o A B).map (PlanarPiece.move 1)).map (PlanarPiece.move d) =
        (grid o A B).map (PlanarPiece.move (d + 1)) := by simp
    rw [grid, List.map_append, hm]
    have h₁ := upThrough_grid o (A := A) (B := B) (d := d + 1) (n := n) (j := j) (by omega) hj
    have h₂ := upThrough_crossingRow (k := k) o (B := B) (d := d) (n := n)
      (j := if d + 1 ≤ j ∧ j < d + 1 + A then j + B
        else if d + 1 + A ≤ j ∧ j < d + 1 + A + B then j - A else j) (by omega)
      (by split_ifs <;> omega)
    rw [← wordAfter_map_move_grid o (A := A) (B := B) (d := d + 1) (n := n) (by omega)] at h₂
    convert h₁.append h₂ using 1 <;> split_ifs <;> omega

/-- Moved nested caps, the innermost taken off. -/
theorem map_move_nestedCaps_succ (μ d : ℕ) :
    (nestedCaps (μ + 1)).map (PlanarPiece.move d) =
      .cap (d + μ) :: (nestedCaps μ).map (PlanarPiece.move d) := by
  simp [nestedCaps_eq, List.range_succ_eq_map, Nat.sub_sub, Nat.add_comm 1]

/-- Moved nested cups, the outermost taken off. -/
theorem map_move_nestedCups_succ (μ d : ℕ) :
    (nestedCups (μ + 1)).map (PlanarPiece.move d) =
      .cup d :: (nestedCups μ).map (PlanarPiece.move (d + 1)) := by
  simp [nestedCups]

/-- Moved nested caps take away two strands each. -/
theorem wordAfter_map_move_nestedCaps {μ d n : ℕ} (h : d + 2 * μ ≤ n) :
    wordAfter n ((nestedCaps μ).map (PlanarPiece.move d)) = n - 2 * μ := by
  obtain ⟨c, rfl⟩ : ∃ c, n = d + 2 * μ + c := ⟨n - (d + 2 * μ), by omega⟩
  obtain ⟨F, F'⟩ := fits_nestedCaps μ
  rw [(F.move d).wordAfter_pad c, F.wordAfter_move, F']
  omega

/-- Moved nested cups add two strands each. -/
theorem wordAfter_map_move_nestedCups {μ d n : ℕ} (h : d ≤ n) :
    wordAfter n ((nestedCups μ).map (PlanarPiece.move d)) = n + 2 * μ := by
  obtain ⟨c, rfl⟩ : ∃ c, n = d + 0 + c := ⟨n - d, by omega⟩
  obtain ⟨F, F'⟩ := fits_nestedCups μ
  rw [(F.move d).wordAfter_pad c, F.wordAfter_move, F']
  omega

/-- **Strands beside nested caps** go up freely. -/
theorem upThrough_nestedCaps : ∀ {μ d n j : ℕ}, d + 2 * μ ≤ n → j < n →
    j < d ∨ d + 2 * μ ≤ j →
    UpThrough k n ((nestedCaps μ).map (PlanarPiece.move d)) j (if j < d then j else j - 2 * μ) 0
  | 0, d, n, j, _, _, _ => by
    rw [show nestedCaps 0 = [] from rfl, List.map_nil]
    convert upThrough_nil (k := k) (n := n) (i := j) using 1
    split_ifs <;> omega
  | μ + 1, d, n, j, hd, hj, h => by
    rw [map_move_nestedCaps_succ]
    have h₁ := (slidesPlaces_cap (k := k) (i := d + μ) (show d + μ + 1 < n by omega)).2 j hj
      (by omega) (by omega)
    have h₂ : UpThrough k (n - 2) _ _ _ _ := upThrough_nestedCaps (μ := μ) (d := d) (n := n - 2)
      (j := if j < d + μ then j else j - 2) (by omega) (by split_ifs <;> omega)
      (by split_ifs <;> omega)
    convert UpThrough.cons (p := .cap (d + μ)) h₁ h₂ using 1
    split_ifs <;> omega

/-- **The feet of nested caps**: the `t`-th goes to the `t`-th from the other side. -/
theorem slidesPlaces_nestedCaps : ∀ {μ d n t : ℕ}, d + 2 * μ ≤ n → t < μ →
    SlidesPlaces (wordComplex k n ((nestedCaps μ).map (PlanarPiece.move d))) (.inl (d + t))
      (.inl (d + (2 * μ - 1 - t))) 0
  | 0, _, _, _, _, h => absurd h (by omega)
  | μ + 1, d, n, t, hd, ht => by
    rw [map_move_nestedCaps_succ]
    obtain ⟨hcap, hout⟩ :=
      slidesPlaces_cap (k := k) (i := d + μ) (show d + μ + 1 < n by omega)
    rcases Nat.lt_or_ge t μ with h | h
    · have h₁ := hout (d + t) (by omega) (by omega) (by omega)
      have h₂ := hout (d + (2 * (μ + 1) - 1 - t)) (by omega) (by omega) (by omega)
      rw [if_pos (by omega)] at h₁
      rw [if_neg (by omega),
        show d + (2 * (μ + 1) - 1 - t) - 2 = d + (2 * μ - 1 - t) by omega] at h₂
      exact h₁.stack_below h₂ (slidesPlaces_nestedCaps (n := n - 2) (by omega) h)
    · rw [show t = μ by omega, show d + (2 * (μ + 1) - 1 - μ) = d + μ + 1 by omega]
      exact hcap.stack_lower

/-- **Strands beside nested cups** go up freely. -/
theorem upThrough_nestedCups : ∀ {μ d n j : ℕ}, d ≤ n → j < n →
    UpThrough k n ((nestedCups μ).map (PlanarPiece.move d)) j (if j < d then j else j + 2 * μ) 0
  | 0, d, n, j, _, _ => by
    rw [show nestedCups 0 = [] from rfl, List.map_nil]
    convert upThrough_nil (k := k) (n := n) (i := j) using 1
    split_ifs <;> omega
  | μ + 1, d, n, j, hd, hj => by
    rw [map_move_nestedCups_succ]
    have h₁ := (slidesPlaces_cup (k := k) hd).2 j hj
    have h₂ : UpThrough k (n + 2) _ _ _ _ := upThrough_nestedCups (μ := μ) (d := d + 1)
      (n := n + 2)
      (j := if j < d then j else j + 2) (by omega) (by split_ifs <;> omega)
    convert UpThrough.cons (p := .cup d) h₁ h₂ using 1
    split_ifs <;> omega

/-- **The legs of nested cups**: the `t`-th goes to the `t`-th from the other side. -/
theorem slidesPlaces_nestedCups : ∀ {μ d n t : ℕ}, d ≤ n → t < μ →
    SlidesPlaces (wordComplex k n ((nestedCups μ).map (PlanarPiece.move d))) (.inr (d + t))
      (.inr (d + (2 * μ - 1 - t))) 0
  | 0, _, _, _, _, h => absurd h (by omega)
  | μ + 1, d, n, 0, hd, _ => by
    rw [map_move_nestedCups_succ]
    have hw := wordAfter_map_move_nestedCups (μ := μ) (d := d + 1) (n := n + 2) (by omega)
    have h₁ := (upThrough_nestedCups (k := k) (μ := μ) (d := d + 1) (n := n + 2) (j := d)
      (by omega) (by omega)).slides (by rw [hw]; split_ifs <;> omega)
    have h₂ := (upThrough_nestedCups (k := k) (μ := μ) (d := d + 1) (n := n + 2) (j := d + 1)
      (by omega) (by omega)).slides (by rw [hw]; split_ifs <;> omega)
    rw [if_pos (by omega)] at h₁
    rw [if_neg (by omega), show d + 1 + 2 * μ = d + (2 * (μ + 1) - 1 - 0) by omega] at h₂
    exact h₁.stack_above h₂ (slidesPlaces_cup hd).1
  | μ + 1, d, n, t + 1, hd, ht => by
    rw [map_move_nestedCups_succ]
    have h : SlidesPlaces (wordComplex k (n + 2) _) _ _ 0 :=
      slidesPlaces_nestedCups (μ := μ) (d := d + 1) (n := n + 2) (t := t) (by omega) (by omega)
    rw [show d + 1 + t = d + (t + 1) by omega,
      show d + 1 + (2 * μ - 1 - t) = d + (2 * (μ + 1) - 1 - (t + 1)) by omega] at h
    exact h.stack_upper

end FoamCat

end
