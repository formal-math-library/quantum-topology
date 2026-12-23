/-
Boxes of squares developed in the dart map of a code.
-/
import Canon.Lemmas.FloerAnalysis.HAT.CodeGrading

/-!
# Boxes of developed squares

The squares developed from a dart, counted with multiplicity, are functions on corners.  A box of
them is constant on circuits where going east commutes with going north, and its alternating
sums are those of its four corners, so boxes that share sides are added without any geometry.

## Main definitions

* `FloerTheory.BorderedUniqueness.CodeSquare.vert`: the crossing at a place of a development.
* `FloerTheory.BorderedUniqueness.CodeSquare.box`: a box of developed squares.

## Main statements

* `FloerTheory.BorderedUniqueness.CodeSquare.alternation_box`: the corners of a box.
* `FloerTheory.BorderedUniqueness.CodeSquare.pos_turn`: a development from its opposite corner.
-/

namespace FloerTheory.BorderedUniqueness.CodeSquare

open Finset Function HeegaardFloer FloerAnalysis FloerAnalysis.CodeDarts

variable {H : Type*} [DecidableEq H] {M : DartMap H} {h : H} {L n : ℕ}

/-- The four corners of a developed square, counted. -/
def square (M : DartMap H) (h : H) (i s : ℕ) (d : H) : ℤ :=
  (if d = M.pos h i s then 1 else 0) + (if d = M.rot (M.pos h (i + 1) s) then 1 else 0) +
    (if d = M.rot (M.rot (M.pos h (i + 1) (s + 1))) then 1 else 0) +
    (if d = M.rot (M.rot (M.rot (M.pos h i (s + 1)))) then 1 else 0)

/-- The squares of a box of a development. -/
def box (M : DartMap H) (h : H) (i₀ i₁ s₀ s₁ : ℕ) (d : H) : ℤ :=
  ∑ i ∈ Ico i₀ i₁, ∑ s ∈ Ico s₀ s₁, square M h i s d

omit [DecidableEq H] in
/-- Going east commutes with going north in the development. -/
def Commutes (M : DartMap H) (h : H) (L n : ℕ) : Prop :=
  ∀ i < L, ∀ s ≤ n, M.east (M.pos h i s) = M.pos h (i + 1) s

/-- A developed square counts nothing negative. -/
theorem square_nonneg (i s : ℕ) (d : H) : 0 ≤ square M h i s d := by
  unfold square
  split_ifs <;> simp [*]

/-- A box counts nothing negative. -/
theorem box_nonneg (i₀ i₁ s₀ s₁ : ℕ) (d : H) : 0 ≤ box M h i₀ i₁ s₀ s₁ d :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => square_nonneg _ _ _

/-- A square of a box is counted in it. -/
theorem square_le_box {i₀ i₁ s₀ s₁ i s : ℕ} (hi : i ∈ Ico i₀ i₁) (hs : s ∈ Ico s₀ s₁) (d : H) :
    square M h i s d ≤ box M h i₀ i₁ s₀ s₁ d :=
  (single_le_sum (f := fun t => square M h i t d) (fun _ _ => square_nonneg _ _ _) hs).trans
    (single_le_sum (f := fun j => ∑ t ∈ Ico s₀ s₁, square M h j t d)
      (fun _ _ => sum_nonneg fun _ _ => square_nonneg _ _ _) hi)

/-- A box is at most a box around it. -/
theorem box_mono {i₀ i₁ s₀ s₁ i₀' i₁' s₀' s₁' : ℕ} (ha : i₀' ≤ i₀) (hb : i₁ ≤ i₁')
    (hc : s₀' ≤ s₀) (hd : s₁ ≤ s₁') (d : H) :
    box M h i₀ i₁ s₀ s₁ d ≤ box M h i₀' i₁' s₀' s₁' d :=
  (sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hc hd)
      fun _ _ _ => square_nonneg _ _ _).trans
    (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico ha hb)
      fun _ _ _ => sum_nonneg fun _ _ => square_nonneg _ _ _)

/-- Boxes above one another add up. -/
theorem box_add {i₀ i₁ a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (d : H) :
    box M h i₀ i₁ a b d + box M h i₀ i₁ b c d = box M h i₀ i₁ a c d := by
  simp only [box, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_Ico_consecutive _ hab hbc

omit [DecidableEq H] in
/-- The four sides of a square of a development. -/
theorem next_square (hc : Commutes M h L n) {i s : ℕ} (hi : i < L) (hs : s < n) :
    M.next (M.pos h i s) = M.rot (M.pos h (i + 1) s) ∧
      M.next (M.rot (M.pos h (i + 1) s)) = M.rot (M.rot (M.pos h (i + 1) (s + 1))) ∧
      M.next (M.rot (M.rot (M.pos h (i + 1) (s + 1)))) =
        M.rot (M.rot (M.rot (M.pos h i (s + 1)))) ∧
      M.next (M.rot (M.rot (M.rot (M.pos h i (s + 1))))) = M.pos h i s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [DartMap.next_eq_rot_east, hc i hi s hs.le]
  · simp only [DartMap.pos_succ_right, DartMap.next_apply, DartMap.north_apply]
  · rw [← hc i hi (s + 1) hs]
    simp only [DartMap.next_apply, DartMap.east_apply, M.rot_four, M.flip_flip]
  · simp only [DartMap.pos_succ_right, DartMap.next_apply, DartMap.north_apply, M.rot_four,
      M.flip_flip]

/-- A square is constant on circuits. -/
theorem square_next (hc : Commutes M h L n) {i s : ℕ} (hi : i < L) (hs : s < n) (d : H) :
    square M h i s (M.next d) = square M h i s d := by
  obtain ⟨a, b, c, e⟩ := next_square hc hi hs
  have h0 : M.next d = M.pos h i s ↔ d = M.rot (M.rot (M.rot (M.pos h i (s + 1)))) :=
    ⟨fun q => M.next.injective (q.trans e.symm), fun q => q ▸ e⟩
  have h1 : M.next d = M.rot (M.pos h (i + 1) s) ↔ d = M.pos h i s :=
    ⟨fun q => M.next.injective (q.trans a.symm), fun q => q ▸ a⟩
  have h2 : M.next d = M.rot (M.rot (M.pos h (i + 1) (s + 1))) ↔ d = M.rot (M.pos h (i + 1) s) :=
    ⟨fun q => M.next.injective (q.trans b.symm), fun q => q ▸ b⟩
  have h3 : M.next d = M.rot (M.rot (M.rot (M.pos h i (s + 1)))) ↔
      d = M.rot (M.rot (M.pos h (i + 1) (s + 1))) :=
    ⟨fun q => M.next.injective (q.trans c.symm), fun q => q ▸ c⟩
  simp only [square, h0, h1, h2, h3]
  ring

/-- A box is constant on circuits. -/
theorem box_next (hc : Commutes M h L n) {i₀ i₁ s₀ s₁ : ℕ} (hi : i₁ ≤ L) (hs : s₁ ≤ n) (d : H) :
    box M h i₀ i₁ s₀ s₁ (M.next d) = box M h i₀ i₁ s₀ s₁ d :=
  sum_congr rfl fun _ ha => sum_congr rfl fun _ hb =>
    square_next hc ((mem_Ico.1 ha).2.trans_le hi) ((mem_Ico.1 hb).2.trans_le hs) d

omit [DecidableEq H] in
/-- Going east from a dart turned onto its left is going north. -/
theorem east_rot (p : H) : M.east (M.rot p) = M.rot (M.north p) := by
  rw [DartMap.east_apply, DartMap.north_apply]

omit [DecidableEq H] in
/-- Going north from a dart turned back from the east is going west. -/
theorem north_rot {p q : H} (e : M.east p = q) : M.north (M.rot q) = M.rot p := by
  subst e
  simp only [DartMap.north_apply, DartMap.east_apply, M.rot_four, M.flip_flip]

omit [DecidableEq H] in
/-- Going east from a dart turned back is going west. -/
theorem east_rot_rot {p q : H} (e : M.east p = q) :
    M.east (M.rot (M.rot q)) = M.rot (M.rot p) := by
  subst e
  simp only [DartMap.east_apply, M.rot_four, M.flip_flip]

omit [DecidableEq H] in
/-- Going north from a dart turned back is going south. -/
theorem north_rot_rot (p : H) : M.north (M.rot (M.rot (M.north p))) = M.rot (M.rot p) := by
  simp only [DartMap.north_apply, M.rot_four, M.flip_flip]

omit [DecidableEq H] in
/-- **The development from the opposite corner**: the old one turned by a half turn. -/
theorem pos_turn (hc : Commutes M h L n) :
    ∀ {i s : ℕ}, i ≤ L → s ≤ n →
      M.pos (M.rot (M.rot (M.pos h L n))) i s = M.rot (M.rot (M.pos h (L - i) (n - s))) := by
  intro i s hi hs
  induction s with
  | zero =>
    induction i with
    | zero => simp
    | succ i ih =>
      rw [DartMap.pos_succ_left, ih (by omega)]
      refine east_rot_rot ?_
      rw [hc (L - (i + 1)) (by omega) _ (Nat.sub_le n 0), show L - (i + 1) + 1 = L - i by omega]
  | succ s ih =>
    rw [DartMap.pos_succ_right, ih (by omega)]
    obtain ⟨t, ht⟩ : ∃ t, n - s = t + 1 := ⟨n - s - 1, by omega⟩
    rw [ht, DartMap.pos_succ_right, north_rot_rot, show n - (s + 1) = t by omega]

omit [DecidableEq H] in
/-- **The development from the next corner**: the old one turned by a quarter turn. -/
theorem pos_quarter (hc : Commutes M h L n) :
    ∀ {i s : ℕ}, i ≤ n → s ≤ L →
      M.pos (M.rot (M.pos h L 0)) i s = M.rot (M.pos h (L - s) i) := by
  intro i s hi hs
  induction s with
  | zero =>
    induction i with
    | zero => simp
    | succ i ih =>
      rw [DartMap.pos_succ_left, ih (by omega), east_rot, ← DartMap.pos_succ_right]
  | succ s ih =>
    rw [DartMap.pos_succ_right, ih (by omega)]
    refine north_rot ?_
    rw [hc (L - (s + 1)) (by omega) i hi, show L - (s + 1) + 1 = L - s by omega]

omit [DecidableEq H] in
/-- The development from the next corner commutes as well. -/
theorem Commutes.quarter (hc : Commutes M h L n) :
    Commutes M (M.rot (M.pos h L 0)) n L := by
  intro i hi s hs
  rw [pos_quarter hc hi.le hs, pos_quarter hc (by omega) hs, east_rot, ← DartMap.pos_succ_right]

/-- A square of the development from the next corner is a square of the old one. -/
theorem square_quarter (hc : Commutes M h L n) {i s : ℕ} (hi : i < n) (hs : s < L) (d : H) :
    square M (M.rot (M.pos h L 0)) i s d = square M h (L - (s + 1)) i d := by
  simp only [square, pos_quarter hc hi.le hs.le, pos_quarter hc hi hs.le, pos_quarter hc hi hs,
    pos_quarter hc hi.le hs, M.rot_four]
  rw [show L - (s + 1) + 1 = L - s by omega]
  ring

/-- A box of the development from the next corner is a box of the old one. -/
theorem box_quarter (hc : Commutes M h L n) {i₀ i₁ s₀ s₁ : ℕ} (hi : i₁ ≤ n) (hs : s₁ ≤ L)
    (d : H) :
    box M (M.rot (M.pos h L 0)) i₀ i₁ s₀ s₁ d = box M h (L - s₁) (L - s₀) i₀ i₁ d := by
  rw [box, box, sum_comm]
  refine sum_bij' (fun s _ => L - (s + 1)) (fun j _ => L - (j + 1))
    (fun s ha => ?_) (fun j ha => ?_) (fun s ha => ?_) (fun j ha => ?_) (fun s ha => ?_)
  · rw [mem_Ico] at ha ⊢; omega
  · rw [mem_Ico] at ha ⊢; omega
  · rw [mem_Ico] at ha; omega
  · rw [mem_Ico] at ha; omega
  · exact sum_congr rfl fun i hb =>
      square_quarter hc ((mem_Ico.1 hb).2.trans_le hi) ((mem_Ico.1 ha).2.trans_le hs) d

/-! ### Corners in a code -/

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  (hc : IsDartCode edge circ) {h : Fin m × ZMod 4}

/-- The crossing at a place of a development. -/
def vert (h : Fin m × ZMod 4) (i s : ℕ) : Fin m :=
  ((codeMap hc).pos h i s).1

/-- The end at a place of a development from a lower end is a lower end. -/
theorem pos_even (hh : endColour h = false) (i s : ℕ) :
    ((codeMap hc).pos h i s).2 = 0 ∨ ((codeMap hc).pos h i s).2 = 2 := by
  have := (codeMap hc).colour_pos h i s
  rw [show (codeMap hc).colour = endColour from rfl, hh] at this
  simp only [endColour, decide_eq_false_iff_not] at this
  have key : ∀ j : ZMod 4, ¬(j = 1 ∨ j = 3) → j = 0 ∨ j = 2 := by decide
  exact key _ this

/-- The alternating sum of the indicator of one end. -/
theorem alternation_single (a : Fin m × ZMod 4) (p : Fin m) :
    alternation (fun d => if d = a then 1 else 0) p =
      if a.1 = p then (if a.2 = 1 ∨ a.2 = 3 then 1 else -1) else 0 := by
  obtain ⟨q, j⟩ := a
  by_cases e : q = p
  · subst e
    have key : ∀ j : ZMod 4, ((if (1 : ZMod 4) = j then 1 else 0) +
        (if (3 : ZMod 4) = j then 1 else 0) - (if (0 : ZMod 4) = j then 1 else 0) -
        (if (2 : ZMod 4) = j then (1 : ℤ) else 0)) = if j = 1 ∨ j = 3 then 1 else -1 := by decide
    simpa [alternation] using key j
  · simp [alternation, e, Ne.symm e]

/-- The alternating sum of a developed square. -/
theorem alternation_square (hh : endColour h = false) (i s : ℕ) (p : Fin m) :
    alternation (square (codeMap hc) h i s) p =
      (if vert hc h (i + 1) s = p then 1 else 0) - (if vert hc h i s = p then 1 else 0) +
        (if vert hc h i (s + 1) = p then 1 else 0) -
          (if vert hc h (i + 1) (s + 1) = p then 1 else 0) := by
  have e : alternation (square (codeMap hc) h i s) p =
      alternation (fun d => if d = (codeMap hc).pos h i s then 1 else 0) p +
      alternation (fun d => if d = (codeMap hc).rot ((codeMap hc).pos h (i + 1) s)
        then 1 else 0) p +
      alternation (fun d => if d =
        (codeMap hc).rot ((codeMap hc).rot ((codeMap hc).pos h (i + 1) (s + 1))) then 1 else 0) p +
      alternation (fun d => if d = (codeMap hc).rot ((codeMap hc).rot ((codeMap hc).rot
        ((codeMap hc).pos h i (s + 1)))) then 1 else 0) p := by
    simp only [alternation, square]
    ring
  rw [e, alternation_single, alternation_single, alternation_single, alternation_single]
  simp only [codeMap_rot, vert]
  have key : ∀ j : ZMod 4, j = 0 ∨ j = 2 → ¬(j = 1 ∨ j = 3) ∧ (j + 1 = 1 ∨ j + 1 = 3) ∧
      ¬(j + 1 + 1 = 1 ∨ j + 1 + 1 = 3) ∧ (j + 1 + 1 + 1 = 1 ∨ j + 1 + 1 + 1 = 3) := by decide
  obtain ⟨k₀, -⟩ := key _ (pos_even hc hh i s)
  obtain ⟨-, k₁, -⟩ := key _ (pos_even hc hh (i + 1) s)
  obtain ⟨-, -, k₂, -⟩ := key _ (pos_even hc hh (i + 1) (s + 1))
  obtain ⟨-, -, -, k₃⟩ := key _ (pos_even hc hh i (s + 1))
  simp only [k₀, k₁, k₂, k₃, if_true, if_false]
  split_ifs <;> simp [*]

/-- **The alternating sum of a box is that of its corners.** -/
theorem alternation_box (hh : endColour h = false) {i₀ i₁ s₀ s₁ : ℕ} (hi : i₀ ≤ i₁)
    (hs : s₀ ≤ s₁) (p : Fin m) :
    alternation (box (codeMap hc) h i₀ i₁ s₀ s₁) p =
      (if vert hc h i₁ s₀ = p then 1 else 0) - (if vert hc h i₀ s₀ = p then 1 else 0) +
        (if vert hc h i₀ s₁ = p then 1 else 0) - (if vert hc h i₁ s₁ = p then 1 else 0) := by
  have e : alternation (box (codeMap hc) h i₀ i₁ s₀ s₁) p =
      ∑ i ∈ Ico i₀ i₁, ∑ s ∈ Ico s₀ s₁, alternation (square (codeMap hc) h i s) p := by
    simp only [alternation, box, sum_add_distrib, sum_sub_distrib]
  simp only [e, alternation_square hc hh]
  set δ : ℕ → ℕ → ℤ := fun i s => if vert hc h i s = p then 1 else 0
  show ∑ i ∈ Ico i₀ i₁, ∑ s ∈ Ico s₀ s₁,
      (δ (i + 1) s - δ i s + δ i (s + 1) - δ (i + 1) (s + 1)) = _
  have inner : ∀ i, ∑ s ∈ Ico s₀ s₁,
      (δ (i + 1) s - δ i s + δ i (s + 1) - δ (i + 1) (s + 1)) =
      (δ i s₁ - δ i s₀) - (δ (i + 1) s₁ - δ (i + 1) s₀) := fun i => by
    rw [← sum_Ico_sub (fun s => δ i s) hs, ← sum_Ico_sub (fun s => δ (i + 1) s) hs,
      ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  simp only [inner]
  have outer := sum_Ico_sub (fun i => δ i s₁ - δ i s₀) hi
  rw [show ∑ i ∈ Ico i₀ i₁, ((δ i s₁ - δ i s₀) - (δ (i + 1) s₁ - δ (i + 1) s₀)) =
    -∑ i ∈ Ico i₀ i₁, ((δ (i + 1) s₁ - δ (i + 1) s₀) - (δ i s₁ - δ i s₀)) by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring, outer]
  simp only [δ]
  ring

/-- Along a row of a development the lower circle stays. -/
theorem circ_row (hh : endColour h = false) (hcm : Commutes (codeMap hc) h L n) {i s : ℕ}
    (hi : i ≤ L) (hs : s ≤ n) : circ (vert hc h i s, false) = circ (vert hc h 0 s, false) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e := circ_east hc ((codeMap hc).pos h i s)
    rw [hcm i (by omega) s hs, show endColour ((codeMap hc).pos h i s) = false from
      ((codeMap hc).colour_pos h i s).trans hh] at e
    exact e.trans (ih (by omega))

/-- Along a column of a development the upper circle stays. -/
theorem circ_column (hh : endColour h = false) (i s : ℕ) :
    circ (vert hc h i s, true) = circ (vert hc h i 0, true) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have e := circ_north hc ((codeMap hc).pos h i s)
    rw [← DartMap.pos_succ_right, show endColour ((codeMap hc).pos h i s) = false from
      ((codeMap hc).colour_pos h i s).trans hh] at e
    exact e.trans ih

end FloerTheory.BorderedUniqueness.CodeSquare
