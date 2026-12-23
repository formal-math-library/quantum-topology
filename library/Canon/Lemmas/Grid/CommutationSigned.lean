/-
The terms of one juxtaposition of two empty rectangles in the identities of the pentagons and of
the hexagons of a commutation, with signs, and the sums of these terms over all juxtapositions.
-/
import Canon.Lemmas.Grid.ArcPos
import Canon.Lemmas.Grid.CommutationChains
import Canon.Lemmas.Grid.SignedCountOp

/-!
# Pentagons and hexagons with signs: the terms of a juxtaposition and their sums

Let `i`, `j` be adjacent columns of the toroidal grid of size `n`, with `j` to the right of `i`,
and let `ra ≠ rb` be two rows.  A pentagon or a hexagon is counted through an empty rectangle
with a side on the circle `j`; the sign of this side is `Grid.sideSign`: `-1` for a right side
and `1` for a left side.  For two empty rectangles `r₁`, `r₂` with `r₂` starting where `r₁`
ends, and any quantity `F` of 2-chains and states with values in an abelian group:

* `Grid.pent_terms_eq_signed`: the term of `r₁` followed by the pentagon of `r₂`, plus the term
  of the pentagon of `r₁` followed by `r₂` in the commuted diagram, each with the sign of the
  side of its pentagon, is `Grid.pentJuxtTerm` of the 2-chain `D` of the juxtaposition and of the
  final state, multiplied by minus the jump of `D` across the circle `j` in the row `ra`;
* `Grid.hex_terms_eq_signed`: the term of `r₁` followed by the hexagon of `r₂`, plus the term of
  the hexagon of `r₁` followed by `r₂`, plus the term of the pentagon of `r₁` through the bottom
  of the row `ra` followed by the pentagon of `r₂`, of the opposite direction, through the bottom
  of the row `rb`, the last one with the product of the signs of the two sides, is
  `Grid.hexJuxtTerm` of the 2-chain of the juxtaposition and of the final state;
* `Grid.sum_pent_terms_signed`: multiplied by the signs of the two rectangles and summed over all
  juxtapositions starting at a state `x`, the terms of the pentagons cancel;
* `Grid.sum_hex_terms_signed`: the terms of the hexagons add up to minus the value of `F` at the
  state `x` and the 2-chain made of the column `i` in the rows from `ra` to `rb` and of the
  column `j` in the rows from `rb` to `ra`.

In the two sums the signs of the rectangles are those of a sign assignment, or arbitrary if
`m + m = 0` for all `m` in the group of values.

## Method

Every term has the 2-chain of the juxtaposition plus a shift, from the column `i` to the column
`j`, of a function of the rows (`Grid.colShiftFun`): the part of the side of a rectangle on the
circle `j` that the pentagon or the hexagon adds to it or takes away from it (`Grid.pentShift`,
`Grid.pentShift'`, `Grid.hexShift`), and the whole side for a rectangle of the commuted diagram
(`Grid.sideChain`).  The two local statements therefore only concern functions on the circle
`j`: they are `Grid.pent_pair_signed` and `Grid.hex_pair_signed`, proved by going through the
positions of the two rectangles with respect to this circle.  The sums then follow from
`Grid.sum_juxt_of_add_self_or_signAssignment`: only the two annuli of width one next to the
circle `j` contribute.
-/

open Finset

namespace Grid

variable {n : ℕ}

/-- The side of a rectangle on the vertical circle between the adjacent columns `i` and `j`, as
a signed function of the rows. -/
def sideChain (i j : Fin n) (r : RectB n) : Fin n → ℤ := fun h =>
  r.chain (i, h) - r.chain (j, h)

/-- The indicator of an arc is `1` at the indices of the arc. -/
theorem arcInd_of_inArc {a b c : Fin n} (h : InArc a b c) : arcInd a b c = 1 := if_pos h

/-- The indicator of an arc is `0` outside the arc. -/
theorem arcInd_of_not_inArc {a b c : Fin n} (h : ¬ InArc a b c) : arcInd a b c = 0 := if_neg h

/-- The indicator of the arc from `l` to `r` changes between the adjacent indices `i` and `j`
exactly when the arc ends or starts at `j`. -/
theorem arcInd_sub_arcInd_adjacent {i j l r : Fin n} (hij : (j : ℕ) = i + 1) :
    arcInd l r i - arcInd l r j = (if r = j then 1 else 0) - (if l = j then 1 else 0) := by
  unfold arcInd
  simp only [InArc]
  split_ifs <;> omega

/-- The side on the circle `j` of a rectangle whose right side is on that circle. -/
theorem sideChain_of_right {i j : Fin n} (hij : (j : ℕ) = i + 1) {r : RectB n} (hr : r.right = j) :
    sideChain i j r = arcInd r.bottom r.top := by
  funext h
  have hl : r.left ≠ j := fun e => r.left_ne_right (e.trans hr.symm)
  have := arcInd_sub_arcInd_adjacent (l := r.left) (r := r.right) hij
  rw [if_pos hr, if_neg hl] at this
  unfold sideChain
  rw [RectB.chain_apply, RectB.chain_apply, ← sub_mul, this]
  simp

/-- The side on the circle `j` of a rectangle whose left side is on that circle. -/
theorem sideChain_of_left {i j : Fin n} (hij : (j : ℕ) = i + 1) {r : RectB n} (hl : r.left = j) :
    sideChain i j r = fun h => -arcInd r.bottom r.top h := by
  funext h
  have hr : r.right ≠ j := fun e => r.left_ne_right (hl.trans e.symm)
  have := arcInd_sub_arcInd_adjacent (l := r.left) (r := r.right) hij
  rw [if_neg hr, if_pos hl] at this
  unfold sideChain
  rw [RectB.chain_apply, RectB.chain_apply, ← sub_mul, this]
  simp

/-- A rectangle with no side on the circle `j` has no side chain there. -/
theorem sideChain_of_ne {i j : Fin n} (hij : (j : ℕ) = i + 1) {r : RectB n} (hl : r.left ≠ j)
    (hr : r.right ≠ j) : sideChain i j r = 0 := by
  funext h
  have := arcInd_sub_arcInd_adjacent (l := r.left) (r := r.right) hij
  rw [if_neg hr, if_neg hl] at this
  unfold sideChain
  rw [RectB.chain_apply, RectB.chain_apply, ← sub_mul, this]
  simp

/-- The three positions of an empty rectangle with respect to a vertical circle `j`: its right
side is on `j`, its left side is on `j`, or neither. -/
theorem EmptyRectB.side_cases (r : EmptyRectB n) (j : Fin n) :
    (r.rect.right = j ∧ r.rect.left ≠ j ∧ r.rect.bottom = r.tgt j ∧ r.rect.top = r.src j ∧
        r.tgt j ≠ r.src j) ∨
      (r.rect.left = j ∧ r.rect.right ≠ j ∧ r.rect.bottom = r.src j ∧ r.rect.top = r.tgt j ∧
        r.tgt j ≠ r.src j) ∨
      (r.rect.left ≠ j ∧ r.rect.right ≠ j ∧ r.tgt j = r.src j) := by
  by_cases hr : r.rect.right = j
  · left
    have hl : r.rect.left ≠ j := fun e => r.rect.left_ne_right (e.trans hr.symm)
    refine ⟨hr, hl, ?_, ?_, ?_⟩
    · rw [← hr, r.tgt_right]
    · rw [← hr, r.src_right]
    · rw [← hr, r.tgt_right, r.src_right]
      exact r.rect.bottom_ne_top
  · by_cases hl : r.rect.left = j
    · right; left
      refine ⟨hl, hr, ?_, ?_, ?_⟩
      · rw [← hl, r.src_left]
      · rw [← hl, r.tgt_left]
      · rw [← hl, r.tgt_left, r.src_left]
        exact r.rect.bottom_ne_top.symm
    · right; right
      exact ⟨hl, hr, r.agree j (Ne.symm hl) (Ne.symm hr)⟩

/-- If the second of two composable empty rectangles has the same right side as the first and a
different left side, its lower side is strictly between the upper and the lower side of the
first, going upwards. -/
theorem EmptyRectB.inOpenArc_of_right_right {r₁ r₂ : EmptyRectB n} (h : r₁.tgt = r₂.src)
    (hr : r₂.rect.right = r₁.rect.right) (hl : r₂.rect.left ≠ r₁.rect.left) :
    InOpenArc r₁.rect.top r₁.rect.bottom r₂.rect.bottom := by
  have hlr : r₂.rect.left ≠ r₁.rect.right := fun e => r₂.rect.left_ne_right (e.trans hr.symm)
  have e₂ := r₂.emptyAt
  rw [← h, r₁.tgt_eq, hr] at e₂
  have key := r₁.emptyAt.row_of_right_right r₁.rect.left_ne_right hl hlr e₂
  have hb : r₂.rect.bottom = r₁.src r₂.rect.left := by
    rw [r₂.bottom_eq, ← h, r₁.tgt_eq, mul_swap_apply_of_ne _ hl hlr]
  rw [hb, r₁.top_eq, r₁.bottom_eq]
  exact key

/-- If the second of two composable empty rectangles has the same left side as the first and a
different right side, its upper side is strictly between the upper and the lower side of the
first, going upwards. -/
theorem EmptyRectB.inOpenArc_of_left_left {r₁ r₂ : EmptyRectB n} (h : r₁.tgt = r₂.src)
    (hl : r₂.rect.left = r₁.rect.left) (hr : r₂.rect.right ≠ r₁.rect.right) :
    InOpenArc r₁.rect.top r₁.rect.bottom r₂.rect.top := by
  have hrl : r₂.rect.right ≠ r₁.rect.left := fun e => r₂.rect.left_ne_right (hl.trans e.symm)
  have e₂ := r₂.emptyAt
  rw [← h, r₁.tgt_eq, hl] at e₂
  have key := r₁.emptyAt.row_of_left_left r₁.rect.left_ne_right hrl hr e₂
  have ht : r₂.rect.top = r₁.src r₂.rect.right := by
    rw [r₂.top_eq, ← h, r₁.tgt_eq, mul_swap_apply_of_ne _ hrl hr]
  rw [ht, r₁.top_eq, r₁.bottom_eq]
  exact key

/-- The part below the cut row `c` of a side on the right, or minus the part above `c` of a side
on the left, of a rectangle with a side on the circle `j`. -/
def pentShift (j c : Fin n) (r : RectB n) : Fin n → ℤ := fun h =>
  if r.right = j then arcInd r.bottom c h else -arcInd c r.top h

/-- The sign of the side of a rectangle on the vertical circle `j`: `-1` for a right side, `1`
otherwise (in particular for a left side). -/
def sideSign (j : Fin n) (r : RectB n) : ℤ := if r.right = j then -1 else 1

/-- The sign of a right side on the circle `j`. -/
theorem sideSign_of_right {j : Fin n} {r : RectB n} (hr : r.right = j) : sideSign j r = -1 :=
  if_pos hr

/-- The sign of a left side on the circle `j`. -/
theorem sideSign_of_left {j : Fin n} {r : RectB n} (hl : r.left = j) : sideSign j r = 1 :=
  if_neg fun e => r.left_ne_right (hl.trans e.symm)

/-- The part between the cut rows of the side on the circle `j` of a rectangle: from `b` up to
`a` for a right side, minus the part from `a` up to `b` for a left side. -/
def hexShift (j a b : Fin n) (r : RectB n) : Fin n → ℤ := fun h =>
  if r.right = j then arcInd b a h else -arcInd a b h

/-- The part above the cut row `c` of a side on the right, or minus the part below `c` of a side
on the left, of a rectangle with a side on the circle `j`. -/
def pentShift' (j c : Fin n) (r : RectB n) : Fin n → ℤ := fun h =>
  if r.right = j then arcInd c r.top h else -arcInd r.bottom c h

namespace EmptyRectB

variable {i j : Fin n} (r : EmptyRectB n)

/-- For an empty rectangle with its right side on the circle `j`, the pentagon condition in terms
of the heights of the two states on this circle. -/
theorem pentCond_of_right (hr : r.rect.right = j) (c : Fin n) :
    PentCond j c r.rect ↔ InArc (r.tgt j) (r.src j) c := by
  rw [← hr, r.tgt_right, r.src_right]
  exact ⟨fun hh => hh.2, fun hh => ⟨Or.inl rfl, hh⟩⟩

/-- For an empty rectangle with its left side on the circle `j`, the pentagon condition in terms
of the heights of the two states on this circle. -/
theorem pentCond_of_left (hl : r.rect.left = j) (c : Fin n) :
    PentCond j c r.rect ↔ InArc (r.src j) (r.tgt j) c := by
  rw [← hl, r.tgt_left, r.src_left]
  exact ⟨fun hh => hh.2, fun hh => ⟨Or.inr rfl, hh⟩⟩

/-- An empty rectangle without a side on the circle `j` gives no pentagon. -/
theorem not_pentCond_of_ne (hl : r.rect.left ≠ j) (hr : r.rect.right ≠ j) (c : Fin n) :
    ¬ PentCond j c r.rect :=
  fun hh => hh.1.elim hr hl

/-- For an empty rectangle with its right side on the circle `j`, the hexagon condition in terms
of the heights of the two states on this circle. -/
theorem hexCond_of_right (hr : r.rect.right = j) (a b : Fin n) :
    HexCond j a b r.rect ↔ InArc (r.tgt j) (r.src j) b ∧ InArc b (r.src j) a := by
  rw [← hr, r.tgt_right, r.src_right]
  constructor
  · rintro (⟨-, hh⟩ | ⟨e, -⟩)
    · exact hh
    · exact absurd e r.rect.left_ne_right
  · exact fun hh => Or.inl ⟨rfl, hh⟩

/-- For an empty rectangle with its left side on the circle `j`, the hexagon condition in terms
of the heights of the two states on this circle. -/
theorem hexCond_of_left (hl : r.rect.left = j) (a b : Fin n) :
    HexCond j a b r.rect ↔ InArc (r.src j) (r.tgt j) a ∧ InArc a (r.tgt j) b := by
  rw [← hl, r.tgt_left, r.src_left]
  constructor
  · rintro (⟨e, -⟩ | ⟨-, hh⟩)
    · exact absurd e.symm r.rect.left_ne_right
    · exact hh
  · exact fun hh => Or.inr ⟨rfl, hh⟩

/-- An empty rectangle without a side on the circle `j` gives no hexagon. -/
theorem not_hexCond_of_ne (hl : r.rect.left ≠ j) (hr : r.rect.right ≠ j) (a b : Fin n) :
    ¬ HexCond j a b r.rect := by
  rintro (⟨e, -⟩ | ⟨e, -⟩)
  · exact hr e
  · exact hl e

/-- The shift of the pentagon of an empty rectangle with its right side on the circle `j`. -/
theorem pentShift_of_right (hr : r.rect.right = j) (c : Fin n) :
    pentShift j c r.rect = arcInd (r.tgt j) c := by
  funext x; unfold pentShift; rw [if_pos hr, ← hr, r.tgt_right]

/-- The shift of the pentagon of an empty rectangle with its left side on the circle `j`. -/
theorem pentShift_of_left (hl : r.rect.left = j) (c : Fin n) :
    pentShift j c r.rect = fun x => -arcInd c (r.tgt j) x := by
  have hr : r.rect.right ≠ j := fun e => r.rect.left_ne_right (hl.trans e.symm)
  funext x; unfold pentShift; rw [if_neg hr, ← hl, r.tgt_left]

/-- The shift of the pentagon of the opposite direction of an empty rectangle with its right side
on the circle `j`. -/
theorem pentShift'_of_right (hr : r.rect.right = j) (c : Fin n) :
    pentShift' j c r.rect = arcInd c (r.src j) := by
  funext x; unfold pentShift'; rw [if_pos hr, ← hr, r.src_right]

/-- The shift of the pentagon of the opposite direction of an empty rectangle with its left side
on the circle `j`. -/
theorem pentShift'_of_left (hl : r.rect.left = j) (c : Fin n) :
    pentShift' j c r.rect = fun x => -arcInd (r.src j) c x := by
  have hr : r.rect.right ≠ j := fun e => r.rect.left_ne_right (hl.trans e.symm)
  funext x; unfold pentShift'; rw [if_neg hr, ← hl, r.src_left]

/-- The shift of the hexagon of an empty rectangle with its right side on the circle `j`. -/
theorem hexShift_of_right (hr : r.rect.right = j) (a b : Fin n) :
    hexShift j a b r.rect = arcInd b a := by
  funext x; unfold hexShift; rw [if_pos hr]

/-- The shift of the hexagon of an empty rectangle with its left side on the circle `j`. -/
theorem hexShift_of_left (hl : r.rect.left = j) (a b : Fin n) :
    hexShift j a b r.rect = fun x => -arcInd a b x := by
  have hr : r.rect.right ≠ j := fun e => r.rect.left_ne_right (hl.trans e.symm)
  funext x; unfold hexShift; rw [if_neg hr]

/-- The side on the circle `j` of an empty rectangle with its right side there, in terms of the
heights of the two states on this circle. -/
theorem sideChain_of_right (hij : (j : ℕ) = i + 1) (hr : r.rect.right = j) :
    sideChain i j r.rect = arcInd (r.tgt j) (r.src j) := by
  rw [Grid.sideChain_of_right hij hr, ← hr, r.tgt_right, r.src_right]

/-- The side on the circle `j` of an empty rectangle with its left side there, in terms of the
heights of the two states on this circle. -/
theorem sideChain_of_left (hij : (j : ℕ) = i + 1) (hl : r.rect.left = j) :
    sideChain i j r.rect = fun x => -arcInd (r.src j) (r.tgt j) x := by
  rw [Grid.sideChain_of_left hij hl, ← hl, r.tgt_left, r.src_left]

end EmptyRectB

/-- A function of the shift takes the same value at two shifts that agree in every row. -/
private theorem phi_congr {M : Type*} (Φ : (Fin n → ℤ) → M) {f g : Fin n → ℤ}
    (h : ∀ x, f x = g x) : Φ f = Φ g := by
  rw [funext h]

/-- Minus the indicator of an arc is the indicator of the complementary arc minus one. -/
private theorem phi_neg_arcInd {M : Type*} (Φ : (Fin n → ℤ) → M) {a b : Fin n} (hab : a ≠ b) :
    Φ (fun x => -arcInd a b x) = Φ (fun x => arcInd b a x - 1) :=
  phi_congr Φ fun x => by have := arcInd_compl hab x; omega

section Local

variable {M : Type*} [AddCommGroup M]

/-! ### Pentagons

Two sides that follow each other have a common row `s`; the rows are counted from it. -/

/-- The pentagon term of a single side on the right, through the rows `lo` to `hi`, in terms of
the value of the indicator of the side at the cut row. -/
theorem pent_single_right (Φ : (Fin n → ℤ) → M) {lo hi c : Fin n} :
    (if InArc lo hi c then -Φ (arcInd lo c) else 0) =
      if arcInd lo hi c = 1 then -Φ (arcInd lo c)
      else if arcInd lo hi c = -1 then Φ (fun x => arcInd lo c x - 1) else 0 := by
  by_cases h : InArc lo hi c
  · rw [if_pos h, if_pos (arcInd_of_inArc h)]
  · rw [if_neg h, arcInd_of_not_inArc h]
    norm_num

/-- The pentagon term of a single side on the left, through the rows `lo` to `hi`, in terms of
the value of the indicator of the side at the cut row. -/
theorem pent_single_left (Φ : (Fin n → ℤ) → M) {lo hi c : Fin n} :
    (if InArc lo hi c then Φ (fun x => -arcInd c hi x) else 0) =
      if -arcInd lo hi c = 1 then -Φ (arcInd hi c)
      else if -arcInd lo hi c = -1 then Φ (fun x => arcInd hi c x - 1) else 0 := by
  by_cases h : InArc lo hi c
  · rw [if_pos h, arcInd_of_inArc h, if_neg (by norm_num), if_pos rfl]
    exact phi_neg_arcInd Φ fun e => not_inArc_right (e ▸ h)
  · rw [if_neg h, arcInd_of_not_inArc h]
    norm_num

/-- The pentagon terms of two sides on the right, the first from the row `s` to the row `p` and
the second from the row `u` to the row `s`: at most one of the two terms is present. -/
theorem pent_right_right_signed (Φ : (Fin n → ℤ) → M) {p s u c : Fin n} (hus : u ≠ s)
    (K : u = p ∨ InOpenArc p s u) :
    (if InArc u s c then -Φ (arcInd u c) else 0) +
        (if InArc s p c then -Φ (arcInd s c + arcInd u s) else 0) =
      if arcInd s p c + arcInd u s c = 1 then -Φ (arcInd u c)
      else if arcInd s p c + arcInd u s c = -1 then Φ (fun x => arcInd u c x - 1) else 0 := by
  have hpu : arcPos s p ≤ arcPos s u :=
    K.elim (fun e => e ▸ le_rfl) fun e => (inOpenArc_base_right.1 e).2.le
  by_cases h₁ : InArc s p c
  · have h₂ : ¬ InArc u s c := fun h =>
      absurd (inArc_base_left.1 h₁) (hpu.trans ((inArc_base_right hus).1 h)).not_gt
    rw [if_neg h₂, if_pos h₁, arcInd_of_inArc h₁, arcInd_of_not_inArc h₂, zero_add, add_zero,
      if_pos rfl, neg_inj]
    rw [inArc_base_right hus] at h₂
    refine phi_congr Φ fun x => ?_
    simp only [Pi.add_apply, arcInd, inArc_base_left (a := s), inArc_base_right hus]
    simp only [inArc_iff_arcPos s]
    split_ifs <;> omega
  · rw [if_neg h₁, arcInd_of_not_inArc h₁, add_zero, zero_add]
    exact pent_single_right Φ

/-- The pentagon terms of a side on the right from the row `s` to the row `p` followed by a side
on the left from the row `s` to the row `u`: if both are present, they cancel. -/
theorem pent_right_left_signed (Φ : (Fin n → ℤ) → M) {p s u c : Fin n} :
    (if InArc s u c then Φ (fun x => -arcInd c u x) else 0) +
        (if InArc s p c then -Φ (arcInd s c + fun x => -arcInd s u x) else 0) =
      if arcInd s p c + -arcInd s u c = 1 then -Φ (arcInd u c)
      else if arcInd s p c + -arcInd s u c = -1 then Φ (fun x => arcInd u c x - 1) else 0 := by
  by_cases h₁ : InArc s p c
  · by_cases h₂ : InArc s u c
    · rw [if_pos h₂, if_pos h₁, arcInd_of_inArc h₁, arcInd_of_inArc h₂, if_neg (by norm_num),
        if_neg (by norm_num), add_neg_eq_zero]
      rw [inArc_base_left] at h₂
      refine phi_congr Φ fun x => ?_
      simp only [Pi.add_apply, arcInd, inArc_base_left (a := s)]
      simp only [inArc_iff_arcPos s]
      split_ifs <;> omega
    · rw [if_neg h₂, if_pos h₁, arcInd_of_inArc h₁, arcInd_of_not_inArc h₂, if_pos (by norm_num),
        zero_add, neg_inj]
      rw [inArc_base_left] at h₂
      refine phi_congr Φ fun x => ?_
      simp only [Pi.add_apply, arcInd, inArc_base_left (a := s)]
      simp only [inArc_iff_arcPos s]
      split_ifs <;> omega
  · rw [if_neg h₁, arcInd_of_not_inArc h₁, add_zero, zero_add]
    exact pent_single_left Φ

/-- The pentagon terms of a side on the left from the row `p` to the row `s` followed by a side on
the right from the row `u` to the row `s`: if both are present, they cancel. -/
theorem pent_left_right_signed (Φ : (Fin n → ℤ) → M) {p s u c : Fin n} (hus : u ≠ s) :
    (if InArc u s c then -Φ (arcInd u c) else 0) +
        (if InArc p s c then Φ ((fun x => -arcInd c s x) + arcInd u s) else 0) =
      if -arcInd p s c + arcInd u s c = 1 then -Φ (arcInd u c)
      else if -arcInd p s c + arcInd u s c = -1 then Φ (fun x => arcInd u c x - 1) else 0 := by
  by_cases h₁ : InArc p s c
  · have hcs : c ≠ s := fun e => not_inArc_right (e ▸ h₁)
    by_cases h₂ : InArc u s c
    · rw [if_pos h₂, if_pos h₁, arcInd_of_inArc h₁, arcInd_of_inArc h₂, if_neg (by norm_num),
        if_neg (by norm_num), neg_add_eq_zero]
      rw [inArc_base_right hus] at h₂
      refine phi_congr Φ fun x => ?_
      simp only [Pi.add_apply, arcInd, inArc_base_right hcs, inArc_base_right hus]
      simp only [inArc_iff_arcPos s]
      split_ifs <;> omega
    · rw [if_neg h₂, if_pos h₁, arcInd_of_inArc h₁, arcInd_of_not_inArc h₂, if_neg (by norm_num),
        if_pos (by norm_num), zero_add]
      rw [inArc_base_right hus] at h₂
      refine phi_congr Φ fun x => ?_
      simp only [Pi.add_apply, arcInd, inArc_base_right hcs, inArc_base_right hus]
      simp only [inArc_iff_arcPos s]
      split_ifs <;> omega
  · rw [if_neg h₁, arcInd_of_not_inArc h₁, add_zero, neg_zero, zero_add]
    exact pent_single_right Φ

/-- The pentagon terms of two sides on the left, the first from the row `p` to the row `s` and
the second from the row `s` to the row `u`: at most one of the two terms is present. -/
theorem pent_left_left_signed (Φ : (Fin n → ℤ) → M) {p s u c : Fin n} (hps : p ≠ s)
    (K : u = p ∨ InOpenArc s p u) :
    (if InArc s u c then Φ (fun x => -arcInd c u x) else 0) +
        (if InArc p s c then Φ ((fun x => -arcInd c s x) + fun x => -arcInd s u x) else 0) =
      if -arcInd p s c + -arcInd s u c = 1 then -Φ (arcInd u c)
      else if -arcInd p s c + -arcInd s u c = -1 then Φ (fun x => arcInd u c x - 1) else 0 := by
  have hup : arcPos s u ≤ arcPos s p :=
    K.elim (fun e => e ▸ le_rfl) fun e => (inOpenArc_base_left.1 e).2.le
  by_cases h₁ : InArc p s c
  · have hcs : c ≠ s := fun e => not_inArc_right (e ▸ h₁)
    have h₂ : ¬ InArc s u c := fun h =>
      absurd (inArc_base_left.1 h) (hup.trans ((inArc_base_right hps).1 h₁)).not_gt
    rw [if_neg h₂, if_pos h₁, arcInd_of_inArc h₁, arcInd_of_not_inArc h₂, if_neg (by norm_num),
      if_pos (by norm_num), zero_add]
    rw [inArc_base_left] at h₂
    refine phi_congr Φ fun x => ?_
    simp only [Pi.add_apply, arcInd, inArc_base_left (a := s), inArc_base_right hcs]
    simp only [inArc_iff_arcPos s]
    split_ifs <;> omega
  · rw [if_neg h₁, arcInd_of_not_inArc h₁, add_zero, neg_zero, zero_add]
    exact pent_single_left Φ

/-- **The signed pentagon terms of a composable pair depend only on its domain.** -/
theorem pent_pair_signed {i j : Fin n} (hij : (j : ℕ) = i + 1) {r₁ r₂ : EmptyRectB n}
    (h : r₁.tgt = r₂.src) (c : Fin n) (Φ : (Fin n → ℤ) → M) :
    (if PentCond j c r₂.rect then sideSign j r₂.rect • Φ (pentShift j c r₂.rect) else 0) +
        (if PentCond j c r₁.rect then
          sideSign j r₁.rect • Φ (pentShift j c r₁.rect + sideChain i j r₂.rect) else 0) =
      if sideChain i j r₁.rect c + sideChain i j r₂.rect c = 1 then -Φ (arcInd (r₂.tgt j) c)
      else if sideChain i j r₁.rect c + sideChain i j r₂.rect c = -1 then
        Φ (fun x => arcInd (r₂.tgt j) c x - 1)
      else 0 := by
  have hs : r₂.src j = r₁.tgt j := by rw [h]
  rcases r₁.side_cases j with ⟨hr1, hl1, hb1, ht1, hne1⟩ | ⟨hl1, hr1, hb1, ht1, hne1⟩ |
    ⟨hl1, hr1, he1⟩ <;>
  rcases r₂.side_cases j with ⟨hr2, hl2, hb2, ht2, hne2⟩ | ⟨hl2, hr2, hb2, ht2, hne2⟩ |
    ⟨hl2, hr2, he2⟩
  · -- right, right
    have K : r₂.tgt j = r₁.src j ∨ InOpenArc (r₁.src j) (r₁.tgt j) (r₂.tgt j) := by
      by_cases hl : r₂.rect.left = r₁.rect.left
      · left
        rw [← hb2, r₂.bottom_eq, hl, ← h, r₁.tgt_left, ht1]
      · right
        have := EmptyRectB.inOpenArc_of_right_right h (hr2.trans hr1.symm) hl
        rwa [ht1, hb1, hb2] at this
    rw [sideSign_of_right hr1, sideSign_of_right hr2, neg_one_zsmul, neg_one_zsmul]
    simp only [r₁.pentCond_of_right hr1, r₂.pentCond_of_right hr2, r₁.pentShift_of_right hr1,
      r₂.pentShift_of_right hr2, r₁.sideChain_of_right hij hr1, r₂.sideChain_of_right hij hr2, hs]
    exact pent_right_right_signed Φ (hs ▸ hne2) K
  · -- right, left
    rw [sideSign_of_right hr1, sideSign_of_left hl2, neg_one_zsmul, one_zsmul]
    simp only [r₁.pentCond_of_right hr1, r₂.pentCond_of_left hl2, r₁.pentShift_of_right hr1,
      r₂.pentShift_of_left hl2, r₁.sideChain_of_right hij hr1, r₂.sideChain_of_left hij hl2, hs]
    exact pent_right_left_signed Φ
  · -- right, none
    have hu : r₂.tgt j = r₁.tgt j := he2.trans hs
    simp only [if_neg (r₂.not_pentCond_of_ne hl2 hr2 c), zero_add, sideSign_of_right hr1,
      neg_one_zsmul, r₁.pentCond_of_right hr1, r₁.pentShift_of_right hr1,
      r₁.sideChain_of_right hij hr1, sideChain_of_ne hij hl2 hr2, add_zero, Pi.zero_apply, add_zero,
      hu]
    exact pent_single_right Φ
  · -- left, right
    rw [sideSign_of_left hl1, sideSign_of_right hr2, neg_one_zsmul, one_zsmul]
    simp only [r₁.pentCond_of_left hl1, r₂.pentCond_of_right hr2, r₁.pentShift_of_left hl1,
      r₂.pentShift_of_right hr2, r₁.sideChain_of_left hij hl1, r₂.sideChain_of_right hij hr2, hs]
    exact pent_left_right_signed Φ (hs ▸ hne2)
  · -- left, left
    have K : r₂.tgt j = r₁.src j ∨ InOpenArc (r₁.tgt j) (r₁.src j) (r₂.tgt j) := by
      by_cases hr : r₂.rect.right = r₁.rect.right
      · left
        rw [← ht2, r₂.top_eq, hr, ← h, r₁.tgt_right, hb1]
      · right
        have := EmptyRectB.inOpenArc_of_left_left h (hl2.trans hl1.symm) hr
        rwa [ht1, hb1, ht2] at this
    rw [sideSign_of_left hl1, sideSign_of_left hl2, one_zsmul, one_zsmul]
    simp only [r₁.pentCond_of_left hl1, r₂.pentCond_of_left hl2, r₁.pentShift_of_left hl1,
      r₂.pentShift_of_left hl2, r₁.sideChain_of_left hij hl1, r₂.sideChain_of_left hij hl2, hs]
    exact pent_left_left_signed Φ hne1.symm K
  · -- left, none
    have hu : r₂.tgt j = r₁.tgt j := he2.trans hs
    simp only [if_neg (r₂.not_pentCond_of_ne hl2 hr2 c), zero_add, sideSign_of_left hl1, one_zsmul,
      r₁.pentCond_of_left hl1, r₁.pentShift_of_left hl1, r₁.sideChain_of_left hij hl1,
      sideChain_of_ne hij hl2 hr2, add_zero, Pi.zero_apply, add_zero, hu]
    exact pent_single_left Φ
  · -- none, right
    simp only [if_neg (r₁.not_pentCond_of_ne hl1 hr1 c), add_zero, sideSign_of_right hr2,
      neg_one_zsmul, r₂.pentCond_of_right hr2, r₂.pentShift_of_right hr2,
      r₂.sideChain_of_right hij hr2, sideChain_of_ne hij hl1 hr1, Pi.zero_apply, zero_add, hs]
    exact pent_single_right Φ
  · -- none, left
    simp only [if_neg (r₁.not_pentCond_of_ne hl1 hr1 c), add_zero, sideSign_of_left hl2, one_zsmul,
      r₂.pentCond_of_left hl2, r₂.pentShift_of_left hl2, r₂.sideChain_of_left hij hl2,
      sideChain_of_ne hij hl1 hr1, Pi.zero_apply, zero_add, hs]
    exact pent_single_left Φ
  · -- none, none
    simp only [if_neg (r₁.not_pentCond_of_ne hl1 hr1 c), if_neg (r₂.not_pentCond_of_ne hl2 hr2 c),
      sideChain_of_ne hij hl1 hr1, sideChain_of_ne hij hl2 hr2]
    norm_num

/-! ### Hexagons -/

/-- The hexagon term of a single side on the right, through the rows `lo` to `hi`, in terms of
the values of the indicator of the side at the two cut rows. -/
theorem hex_single_right (Φ : (Fin n → ℤ) → M) {lo hi a b : Fin n} (hab : a ≠ b) :
    (if InArc lo hi b ∧ InArc b hi a then Φ (arcInd b a) else 0) =
      if arcInd lo hi a = 1 ∧ arcInd lo hi b = 1 ∧ ¬ InArc lo b a then Φ (arcInd b a)
      else if arcInd lo hi a = -1 ∧ arcInd lo hi b = -1 ∧ InArc lo b a then
        Φ (fun x => arcInd b a x - 1)
      else 0 := by
  have e1 : arcInd lo hi a = 1 ↔ InArc lo hi a := by
    unfold arcInd; split_ifs <;> simp [*]
  have e2 : arcInd lo hi b = 1 ↔ InArc lo hi b := by
    unfold arcInd; split_ifs <;> simp [*]
  have e3 : ¬ arcInd lo hi a = -1 := by
    unfold arcInd; split_ifs <;> norm_num
  have hne : arcPos lo a ≠ arcPos lo b := fun e => hab (arcPos_injective lo e)
  simp only [e1, e2, e3, false_and, if_false, inArc_base_left (a := lo)]
  simp only [inArc_iff_arcPos lo]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The hexagon term of a single side on the left, through the rows `lo` to `hi`, in terms of
the values of the indicator of the side at the two cut rows. -/
theorem hex_single_left (Φ : (Fin n → ℤ) → M) {lo hi a b : Fin n} (hab : a ≠ b) :
    (if InArc lo hi a ∧ InArc a hi b then Φ (fun x => -arcInd a b x) else 0) =
      if -arcInd lo hi a = 1 ∧ -arcInd lo hi b = 1 ∧ ¬ InArc hi b a then Φ (arcInd b a)
      else if -arcInd lo hi a = -1 ∧ -arcInd lo hi b = -1 ∧ InArc hi b a then
        Φ (fun x => arcInd b a x - 1)
      else 0 := by
  have e1 : -arcInd lo hi a = -1 ↔ InArc lo hi a := by
    unfold arcInd; split_ifs <;> simp [*]
  have e2 : -arcInd lo hi b = -1 ↔ InArc lo hi b := by
    unfold arcInd; split_ifs <;> simp [*]
  have e3 : ¬ -arcInd lo hi a = 1 := by
    unfold arcInd; split_ifs <;> norm_num
  have hne : arcPos lo a ≠ arcPos lo b := fun e => hab (arcPos_injective lo e)
  simp only [e1, e2, e3, false_and, if_false, phi_neg_arcInd Φ hab, inArc_base_left (a := lo)]
  simp only [inArc_iff_arcPos lo]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The hexagon terms of two sides on the right, the first from the row `s` to the row `p` and
the second from the row `u` to the row `s`, in terms of the values of the sum of the two
indicators at the two cut rows: at most one of the three terms is present. -/
theorem hex_right_right_signed (Φ : (Fin n → ℤ) → M) {p s u a b : Fin n}
    (hab : a ≠ b) (hps : p ≠ s) (hus : u ≠ s) (K : u = p ∨ InOpenArc p s u) :
    (if InArc u s b ∧ InArc b s a then Φ (arcInd b a) else 0) +
        (if InArc s p b ∧ InArc b p a then Φ (arcInd b a) else 0) +
        (if InArc s p a ∧ InArc u s b then Φ (arcInd s a + arcInd b s) else 0) =
      if arcInd s p a + arcInd u s a = 1 ∧ arcInd s p b + arcInd u s b = 1 ∧ ¬ InArc u b a then
        Φ (arcInd b a)
      else if arcInd s p a + arcInd u s a = -1 ∧ arcInd s p b + arcInd u s b = -1 ∧
          InArc u b a then
        Φ (fun x => arcInd b a x - 1)
      else 0 := by
  have hpu : arcPos s p ≤ arcPos s u :=
    K.elim (fun e => e ▸ le_rfl) fun e => (inOpenArc_base_right.1 e).2.le
  have t3 : (if InArc s p a ∧ InArc u s b then Φ (arcInd s a + arcInd b s) else 0) =
      if InArc s p a ∧ InArc u s b then Φ (arcInd b a) else 0 := by
    split_ifs with hc
    · have hbs : b ≠ s := fun e => not_inArc_right (e ▸ hc.2)
      rw [inArc_base_left (a := s), inArc_base_right hus] at hc
      refine phi_congr Φ fun x => ?_
      simp only [Pi.add_apply, arcInd, inArc_base_left (a := s), inArc_base_right hbs]
      simp only [inArc_iff_arcPos s]
      split_ifs <;> omega
    · rfl
  have e1 : arcInd s p a + arcInd u s a = 1 ↔
      (InArc s p a ∧ ¬ InArc u s a) ∨ (¬ InArc s p a ∧ InArc u s a) := by
    unfold arcInd; split_ifs <;> simp [*]
  have e2 : arcInd s p b + arcInd u s b = 1 ↔
      (InArc s p b ∧ ¬ InArc u s b) ∨ (¬ InArc s p b ∧ InArc u s b) := by
    unfold arcInd; split_ifs <;> simp [*]
  have e3 : ¬ arcInd s p a + arcInd u s a = -1 := by
    unfold arcInd; split_ifs <;> omega
  have hne : arcPos s a ≠ arcPos s b := fun e => hab (arcPos_injective s e)
  have hs : arcPos s s = 0 := arcPos_self s
  have hp := arcPos_pos hps
  rw [t3]
  simp only [e1, e2, e3, false_and, if_false, inArc_base_left (a := s), inArc_base_right hus]
  simp only [inArc_iff_arcPos s]
  clear t3 e1 e2 e3
  split_ifs <;> (try simp only [add_zero, zero_add]) <;> (exfalso; omega)

/-- The hexagon terms of two sides on the left, the first from the row `p` to the row `s` and
the second from the row `s` to the row `u`, in terms of the values of the sum of the two
indicators at the two cut rows: at most one of the three terms is present. -/
theorem hex_left_left_signed (Φ : (Fin n → ℤ) → M) {p s u a b : Fin n}
    (hab : a ≠ b) (hps : p ≠ s) (hus : u ≠ s) (K : u = p ∨ InOpenArc s p u) :
    (if InArc s u a ∧ InArc a u b then Φ (fun x => -arcInd a b x) else 0) +
        (if InArc p s a ∧ InArc a s b then Φ (fun x => -arcInd a b x) else 0) +
        (if InArc p s a ∧ InArc s u b then
          Φ ((fun x => -arcInd a s x) + fun x => -arcInd s b x) else 0) =
      if -arcInd p s a + -arcInd s u a = 1 ∧ -arcInd p s b + -arcInd s u b = 1 ∧
          ¬ InArc u b a then
        Φ (arcInd b a)
      else if -arcInd p s a + -arcInd s u a = -1 ∧ -arcInd p s b + -arcInd s u b = -1 ∧
          InArc u b a then
        Φ (fun x => arcInd b a x - 1)
      else 0 := by
  have hup : arcPos s u ≤ arcPos s p :=
    K.elim (fun e => e ▸ le_rfl) fun e => (inOpenArc_base_left.1 e).2.le
  have t3 : (if InArc p s a ∧ InArc s u b then
        Φ ((fun x => -arcInd a s x) + fun x => -arcInd s b x) else 0) =
      if InArc p s a ∧ InArc s u b then Φ (fun x => arcInd b a x - 1) else 0 := by
    split_ifs with hc
    · have has : a ≠ s := fun e => not_inArc_right (e ▸ hc.1)
      rw [inArc_base_left (a := s), inArc_base_right hps] at hc
      refine phi_congr Φ fun x => ?_
      simp only [Pi.add_apply, arcInd, inArc_base_left (a := s), inArc_base_right has]
      simp only [inArc_iff_arcPos s]
      split_ifs <;> omega
    · rfl
  have e1 : -arcInd p s a + -arcInd s u a = -1 ↔
      (InArc p s a ∧ ¬ InArc s u a) ∨ (¬ InArc p s a ∧ InArc s u a) := by
    unfold arcInd; split_ifs <;> simp [*]
  have e2 : -arcInd p s b + -arcInd s u b = -1 ↔
      (InArc p s b ∧ ¬ InArc s u b) ∨ (¬ InArc p s b ∧ InArc s u b) := by
    unfold arcInd; split_ifs <;> simp [*]
  have e3 : ¬ -arcInd p s a + -arcInd s u a = 1 := by
    unfold arcInd; split_ifs <;> omega
  have hne : arcPos s a ≠ arcPos s b := fun e => hab (arcPos_injective s e)
  have hs : arcPos s s = 0 := arcPos_self s
  have hu := arcPos_pos hus
  rw [t3, phi_neg_arcInd Φ hab]
  simp only [e1, e2, e3, false_and, if_false, inArc_base_left (a := s), inArc_base_right hps]
  simp only [inArc_iff_arcPos s]
  clear t3 e1 e2 e3
  split_ifs <;> (try simp only [add_zero, zero_add]) <;> (exfalso; omega)

/-- The hexagon terms of a side on the right from the row `s` to the row `p` followed by a side
on the left from the row `s` to the row `u`, the term of the two pentagons with the opposite
sign, in terms of the values of the difference of the two indicators at the two cut rows. -/
theorem hex_right_left_signed (Φ : (Fin n → ℤ) → M) {p s u a b : Fin n} (hab : a ≠ b) :
    (if InArc s u a ∧ InArc a u b then Φ (fun x => -arcInd a b x) else 0) +
        (if InArc s p b ∧ InArc b p a then Φ (arcInd b a) else 0) +
        (if InArc s p a ∧ InArc s u b then -Φ (arcInd s a + fun x => -arcInd s b x) else 0) =
      if arcInd s p a + -arcInd s u a = 1 ∧ arcInd s p b + -arcInd s u b = 1 ∧
          ¬ InArc u b a then
        Φ (arcInd b a)
      else if arcInd s p a + -arcInd s u a = -1 ∧ arcInd s p b + -arcInd s u b = -1 ∧
          InArc u b a then
        Φ (fun x => arcInd b a x - 1)
      else 0 := by
  have t3 : (if InArc s p a ∧ InArc s u b then
        -Φ (arcInd s a + fun x => -arcInd s b x) else 0) =
      if InArc s p a ∧ InArc s u b then
        (if InArc s b a then -Φ (fun x => arcInd b a x - 1) else -Φ (arcInd b a)) else 0 := by
    split_ifs with hc hd
    all_goals
      first
      | rfl
      | rw [inArc_base_left] at hd
        rw [neg_inj]
        refine phi_congr Φ fun x => ?_
        simp only [Pi.add_apply, arcInd, inArc_base_left (a := s)]
        simp only [inArc_iff_arcPos s]
        split_ifs <;> omega
  have e1 : arcInd s p a + -arcInd s u a = 1 ↔ InArc s p a ∧ ¬ InArc s u a := by
    unfold arcInd; split_ifs <;> simp [*]
  have e2 : arcInd s p b + -arcInd s u b = 1 ↔ InArc s p b ∧ ¬ InArc s u b := by
    unfold arcInd; split_ifs <;> simp [*]
  have e3 : arcInd s p a + -arcInd s u a = -1 ↔ ¬ InArc s p a ∧ InArc s u a := by
    unfold arcInd; split_ifs <;> simp [*]
  have e4 : arcInd s p b + -arcInd s u b = -1 ↔ ¬ InArc s p b ∧ InArc s u b := by
    unfold arcInd; split_ifs <;> simp [*]
  have hne : arcPos s a ≠ arcPos s b := fun e => hab (arcPos_injective s e)
  rw [t3, phi_neg_arcInd Φ hab]
  simp only [e1, e2, e3, e4, inArc_base_left (a := s)]
  simp only [inArc_iff_arcPos s]
  clear t3 e1 e2 e3 e4
  split_ifs <;> (try simp only [add_zero, zero_add, add_neg_cancel]) <;> (exfalso; omega)

/-- The hexagon terms of a side on the left from the row `p` to the row `s` followed by a side
on the right from the row `u` to the row `s`, the term of the two pentagons with the opposite
sign, in terms of the values of the difference of the two indicators at the two cut rows. -/
theorem hex_left_right_signed (Φ : (Fin n → ℤ) → M) {p s u a b : Fin n}
    (hab : a ≠ b) (hps : p ≠ s) (hus : u ≠ s) :
    (if InArc u s b ∧ InArc b s a then Φ (arcInd b a) else 0) +
        (if InArc p s a ∧ InArc a s b then Φ (fun x => -arcInd a b x) else 0) +
        (if InArc p s a ∧ InArc u s b then -Φ ((fun x => -arcInd a s x) + arcInd b s) else 0) =
      if -arcInd p s a + arcInd u s a = 1 ∧ -arcInd p s b + arcInd u s b = 1 ∧
          ¬ InArc u b a then
        Φ (arcInd b a)
      else if -arcInd p s a + arcInd u s a = -1 ∧ -arcInd p s b + arcInd u s b = -1 ∧
          InArc u b a then
        Φ (fun x => arcInd b a x - 1)
      else 0 := by
  have hs : arcPos s s = 0 := arcPos_self s
  have hne : arcPos s a ≠ arcPos s b := fun e => hab (arcPos_injective s e)
  have t3 : (if InArc p s a ∧ InArc u s b then
        -Φ ((fun x => -arcInd a s x) + arcInd b s) else 0) =
      if InArc p s a ∧ InArc u s b then
        (if InArc a s b then -Φ (fun x => arcInd b a x - 1) else -Φ (arcInd b a)) else 0 := by
    by_cases hc : InArc p s a ∧ InArc u s b
    · have has : a ≠ s := fun e => not_inArc_right (e ▸ hc.1)
      have hbs : b ≠ s := fun e => not_inArc_right (e ▸ hc.2)
      have hb := arcPos_pos hbs
      rw [if_pos hc, if_pos hc]
      split_ifs with hd
      all_goals
        rw [inArc_base_right has] at hd
        rw [neg_inj]
        refine phi_congr Φ fun x => ?_
        simp only [Pi.add_apply, arcInd, inArc_base_right has, inArc_base_right hbs]
        simp only [inArc_iff_arcPos s]
        split_ifs <;> omega
    · rw [if_neg hc, if_neg hc]
  have e1 : -arcInd p s a + arcInd u s a = 1 ↔ ¬ InArc p s a ∧ InArc u s a := by
    unfold arcInd; split_ifs <;> simp [*]
  have e2 : -arcInd p s b + arcInd u s b = 1 ↔ ¬ InArc p s b ∧ InArc u s b := by
    unfold arcInd; split_ifs <;> simp [*]
  have e3 : -arcInd p s a + arcInd u s a = -1 ↔ InArc p s a ∧ ¬ InArc u s a := by
    unfold arcInd; split_ifs <;> simp [*]
  have e4 : -arcInd p s b + arcInd u s b = -1 ↔ InArc p s b ∧ ¬ InArc u s b := by
    unfold arcInd; split_ifs <;> simp [*]
  have hp := arcPos_pos hps
  have hu := arcPos_pos hus
  rw [t3, phi_neg_arcInd Φ hab]
  simp only [e1, e2, e3, e4, inArc_base_right hps, inArc_base_right hus]
  simp only [inArc_iff_arcPos s]
  clear t3 e1 e2 e3 e4
  split_ifs <;> (try simp only [add_zero, zero_add, add_neg_cancel]) <;> (exfalso; omega)

/-- **The signed hexagon terms of a composable pair depend only on its domain.** -/
theorem hex_pair_signed {i j : Fin n} (hij : (j : ℕ) = i + 1) {r₁ r₂ : EmptyRectB n}
    (h : r₁.tgt = r₂.src) {a b : Fin n} (hab : a ≠ b) (Φ : (Fin n → ℤ) → M) :
    (if HexCond j a b r₂.rect then Φ (hexShift j a b r₂.rect) else 0) +
        (if HexCond j a b r₁.rect then Φ (hexShift j a b r₁.rect) else 0) +
        (if PentCond j a r₁.rect ∧ PentCond j b r₂.rect then
          (sideSign j r₁.rect * sideSign j r₂.rect) •
            Φ (pentShift j a r₁.rect + pentShift' j b r₂.rect) else 0) =
      if sideChain i j r₁.rect a + sideChain i j r₂.rect a = 1 ∧
          sideChain i j r₁.rect b + sideChain i j r₂.rect b = 1 ∧ ¬ InArc (r₂.tgt j) b a then
        Φ (arcInd b a)
      else if sideChain i j r₁.rect a + sideChain i j r₂.rect a = -1 ∧
          sideChain i j r₁.rect b + sideChain i j r₂.rect b = -1 ∧ InArc (r₂.tgt j) b a then
        Φ (fun x => arcInd b a x - 1)
      else 0 := by
  have hs : r₂.src j = r₁.tgt j := by rw [h]
  rcases r₁.side_cases j with ⟨hr1, hl1, hb1, ht1, hne1⟩ | ⟨hl1, hr1, hb1, ht1, hne1⟩ |
    ⟨hl1, hr1, he1⟩ <;>
  rcases r₂.side_cases j with ⟨hr2, hl2, hb2, ht2, hne2⟩ | ⟨hl2, hr2, hb2, ht2, hne2⟩ |
    ⟨hl2, hr2, he2⟩
  · -- right, right
    have K : r₂.tgt j = r₁.src j ∨ InOpenArc (r₁.src j) (r₁.tgt j) (r₂.tgt j) := by
      by_cases hl : r₂.rect.left = r₁.rect.left
      · left
        rw [← hb2, r₂.bottom_eq, hl, ← h, r₁.tgt_left, ht1]
      · right
        have := EmptyRectB.inOpenArc_of_right_right h (hr2.trans hr1.symm) hl
        rwa [ht1, hb1, hb2] at this
    have hus : r₂.tgt j ≠ r₁.tgt j := by rw [← hs]; exact hne2
    rw [sideSign_of_right hr1, sideSign_of_right hr2, neg_mul_neg, one_mul, one_zsmul]
    simp only [r₁.hexCond_of_right hr1, r₂.hexCond_of_right hr2, r₁.pentCond_of_right hr1,
      r₂.pentCond_of_right hr2, r₁.hexShift_of_right hr1, r₂.hexShift_of_right hr2,
      r₁.pentShift_of_right hr1, r₂.pentShift'_of_right hr2, r₁.sideChain_of_right hij hr1,
      r₂.sideChain_of_right hij hr2, hs]
    exact hex_right_right_signed Φ hab hne1.symm hus K
  · -- right, left
    have hus : r₂.tgt j ≠ r₁.tgt j := by rw [← hs]; exact hne2
    rw [sideSign_of_right hr1, sideSign_of_left hl2, mul_one, neg_one_zsmul]
    simp only [r₁.hexCond_of_right hr1, r₂.hexCond_of_left hl2, r₁.pentCond_of_right hr1,
      r₂.pentCond_of_left hl2, r₁.hexShift_of_right hr1, r₂.hexShift_of_left hl2,
      r₁.pentShift_of_right hr1, r₂.pentShift'_of_left hl2, r₁.sideChain_of_right hij hr1,
      r₂.sideChain_of_left hij hl2, hs]
    exact hex_right_left_signed Φ hab
  · -- right, none
    have hu : r₂.tgt j = r₁.tgt j := he2.trans hs
    simp only [r₁.hexCond_of_right hr1, if_neg (r₂.not_hexCond_of_ne hl2 hr2 a b),
      r₂.not_pentCond_of_ne hl2 hr2 b, and_false, if_false, r₁.hexShift_of_right hr1,
      r₁.sideChain_of_right hij hr1, sideChain_of_ne hij hl2 hr2, Pi.zero_apply, add_zero,
      zero_add, hu]
    exact hex_single_right Φ hab
  · -- left, right
    have hus : r₂.tgt j ≠ r₁.tgt j := by rw [← hs]; exact hne2
    rw [sideSign_of_left hl1, sideSign_of_right hr2, one_mul, neg_one_zsmul]
    simp only [r₁.hexCond_of_left hl1, r₂.hexCond_of_right hr2, r₁.pentCond_of_left hl1,
      r₂.pentCond_of_right hr2, r₁.hexShift_of_left hl1, r₂.hexShift_of_right hr2,
      r₁.pentShift_of_left hl1, r₂.pentShift'_of_right hr2, r₁.sideChain_of_left hij hl1,
      r₂.sideChain_of_right hij hr2, hs]
    exact hex_left_right_signed Φ hab hne1.symm hus
  · -- left, left
    have K : r₂.tgt j = r₁.src j ∨ InOpenArc (r₁.tgt j) (r₁.src j) (r₂.tgt j) := by
      by_cases hr : r₂.rect.right = r₁.rect.right
      · left
        rw [← ht2, r₂.top_eq, hr, ← h, r₁.tgt_right, hb1]
      · right
        have := EmptyRectB.inOpenArc_of_left_left h (hl2.trans hl1.symm) hr
        rwa [ht1, hb1, ht2] at this
    have hus : r₂.tgt j ≠ r₁.tgt j := by rw [← hs]; exact hne2
    rw [sideSign_of_left hl1, sideSign_of_left hl2, one_mul, one_zsmul]
    simp only [r₁.hexCond_of_left hl1, r₂.hexCond_of_left hl2, r₁.pentCond_of_left hl1,
      r₂.pentCond_of_left hl2, r₁.hexShift_of_left hl1, r₂.hexShift_of_left hl2,
      r₁.pentShift_of_left hl1, r₂.pentShift'_of_left hl2, r₁.sideChain_of_left hij hl1,
      r₂.sideChain_of_left hij hl2, hs]
    exact hex_left_left_signed Φ hab hne1.symm hus K
  · -- left, none
    have hu : r₂.tgt j = r₁.tgt j := he2.trans hs
    simp only [r₁.hexCond_of_left hl1, if_neg (r₂.not_hexCond_of_ne hl2 hr2 a b),
      r₂.not_pentCond_of_ne hl2 hr2 b, and_false, if_false, r₁.hexShift_of_left hl1,
      r₁.sideChain_of_left hij hl1, sideChain_of_ne hij hl2 hr2, Pi.zero_apply, add_zero,
      zero_add, hu]
    exact hex_single_left Φ hab
  · -- none, right
    simp only [r₂.hexCond_of_right hr2, if_neg (r₁.not_hexCond_of_ne hl1 hr1 a b),
      r₁.not_pentCond_of_ne hl1 hr1 a, false_and, if_false, r₂.hexShift_of_right hr2,
      r₂.sideChain_of_right hij hr2, sideChain_of_ne hij hl1 hr1, Pi.zero_apply, add_zero,
      zero_add, hs]
    exact hex_single_right Φ hab
  · -- none, left
    simp only [r₂.hexCond_of_left hl2, if_neg (r₁.not_hexCond_of_ne hl1 hr1 a b),
      r₁.not_pentCond_of_ne hl1 hr1 a, false_and, if_false, r₂.hexShift_of_left hl2,
      r₂.sideChain_of_left hij hl2, sideChain_of_ne hij hl1 hr1, Pi.zero_apply, add_zero,
      zero_add, hs]
    exact hex_single_left Φ hab
  · -- none, none
    simp only [if_neg (r₁.not_hexCond_of_ne hl1 hr1 a b),
      if_neg (r₂.not_hexCond_of_ne hl2 hr2 a b), r₁.not_pentCond_of_ne hl1 hr1 a, false_and,
      if_false, sideChain_of_ne hij hl1 hr1, sideChain_of_ne hij hl2 hr2, Pi.zero_apply,
      add_zero]
    norm_num

end Local

/-! ### The chains of the terms -/

/-- The 2-chain with value `E h` at the cell `(j, h)`, value `-E h` at the cell `(i, h)` and
zero elsewhere: the rows counted by `E`, shifted from the column `i` to the column `j`. -/
def colShiftFun (i j : Fin n) (E : Fin n → ℤ) : Fin n × Fin n → ℤ := fun p =>
  if p.1 = j then E p.2 else if p.1 = i then -E p.2 else 0

/-- The shift from the column `i` to the column `j` is additive in the function of the rows. -/
theorem colShiftFun_add (i j : Fin n) (E E' : Fin n → ℤ) :
    colShiftFun i j (E + E') = colShiftFun i j E + colShiftFun i j E' := by
  funext p
  unfold colShiftFun
  simp only [Pi.add_apply]
  split_ifs <;> ring

/-- The shift of the rows of an arc from the column `i` to the column `j`. -/
theorem colShift_eq_colShiftFun {i j : Fin n} (hne : i ≠ j) (a b : Fin n) :
    colShift i j a b = colShiftFun i j (arcInd a b) := by
  funext p
  obtain ⟨k, h⟩ := p
  unfold colShift colShiftFun
  by_cases h1 : k = j
  · subst h1
    simp [hne.symm]
  · by_cases h3 : k = i
    · subst h3
      simp [hne]
    · simp [h1, h3]

/-- The shift of the rows of an arc from the column `i` to the column `j`, minus the whole
difference of the two columns. -/
theorem colShift_sub_colDelta {i j : Fin n} (hne : i ≠ j) (a b : Fin n) :
    colShift i j a b - colDelta i j = colShiftFun i j (fun y => arcInd a b y - 1) := by
  funext p
  obtain ⟨k, h⟩ := p
  unfold colShift colDelta colShiftFun
  simp only [Pi.sub_apply]
  by_cases h1 : k = j
  · subst h1
    simp [hne.symm]
  · by_cases h3 : k = i
    · subst h3
      simp [hne]
      ring
    · simp [h1, h3]

/-- The 2-chain of a rectangle with the columns `i` and `j` exchanged is its 2-chain with its
side on the circle `j` shifted from the column `i` to the column `j`. -/
theorem swapChain_eq {i j : Fin n} (hne : i ≠ j) (r : RectB n) :
    swapChain i j r = r.chain + colShiftFun i j (sideChain i j r) := by
  funext p
  obtain ⟨k, h⟩ := p
  unfold swapChain colShiftFun sideChain
  simp only [Pi.add_apply]
  by_cases h1 : k = j
  · subst h1
    rw [if_pos rfl, Equiv.swap_apply_right]
    ring
  · by_cases h2 : k = i
    · subst h2
      rw [if_neg h1, if_pos rfl, Equiv.swap_apply_left]
      ring
    · rw [if_neg h1, if_neg h2, Equiv.swap_apply_of_ne_of_ne h2 h1]
      ring

/-- The 2-chain of the hexagon of a rectangle is its 2-chain with the rows of `Grid.hexShift`
shifted from the column `i` to the column `j`. -/
theorem hexChain_eq {i j : Fin n} (hne : i ≠ j) (a b : Fin n) (r : RectB n) :
    hexChain i j a b r = r.chain + colShiftFun i j (hexShift j a b r) := by
  unfold hexChain
  by_cases hr : r.right = j
  · rw [if_pos hr, colShift_eq_colShiftFun hne]
    congr 2
    funext y
    unfold hexShift
    rw [if_pos hr]
  · rw [if_neg hr, colShift_eq_colShiftFun hne, sub_eq_add_neg]
    congr 1
    funext p
    unfold colShiftFun hexShift
    simp only [Pi.neg_apply, if_neg hr]
    split_ifs <;> ring

/-- No cell of a rectangle lies in the column to the right of its right side. -/
theorem arcInd_right_self (l r : Fin n) : arcInd l r r = 0 := by
  refine if_neg fun h => ?_
  simp only [InArc] at h
  omega

/-- The cells of a rectangle in the column to the right of its left side. -/
theorem arcInd_left_self {l r : Fin n} (h : l ≠ r) : arcInd l r l = 1 := by
  refine if_pos ?_
  simp only [InArc]
  omega

/-- A rectangle with its right side on the circle `j` meets the column `i` to the left of this
circle. -/
theorem arcInd_right_pred {i j l : Fin n} (hij : (j : ℕ) = i + 1) (h : l ≠ j) :
    arcInd l j i = 1 := by
  refine if_pos ?_
  simp only [InArc]
  omega

/-- A rectangle with its left side on the circle `j` does not meet the column `i` to the left of
this circle. -/
theorem arcInd_left_pred {i j : Fin n} (hij : (j : ℕ) = i + 1) (r : Fin n) :
    arcInd j r i = 0 := by
  refine if_neg fun h => ?_
  simp only [InArc] at h
  omega

/-- The 2-chain of the pentagon of a rectangle with a side on the circle `j` passing the bottom
of the row `c` is its 2-chain with the rows of `Grid.pentShift` shifted from the column `i` to
the column `j`. -/
theorem pentChain_eq_of_pentCond {i j : Fin n} (hij : (j : ℕ) = i + 1) {c : Fin n} {r : RectB n}
    (h : PentCond j c r) :
    pentChain j i c r = r.chain + colShiftFun i j (pentShift j c r) := by
  obtain ⟨hs, hc⟩ := h
  have hbt := r.bottom_ne_top
  have hlr := r.left_ne_right
  funext p
  obtain ⟨k, y⟩ := p
  unfold pentChain colShiftFun pentShift
  simp only [Pi.add_apply, RectB.chain_apply]
  rcases hs with hr | hl
  · have hl : r.left ≠ j := fun e => hlr (e.trans hr.symm)
    rw [if_pos hr]
    by_cases h1 : k = j
    · rw [if_pos h1, if_pos h1, h1, ← hr, arcInd_right_self]
      ring
    · by_cases h3 : k = i
      · have e := arcInd_right_pred hij hl
        rw [← hr] at e
        rw [if_neg h1, if_pos h3, if_neg h1, if_pos h3, h3, e]
        simp only [arcInd, inArc_base_left (a := r.bottom)] at hc ⊢
        simp only [inArc_iff_arcPos r.bottom]
        split_ifs <;> omega
      · rw [if_neg h1, if_neg h3, if_neg h1, if_neg h3]
        ring
  · have hr : r.right ≠ j := fun e => hlr (hl.trans e.symm)
    rw [if_neg hr]
    by_cases h1 : k = j
    · have e := arcInd_left_self hlr
      rw [if_pos h1, if_pos h1, h1, ← hl, e]
      simp only [arcInd, inArc_base_left (a := r.bottom)] at hc ⊢
      simp only [inArc_iff_arcPos r.bottom]
      split_ifs <;> omega
    · by_cases h3 : k = i
      · have e := arcInd_left_pred hij r.right
        rw [← hl] at e
        rw [if_neg h1, if_pos h3, if_neg h1, if_pos h3, h3, e]
        ring
      · rw [if_neg h1, if_neg h3, if_neg h1, if_neg h3]
        ring

/-- The 2-chain of the pentagon of the opposite direction of a rectangle with a side on the
circle `j` passing the bottom of the row `c` is its 2-chain with the rows of `Grid.pentShift'`
shifted from the column `i` to the column `j`. -/
theorem pentChain_eq_of_pentCond' {i j : Fin n} (hij : (j : ℕ) = i + 1) {c : Fin n} {r : RectB n}
    (h : PentCond j c r) :
    pentChain i j c r = r.chain + colShiftFun i j (pentShift' j c r) := by
  obtain ⟨hs, hc⟩ := h
  have hbt := r.bottom_ne_top
  have hlr := r.left_ne_right
  have hne : i ≠ j := by intro e; rw [e] at hij; omega
  funext p
  obtain ⟨k, y⟩ := p
  unfold pentChain colShiftFun pentShift'
  simp only [Pi.add_apply, RectB.chain_apply]
  rcases hs with hr | hl
  · have hl : r.left ≠ j := fun e => hlr (e.trans hr.symm)
    rw [if_pos hr]
    by_cases h1 : k = j
    · have h3 : k ≠ i := fun e => hne (e.symm.trans h1)
      rw [if_neg h3, if_pos h1, if_pos h1, h1, ← hr, arcInd_right_self]
      ring
    · by_cases h3 : k = i
      · have e := arcInd_right_pred hij hl
        rw [← hr] at e
        rw [if_pos h3, if_neg h1, if_pos h3, h3, e]
        simp only [arcInd, inArc_base_left (a := r.bottom)] at hc ⊢
        simp only [inArc_iff_arcPos r.bottom]
        split_ifs <;> omega
      · rw [if_neg h3, if_neg h1, if_neg h1, if_neg h3]
        ring
  · have hr : r.right ≠ j := fun e => hlr (hl.trans e.symm)
    rw [if_neg hr]
    by_cases h1 : k = j
    · have h3 : k ≠ i := fun e => hne (e.symm.trans h1)
      have e := arcInd_left_self hlr
      rw [if_neg h3, if_pos h1, if_pos h1, h1, ← hl, e]
      simp only [arcInd, inArc_base_left (a := r.bottom)] at hc ⊢
      simp only [inArc_iff_arcPos r.bottom]
      split_ifs <;> omega
    · by_cases h3 : k = i
      · have e := arcInd_left_pred hij r.right
        rw [← hl] at e
        rw [if_pos h3, if_neg h1, if_pos h3, h3, e]
        ring
      · rw [if_neg h3, if_neg h1, if_neg h1, if_neg h3]
        ring

/-- The final height `z` lies in the rows after `a` up to `b` exactly when, going upwards from
`z`, the row `b` comes before the row `a`. -/
theorem inArc_finRotate_finRotate_iff {a b z : Fin n} (hab : a ≠ b) :
    InArc (finRotate n a) (finRotate n b) z ↔ ¬ InArc z b a := by
  have ha := coe_finRotate_eq a
  have hb := coe_finRotate_eq b
  simp only [InArc]
  split_ifs at ha hb <;> omega

/-! ### The signed terms of one juxtaposition and their sums -/

section Terms

variable {i j : Fin n} {M : Type*} [AddCommGroup M]

/-- **The signed terms of one juxtaposition in the identity of the pentagons.**  For two empty
rectangles `r₁`, `r₂` with `r₂` starting where `r₁` ends, the term of `r₁` followed by the
pentagon of `r₂` plus the term of the pentagon of `r₁` followed by `r₂` in the commuted diagram,
each with the sign of the side of its pentagon, is `Grid.pentJuxtTerm` of the 2-chain `D` of the
juxtaposition and the final state, multiplied by minus the jump of `D` across the circle `j` in
the row `ra`. -/
theorem pent_terms_eq_signed (hij : (i : ℕ) + 1 = j) (ra : Fin n)
    (F : (Fin n × Fin n → ℤ) → Equiv.Perm (Fin n) → M) (r₁ r₂ : EmptyRectB n)
    (h : r₁.tgt = r₂.src) :
    (if PentCond j ra r₂.rect then
        sideSign j r₂.rect • F (r₁.rect.chain + pentChain j i ra r₂.rect) r₂.tgt else 0) +
      (if PentCond j ra r₁.rect then
        sideSign j r₁.rect • F (pentChain j i ra r₁.rect + swapChain i j r₂.rect) r₂.tgt
        else 0) =
      (juxt r₁ r₂ (j, ra) - juxt r₁ r₂ (i, ra)) •
        pentJuxtTerm i j ra F (juxt r₁ r₂) r₂.tgt := by
  have hij' : (j : ℕ) = i + 1 := hij.symm
  have hne : i ≠ j := by intro e; rw [e] at hij; omega
  have l1 : (if PentCond j ra r₂.rect then
        sideSign j r₂.rect • F (r₁.rect.chain + pentChain j i ra r₂.rect) r₂.tgt else 0) =
      if PentCond j ra r₂.rect then
        sideSign j r₂.rect • F (juxt r₁ r₂ + colShiftFun i j (pentShift j ra r₂.rect)) r₂.tgt
      else 0 := by
    split_ifs with hp
    · rw [pentChain_eq_of_pentCond hij' hp]
      unfold juxt
      rw [add_assoc]
    · rfl
  have l2 : (if PentCond j ra r₁.rect then
        sideSign j r₁.rect • F (pentChain j i ra r₁.rect + swapChain i j r₂.rect) r₂.tgt
        else 0) =
      if PentCond j ra r₁.rect then
        sideSign j r₁.rect •
          F (juxt r₁ r₂ + colShiftFun i j (pentShift j ra r₁.rect + sideChain i j r₂.rect)) r₂.tgt
      else 0 := by
    split_ifs with hp
    · rw [pentChain_eq_of_pentCond hij' hp, swapChain_eq hne, colShiftFun_add]
      unfold juxt
      congr 2
      abel
    · rfl
  have e3 : sideChain i j r₁.rect ra + sideChain i j r₂.rect ra =
      juxt r₁ r₂ (i, ra) - juxt r₁ r₂ (j, ra) := by
    unfold sideChain juxt
    simp only [Pi.add_apply]
    ring
  have key := pent_pair_signed hij' h ra (fun E => F (juxt r₁ r₂ + colShiftFun i j E) r₂.tgt)
  rw [l1, l2, key, e3]
  unfold pentJuxtTerm
  rw [add_sub_assoc, colShift_sub_colDelta hne, colShift_eq_colShiftFun hne]
  by_cases h1 : juxt r₁ r₂ (i, ra) - juxt r₁ r₂ (j, ra) = 1
  · have e : juxt r₁ r₂ (j, ra) - juxt r₁ r₂ (i, ra) = -1 := by omega
    simp only [if_pos h1, e, neg_one_zsmul]
  · by_cases h2 : juxt r₁ r₂ (i, ra) - juxt r₁ r₂ (j, ra) = -1
    · have e : juxt r₁ r₂ (j, ra) - juxt r₁ r₂ (i, ra) = 1 := by omega
      simp only [if_neg h1, if_pos h2, e, one_zsmul]
    · simp only [if_neg h1, if_neg h2, smul_zero]

/-- **The signed terms of one juxtaposition in the homotopy identity of the hexagons.**  For two
empty rectangles `r₁`, `r₂` with `r₂` starting where `r₁` ends, the term of `r₁` followed by the
hexagon of `r₂`, plus the term of the hexagon of `r₁` followed by `r₂`, plus the term of the
pentagon of `r₁` through the bottom of the row `ra` followed by the pentagon of `r₂` through the
bottom of the row `rb`, the last one with the product of the signs of the sides of the two
pentagons, is `Grid.hexJuxtTerm` of the 2-chain of the juxtaposition and the final state. -/
theorem hex_terms_eq_signed (hij : (i : ℕ) + 1 = j) {ra rb : Fin n} (hab : ra ≠ rb)
    (F : (Fin n × Fin n → ℤ) → Equiv.Perm (Fin n) → M) (r₁ r₂ : EmptyRectB n)
    (h : r₁.tgt = r₂.src) :
    (if HexCond j ra rb r₂.rect then F (r₁.rect.chain + hexChain i j ra rb r₂.rect) r₂.tgt
        else 0) +
      (if HexCond j ra rb r₁.rect then F (hexChain i j ra rb r₁.rect + r₂.rect.chain) r₂.tgt
        else 0) +
      (if PentCond j ra r₁.rect ∧ PentCond j rb r₂.rect then
        (sideSign j r₁.rect * sideSign j r₂.rect) •
          F (pentChain j i ra r₁.rect + pentChain i j rb r₂.rect) r₂.tgt else 0) =
      hexJuxtTerm i j ra rb F (juxt r₁ r₂) r₂.tgt := by
  have hij' : (j : ℕ) = i + 1 := hij.symm
  have hne : i ≠ j := by intro e; rw [e] at hij; omega
  have e1 : r₁.rect.chain + hexChain i j ra rb r₂.rect =
      juxt r₁ r₂ + colShiftFun i j (hexShift j ra rb r₂.rect) := by
    rw [hexChain_eq hne]
    unfold juxt
    rw [add_assoc]
  have e2 : hexChain i j ra rb r₁.rect + r₂.rect.chain =
      juxt r₁ r₂ + colShiftFun i j (hexShift j ra rb r₁.rect) := by
    rw [hexChain_eq hne]
    unfold juxt
    abel
  have l3 : (if PentCond j ra r₁.rect ∧ PentCond j rb r₂.rect then
        (sideSign j r₁.rect * sideSign j r₂.rect) •
          F (pentChain j i ra r₁.rect + pentChain i j rb r₂.rect) r₂.tgt else 0) =
      if PentCond j ra r₁.rect ∧ PentCond j rb r₂.rect then
        (sideSign j r₁.rect * sideSign j r₂.rect) •
          F (juxt r₁ r₂ + colShiftFun i j (pentShift j ra r₁.rect + pentShift' j rb r₂.rect))
            r₂.tgt
      else 0 := by
    split_ifs with hp
    · rw [pentChain_eq_of_pentCond hij' hp.1, pentChain_eq_of_pentCond' hij' hp.2,
        colShiftFun_add]
      unfold juxt
      congr 2
      abel
    · rfl
  have e4 : ∀ c : Fin n, sideChain i j r₁.rect c + sideChain i j r₂.rect c =
      juxt r₁ r₂ (i, c) - juxt r₁ r₂ (j, c) := by
    intro c
    unfold sideChain juxt
    simp only [Pi.add_apply]
    ring
  have key := hex_pair_signed hij' h hab (fun E => F (juxt r₁ r₂ + colShiftFun i j E) r₂.tgt)
  rw [e1, e2, l3]
  unfold hexJuxtTerm
  rw [add_sub_assoc, colShift_sub_colDelta hne, colShift_eq_colShiftFun hne]
  simp only [inArc_finRotate_finRotate_iff hab, not_not]
  simpa only [e4] using key

/-- The two columns next to the circle `j`, each with the rows of the arc from a row `h` to the
row `ra` shifted across this circle, are the same 2-chain. -/
theorem vAnnulus_add_colShift (hij : (i : ℕ) + 1 = j) (h ra : Fin n) :
    vAnnulus i (finRotate n i) + colShift i j h ra =
      vAnnulus j (finRotate n j) + colShift i j h ra - colDelta i j := by
  have hn : 2 ≤ n := by have := i.isLt; have := j.isLt; omega
  have hne : i ≠ j := by intro e; rw [e] at hij; omega
  rw [add_sub_assoc, colShift_sub_colDelta hne, colShift_eq_colShiftFun hne]
  funext p
  obtain ⟨k, y⟩ := p
  unfold vAnnulus colShiftFun
  simp only [Pi.add_apply, inArc_finRotate_iff hn]
  by_cases h1 : k = j
  · subst h1
    simp [hne.symm]
  · by_cases h3 : k = i
    · subst h3
      simp [hne]
      omega
    · simp [h1, h3]

/-- **The signed identity of the pentagons, summed over the juxtapositions.**  Let `S` give a
sign to every empty rectangle, the signs of a sign assignment or any signs if `m + m = 0` for
all `m` in the group of values.  For a state `x`, the terms of `Grid.pent_terms_eq_signed`,
each multiplied by the signs of its two rectangles and summed over all pairs of empty rectangles
of which the first starts at `x` and the second where the first ends, cancel. -/
theorem sum_pent_terms_signed (S : EmptyRectB n → ℤˣ)
    (hS : (∀ m : M, m + m = 0) ∨ ∃ T : SignAssignment n, T.sign = S) (hij : (i : ℕ) + 1 = j)
    (ra : Fin n) (F : (Fin n × Fin n → ℤ) → Equiv.Perm (Fin n) → M) (x : Equiv.Perm (Fin n)) :
    ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
      ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
        ((S r₁ * S r₂ : ℤˣ) : ℤ) •
          ((if PentCond j ra r₂.rect then
              sideSign j r₂.rect • F (r₁.rect.chain + pentChain j i ra r₂.rect) r₂.tgt else 0) +
            (if PentCond j ra r₁.rect then
              sideSign j r₁.rect • F (pentChain j i ra r₁.rect + swapChain i j r₂.rect) r₂.tgt
              else 0)) = 0 := by
  have hn : 2 ≤ n := by have := i.isLt; have := j.isLt; omega
  have hne : i ≠ j := by intro e; rw [e] at hij; omega
  refine Eq.trans (Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ hr₂ =>
    congrArg _ (pent_terms_eq_signed hij ra F r₁ r₂ (mem_filter.1 hr₂).2.symm))
    (Eq.trans (sum_juxt_of_add_self_or_signAssignment S hS
      (fun D z => (D (j, ra) - D (i, ra)) • pentJuxtTerm i j ra F D z) x) ?_)
  have hh : ∀ k : Fin n, hAnnulus k (finRotate n k) (j, ra) - hAnnulus k (finRotate n k) (i, ra)
      = 0 := fun k => by unfold hAnnulus; simp
  have hv : ∀ k l : Fin n, vAnnulus k (finRotate n k) (l, ra) = if l = k then 1 else 0 := by
    intro k l
    unfold vAnnulus
    simp only [inArc_finRotate_iff hn]
  simp only [hh, zero_zsmul, zero_sub]
  rw [Finset.sum_neg_distrib, neg_eq_zero, Fintype.sum_eq_add i j hne]
  · unfold pentJuxtTerm
    simp only [hv, if_true, if_false, hne, hne.symm]
    rw [if_pos (by norm_num), if_neg (by norm_num), if_pos (by norm_num),
      vAnnulus_add_colShift hij]
    norm_num
  · rintro k ⟨hki, hkj⟩
    simp only [hv, if_neg (Ne.symm hki), if_neg (Ne.symm hkj), sub_self, zero_zsmul]

/-- **The signed homotopy identity of the hexagons, summed over the juxtapositions.**  Let `S`
give a sign to every empty rectangle, the signs of a sign assignment or any signs if
`m + m = 0` for all `m` in the group of values.  For a state `x`, the terms of
`Grid.hex_terms_eq_signed`, each multiplied by the signs of its two rectangles and summed over
all pairs of empty rectangles of which the first starts at `x` and the second where the first
ends, add up to minus the value of `F` at the state `x` and the 2-chain made of the column `i`
in the rows from `ra` to `rb` and of the column `j` in the rows from `rb` to `ra`. -/
theorem sum_hex_terms_signed (S : EmptyRectB n → ℤˣ)
    (hS : (∀ m : M, m + m = 0) ∨ ∃ T : SignAssignment n, T.sign = S) (hij : (i : ℕ) + 1 = j)
    {ra rb : Fin n} (hab : ra ≠ rb) (F : (Fin n × Fin n → ℤ) → Equiv.Perm (Fin n) → M)
    (x : Equiv.Perm (Fin n)) :
    ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
      ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
        ((S r₁ * S r₂ : ℤˣ) : ℤ) •
          ((if HexCond j ra rb r₂.rect then
              F (r₁.rect.chain + hexChain i j ra rb r₂.rect) r₂.tgt else 0) +
            (if HexCond j ra rb r₁.rect then
              F (hexChain i j ra rb r₁.rect + r₂.rect.chain) r₂.tgt else 0) +
            (if PentCond j ra r₁.rect ∧ PentCond j rb r₂.rect then
              (sideSign j r₁.rect * sideSign j r₂.rect) •
                F (pentChain j i ra r₁.rect + pentChain i j rb r₂.rect) r₂.tgt else 0)) =
      -F (vAnnulus i j + colShift i j rb ra) x := by
  have hn : 2 ≤ n := by have := i.isLt; have := j.isLt; omega
  have hne : i ≠ j := by intro e; rw [e] at hij; omega
  have hfr : finRotate n i = j := by
    apply Fin.ext
    have hv := coe_finRotate_eq i
    have := j.isLt
    split_ifs at hv <;> omega
  refine Eq.trans (Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ hr₂ =>
    congrArg _ (hex_terms_eq_signed hij hab F r₁ r₂ (mem_filter.1 hr₂).2.symm))
    (Eq.trans (sum_juxt_of_add_self_or_signAssignment S hS (hexJuxtTerm i j ra rb F) x) ?_)
  have hh : ∀ (k c : Fin n), hAnnulus k (finRotate n k) (i, c) -
      hAnnulus k (finRotate n k) (j, c) = 0 := fun k c => by unfold hAnnulus; simp
  have hv : ∀ k l c : Fin n, vAnnulus k (finRotate n k) (l, c) = if l = k then 1 else 0 := by
    intro k l c
    unfold vAnnulus
    simp only [inArc_finRotate_iff hn]
  have d1 : ((0 : ℤ) = 1) = False := eq_false (by decide)
  have d2 : ((0 : ℤ) = -1) = False := eq_false (by decide)
  have h0 : ∀ k : Fin n, hexJuxtTerm i j ra rb F (hAnnulus k (finRotate n k)) x = 0 := by
    intro k
    unfold hexJuxtTerm
    simp only [hh, d1, d2, false_and, if_false]
  simp only [h0, zero_sub]
  rw [Finset.sum_neg_distrib, neg_inj, Fintype.sum_eq_add i j hne]
  · unfold hexJuxtTerm
    simp only [hv, if_true, if_false, hne, hne.symm]
    rw [← vAnnulus_add_colShift hij, hfr]
    by_cases hc : InArc (finRotate n ra) (finRotate n rb) (x j)
    · rw [if_pos ⟨by norm_num, by norm_num, hc⟩, if_neg (fun hh => by norm_num at hh),
        if_neg (fun hh => hh.2.2 hc), add_zero]
    · rw [if_neg (fun hh => hc hh.2.2), if_neg (fun hh => by norm_num at hh),
        if_neg (fun hh => by norm_num at hh), if_pos ⟨by norm_num, by norm_num, hc⟩, zero_add]
  · rintro k ⟨hki, hkj⟩
    unfold hexJuxtTerm
    simp only [hv, if_neg (Ne.symm hki), if_neg (Ne.symm hkj), sub_self, d1, d2, false_and,
      if_false]

end Terms

end Grid
