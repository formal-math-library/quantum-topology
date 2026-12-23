/-
Empty rectangles with a side through a lattice point of the toroidal grid: the states from which
no sequence of such rectangles returns to the point, and the rectangles through the point as
juxtapositions of three rectangles.
-/
import Canon.Lemmas.Grid.ArcPos
import Canon.Lemmas.Grid.StabilizationBlock
import Canon.Lemmas.Grid.StabilizationInsert

/-!
# Rectangles with a side through a lattice point

Fix a lattice point `(β, α)` of the toroidal grid: the vertical circle `β` and the horizontal
circle `α`.  The positions of the vertical circles are counted rightwards from `β` and the
heights of the horizontal circles upwards from `α` (`Grid.arcPos`), which turns the cyclic
conditions on the rectangles with a side or a corner at the point into inequalities.

In the proof that a stabilization does not change the filtered quasi-isomorphism type of the grid
complex (Section 3.2 of Manolescu, Ozsváth, Szabó and Thurston), `(β, α)` is the corner shared
by the three decorations of the stabilization, the states through the point are the states of
the smaller grid, and the domains of arbitrary complexity of the source are juxtapositions of
rectangles with the point inside their left side and rectangles with the point inside their
right side.  This file contains the two facts about such juxtapositions that are not consequences
of the cancellation of pairs of rectangles.

* After a rectangle that leaves the point and one such pair the state is *blocked*
  (`Grid.IsBlockedAt`); the blocked states are stable under such pairs; and from a blocked state
  no rectangle with the point inside its lower side can be followed by a rectangle that returns
  to the point.
* A rectangle leaving the point, a rectangle with the point inside its lower side and a rectangle
  returning to the point can be juxtaposed exactly when the rectangle of the smaller grid with
  the sides of the second one is empty and contains the square that the stabilization splits;
  the three 2-chains then add up to the 2-chain of that rectangle.

## Main definitions and results

* `Grid.IsBlockedAt`: the blocked states.
* `Grid.isBlockedAt_mul_swap_mul_swap_mul_swap`, `Grid.IsBlockedAt.mul_swap_mul_swap`,
  `Grid.IsBlockedAt.not_emptyAt`: the blocked states are reached, kept and never left towards the
  point; `Grid.EmptyRectB.isBlockedAt_tgt_of_three`, `Grid.EmptyRectB.isBlockedAt_tgt` and
  `Grid.EmptyRectB.not_isBlockedAt_src` are the same statements for empty rectangles.
* `Grid.emptyAt_three_iff`, `Grid.swap_mul_swap_mul_swap_of_ne`, `Grid.colChain_three`: the
  three rectangles; `Grid.inOpenArc_insertPoint_iff` for a state with an inserted point.
* `Grid.RectB.chain_sw_iff`, `Grid.RectB.chain_se_iff`, `Grid.RectB.chain_north_iff`,
  `Grid.RectB.chain_east_iff`, `Grid.RectB.chain_west_iff`: where the point sits on a rectangle,
  from its multiplicities at the four cells around the point.
-/

namespace Grid

variable {n : ℕ}

/-! ### Emptiness of the rectangles with a side through the point `(β, α)`

Positions of vertical circles are counted from `β`, heights of horizontal circles from `α`. -/

section Linear

variable {β α : Fin n} {b : Equiv.Perm (Fin n)}

/-- A state takes different heights on circles at different positions. -/
theorem arcPos_apply_ne (β α : Fin n) (b : Equiv.Perm (Fin n)) {i j : Fin n}
    (h : arcPos β i ≠ arcPos β j) : arcPos α (b i) ≠ arcPos α (b j) := fun e =>
  h (congrArg (arcPos β) (b.injective (arcPos_injective α e)))

/-- A rectangle whose upper right corner is the point `(β, α)`: the points of the state on the
circles to the right of its left side are lower than its lower left corner. -/
theorem EmptyAt.apply_lt_of_right_base {c : Fin n} (hb : b β = α) (hc : c ≠ β)
    (h : EmptyAt b c β) {i : Fin n} (hi : arcPos β c < arcPos β i) :
    arcPos α (b i) < arcPos α (b c) := by
  have hc0 : 0 < arcPos β c := Nat.pos_of_ne_zero fun e => hc (arcPos_eq_zero_iff.1 e)
  have h1 := h i (inOpenArc_base_right.2 ⟨hc0, hi⟩)
  rw [hb, inOpenArc_base_right] at h1
  have h2 : 0 < arcPos α (b c) := Nat.pos_of_ne_zero fun e =>
    hc (b.injective ((arcPos_eq_zero_iff.1 e).trans hb.symm))
  have h3 := arcPos_apply_ne β α b (Nat.ne_of_lt hi)
  omega

/-- A rectangle with the point `(β, α)` inside its left side: its upper right corner is lower
than its lower left corner, and the points of the state on the circles between its sides lie
between the two. -/
theorem EmptyAt.lt_of_left_base {r : Fin n} (hα : InOpenArc (b β) (b r) α) (h : EmptyAt b β r) :
    0 < arcPos β r ∧ 0 < arcPos α (b r) ∧ arcPos α (b r) < arcPos α (b β) ∧
      ∀ i, 0 < arcPos β i → arcPos β i < arcPos β r →
        arcPos α (b r) < arcPos α (b i) ∧ arcPos α (b i) < arcPos α (b β) := by
  have hr : r ≠ β := fun e => by
    rw [e] at hα
    exact hα.ne rfl
  have hr0 : 0 < arcPos β r := Nat.pos_of_ne_zero fun e => hr (arcPos_eq_zero_iff.1 e)
  have h0 := inOpenArc_base_mid.1 hα
  refine ⟨hr0, h0.1, h0.2, fun i hi hir => ?_⟩
  have h1 := h i (inOpenArc_base_left.2 ⟨hi, hir⟩)
  rw [inOpenArc_iff_arcPos α] at h1
  have h2 := arcPos_apply_ne β α b (Nat.ne_of_lt hir)
  have h3 := arcPos_apply_ne β α b (i := i) (j := β) (by rw [arcPos_self]; omega)
  omega

/-- A rectangle with the point `(β, α)` inside its right side: its lower left corner is higher
than its upper right corner, and the points of the state on the circles to the right of its left
side lie between the two. -/
theorem EmptyAt.lt_of_right_base {l : Fin n} (hα : InOpenArc (b l) (b β) α) (h : EmptyAt b l β) :
    0 < arcPos β l ∧ 0 < arcPos α (b β) ∧ arcPos α (b β) < arcPos α (b l) ∧
      ∀ i, arcPos β l < arcPos β i →
        arcPos α (b β) < arcPos α (b i) ∧ arcPos α (b i) < arcPos α (b l) := by
  have hl : l ≠ β := fun e => by
    rw [e] at hα
    exact hα.ne rfl
  have hl0 : 0 < arcPos β l := Nat.pos_of_ne_zero fun e => hl (arcPos_eq_zero_iff.1 e)
  have h0 := inOpenArc_base_mid.1 hα
  refine ⟨hl0, h0.1, h0.2, fun i hi => ?_⟩
  have h1 := h i (inOpenArc_base_right.2 ⟨hl0, hi⟩)
  rw [inOpenArc_iff_arcPos α] at h1
  have h2 := arcPos_apply_ne β α b (Nat.ne_of_lt hi)
  have h3 := arcPos_apply_ne β α b (i := β) (j := i) (by rw [arcPos_self]; omega)
  omega

/-- A rectangle with the point `(β, α)` inside its lower side: its right side comes before its
left side, counted from `β`, and the points of the state on the circles between its sides are
higher than its upper right corner. -/
theorem EmptyAt.lt_of_bottom_base {c r : Fin n} (hc : b c = α) (hβ : InOpenArc c r β)
    (h : EmptyAt b c r) :
    0 < arcPos β r ∧ arcPos β r < arcPos β c ∧
      ∀ i, arcPos β c < arcPos β i ∨ arcPos β i < arcPos β r →
        arcPos α (b r) < arcPos α (b i) := by
  have h0 := inOpenArc_base_mid.1 hβ
  refine ⟨h0.1, h0.2, fun i hi => ?_⟩
  have h1 := h i ((inOpenArc_iff_arcPos β).2 (by omega))
  rw [hc, inOpenArc_base_left] at h1
  have h2 : arcPos α (b i) ≠ 0 := fun e => by
    have := b.injective ((arcPos_eq_zero_iff.1 e).trans hc.symm)
    subst this
    omega
  have h3 := arcPos_apply_ne β α b (i := i) (j := r) (by omega)
  omega

/-- A rectangle whose upper left corner is the point `(β, α)`: the points of the state on the
circles between its sides are lower than its lower left corner. -/
theorem EmptyAt.apply_lt_of_left_base {r : Fin n} (hr : b r = α) (hrβ : r ≠ β)
    (h : EmptyAt b β r) {i : Fin n} (hi : 0 < arcPos β i) (hir : arcPos β i < arcPos β r) :
    arcPos α (b i) < arcPos α (b β) := by
  have h1 := h i (inOpenArc_base_left.2 ⟨hi, hir⟩)
  rw [hr, inOpenArc_base_right] at h1
  have h2 : 0 < arcPos α (b β) := Nat.pos_of_ne_zero fun e =>
    hrβ (b.injective (hr.trans (arcPos_eq_zero_iff.1 e).symm))
  have h3 := arcPos_apply_ne β α b (i := i) (j := β) (by rw [arcPos_self]; omega)
  omega

end Linear


/-! ### The blocked states -/

section Blocked

variable {β α : Fin n} {b : Equiv.Perm (Fin n)}

/-- A state `b` is *blocked* at the point `(β, α)`: with `c` the circle of its point on `α`,
positions counted from `β` and heights from `α`, there are a circle `r` before `c` and a circle
`l` after `c` such that the point on `r` is higher and the point on `l` is lower than the point
on `β`, every point on a circle before `r` is higher than the point on `l`, and every point on
a circle after `c` is lower than the point on `r`. -/
def IsBlockedAt (β α : Fin n) (b : Equiv.Perm (Fin n)) : Prop :=
  ∃ c r l : Fin n, b c = α ∧ 0 < arcPos β r ∧ arcPos β r < arcPos β c ∧
    arcPos β c < arcPos β l ∧ arcPos α (b β) < arcPos α (b r) ∧
    arcPos α (b l) < arcPos α (b β) ∧
    (∀ i, 0 < arcPos β i → arcPos β i < arcPos β r → arcPos α (b l) < arcPos α (b i)) ∧
    ∀ i, arcPos β c < arcPos β i → arcPos α (b i) < arcPos α (b r)

/-- On a blocked state, a rectangle with the point `(β, α)` inside its lower side cannot be
followed by a rectangle with that point as its upper left corner. -/
theorem IsBlockedAt.not_emptyAt (hZ : IsBlockedAt β α b) {c r' : Fin n} (hc : b c = α)
    (hβ : InOpenArc c r' β) (h1 : EmptyAt b c r') :
    ¬ EmptyAt (b * Equiv.swap c r') β r' := by
  obtain ⟨c', r, l, hc', hr0, hrc, hcl, h_i, h_ii, h_iii, h_iv⟩ := hZ
  obtain rfl : c' = c := b.injective (hc'.trans hc.symm)
  obtain ⟨hr'0, hr'c, hBo⟩ := h1.lt_of_bottom_base hc hβ
  intro h2
  have hcβ : c' ≠ β := fun e => by rw [e, arcPos_self] at hrc; omega
  have hr'β : r' ≠ β := fun e => by rw [e, arcPos_self] at hr'0; omega
  have e1 := hBo l (Or.inl hcl)
  have e2 := hBo β (Or.inr (by rw [arcPos_self]; exact hr'0))
  rcases Nat.lt_trichotomy (arcPos β r') (arcPos β r) with hlt | heq | hgt
  · have e3 := h_iii r' hr'0 hlt
    omega
  · obtain rfl : r' = r := arcPos_injective β heq
    omega
  · have hrc' : r ≠ c' := fun e => by rw [e] at hrc; omega
    have hrr' : r ≠ r' := fun e => by rw [e] at hgt; omega
    have e4 := h2.apply_lt_of_left_base ((mul_swap_apply_right b c' r').trans hc') hr'β hr0 hgt
    rw [mul_swap_apply_of_ne b hrc' hrr', mul_swap_apply_of_ne b (Ne.symm hcβ) (Ne.symm hr'β)] at e4
    omega

/-- The values of a state after a rectangle with the point `(β, α)` inside its left side and a
rectangle with that point inside its right side. -/
theorem mul_swap_mul_swap_apply (b : Equiv.Perm (Fin n)) {β r l : Fin n} (hr : r ≠ β)
    (hl : l ≠ β) (hlr : l ≠ r) :
    (b * Equiv.swap β r * Equiv.swap l β) β = b l ∧
      (b * Equiv.swap β r * Equiv.swap l β) l = b r ∧
      (b * Equiv.swap β r * Equiv.swap l β) r = b β ∧
      ∀ i, i ≠ β → i ≠ r → i ≠ l → (b * Equiv.swap β r * Equiv.swap l β) i = b i := by
  refine ⟨?_, ?_, ?_, fun i h1 h2 h3 => ?_⟩
  · rw [mul_swap_apply_right, mul_swap_apply_of_ne _ hl hlr]
  · rw [mul_swap_apply_left, mul_swap_apply_left]
  · rw [mul_swap_apply_of_ne _ (Ne.symm hlr) hr, mul_swap_apply_right]
  · rw [mul_swap_apply_of_ne _ h3 h1, mul_swap_apply_of_ne _ h1 h2]

/-- A rectangle with the point `(β, α)` inside its left side followed by a rectangle with that
point inside its right side, from a state whose point on `α` lies on the circle `c`: the first
ends on a circle `r` before `c` and the second starts on a circle `l` after `c`, positions being
counted from `β`; the heights of the points involved, counted from `α`. -/
theorem EmptyAt.lt_of_left_base_of_right_base {c r l : Fin n} (hc : b c = α) (hcβ : c ≠ β)
    (hLe : InOpenArc (b β) (b r) α) (he : EmptyAt b β r)
    (hRi : InOpenArc ((b * Equiv.swap β r) l) ((b * Equiv.swap β r) β) α)
    (he' : EmptyAt (b * Equiv.swap β r) l β) :
    0 < arcPos β r ∧ arcPos β r < arcPos β c ∧ arcPos β c < arcPos β l ∧
      0 < arcPos α (b r) ∧ arcPos α (b r) < arcPos α (b β) ∧ arcPos α (b r) < arcPos α (b l) ∧
      (∀ i, 0 < arcPos β i → arcPos β i < arcPos β r →
        arcPos α (b r) < arcPos α (b i) ∧ arcPos α (b i) < arcPos α (b β)) ∧
      ∀ i, arcPos β l < arcPos β i →
        arcPos α (b r) < arcPos α (b i) ∧ arcPos α (b i) < arcPos α (b l) := by
  obtain ⟨hr0, hHr0, hHrβ, eLe⟩ := he.lt_of_left_base hLe
  obtain ⟨hl0, -, hHl, eRi⟩ := he'.lt_of_right_base hRi
  have hc0 : 0 < arcPos β c := Nat.pos_of_ne_zero fun e => hcβ (arcPos_eq_zero_iff.1 e)
  have hHc : arcPos α (b c) = 0 := arcPos_eq_zero_iff.2 hc
  have hrβ : r ≠ β := fun e => by rw [e, arcPos_self] at hr0; omega
  have hlβ : l ≠ β := fun e => by rw [e, arcPos_self] at hl0; omega
  have hrc : arcPos β r < arcPos β c := by
    rcases Nat.lt_trichotomy (arcPos β r) (arcPos β c) with h | h | h
    · exact h
    · rw [arcPos_injective β h] at hHr0; omega
    · have := eLe c hc0 h; omega
  have hcr : c ≠ r := fun e => by rw [e] at hrc; omega
  rw [mul_swap_apply_left] at hHl
  have hlr : l ≠ r := fun e => by
    subst e
    have := eRi c hrc
    rw [mul_swap_apply_left, mul_swap_apply_of_ne b hcβ hcr] at this
    omega
  rw [mul_swap_apply_of_ne b hlβ hlr] at hHl
  have hcl : arcPos β c < arcPos β l := by
    rcases Nat.lt_trichotomy (arcPos β c) (arcPos β l) with h | h | h
    · exact h
    · rw [← arcPos_injective β h] at hHl; omega
    · have := eRi c h
      rw [mul_swap_apply_left, mul_swap_apply_of_ne b hcβ hcr] at this
      omega
  refine ⟨hr0, hrc, hcl, hHr0, hHrβ, hHl, eLe, fun i hi => ?_⟩
  have hiβ : i ≠ β := fun e => by rw [e, arcPos_self] at hi; omega
  have hir : i ≠ r := fun e => by rw [e] at hi; omega
  have := eRi i hi
  rwa [mul_swap_apply_left, mul_swap_apply_of_ne b hiβ hir, mul_swap_apply_of_ne b hlβ hlr]
    at this

/-- The blocked states are stable under a rectangle with the point `(β, α)` inside its left
side followed by a rectangle with that point inside its right side. -/
theorem IsBlockedAt.mul_swap_mul_swap (hZ : IsBlockedAt β α b) {r₁ l₁ : Fin n}
    (hLe : InOpenArc (b β) (b r₁) α) (he : EmptyAt b β r₁)
    (hRi : InOpenArc ((b * Equiv.swap β r₁) l₁) ((b * Equiv.swap β r₁) β) α)
    (he' : EmptyAt (b * Equiv.swap β r₁) l₁ β) :
    IsBlockedAt β α (b * Equiv.swap β r₁ * Equiv.swap l₁ β) := by
  obtain ⟨c, r, l, hc, hr0, hrc, hcl, h_i, h_ii, h_iii, h_iv⟩ := hZ
  have hcβ : c ≠ β := fun e => by rw [e, arcPos_self] at hrc; omega
  obtain ⟨hr₁0, hr₁c, hcl₁, hH0, hHr₁β, hHr₁l₁, eLe, eRi⟩ :=
    he.lt_of_left_base_of_right_base hc hcβ hLe hRi he'
  have hr₁β : r₁ ≠ β := fun e => by rw [e, arcPos_self] at hr₁0; omega
  have hl₁β : l₁ ≠ β := fun e => by rw [e, arcPos_self] at hcl₁; omega
  have hl₁r₁ : l₁ ≠ r₁ := fun e => by rw [e] at hcl₁; omega
  -- the first rectangle ends before `r`
  have hr₁r : arcPos β r₁ < arcPos β r := by
    rcases Nat.lt_trichotomy (arcPos β r₁) (arcPos β r) with h | h | h
    · exact h
    · rw [arcPos_injective β h] at hHr₁β; omega
    · have := eLe r hr0 h; omega
  have e3 := h_iii r₁ hr₁0 hr₁r
  -- the second rectangle starts after `l`
  have hll₁ : arcPos β l < arcPos β l₁ := by
    rcases Nat.lt_trichotomy (arcPos β l) (arcPos β l₁) with h | h | h
    · exact h
    · rw [arcPos_injective β h] at e3; omega
    · have := eRi l h; omega
  have e4 := h_iv l₁ hcl₁
  obtain ⟨v1, v2, v3, v4⟩ := mul_swap_mul_swap_apply b hr₁β hl₁β hl₁r₁
  have ne_of_pos : ∀ {i j : Fin n}, arcPos β i ≠ arcPos β j → i ≠ j := fun h e => h (by rw [e])
  refine ⟨c, r, l, ?_, hr0, hrc, hcl, ?_, ?_, fun i hi hir => ?_, fun i hi => ?_⟩
  · rw [v4 c hcβ (ne_of_pos (by omega)) (ne_of_pos (by omega)), hc]
  · rw [v1, v4 r (ne_of_pos (by rw [arcPos_self]; omega)) (ne_of_pos (by omega))
      (ne_of_pos (by omega))]
    exact e4
  · rw [v1, v4 l (ne_of_pos (by rw [arcPos_self]; omega)) (ne_of_pos (by omega))
      (ne_of_pos (by omega))]
    omega
  · rw [v4 l (ne_of_pos (by rw [arcPos_self]; omega)) (ne_of_pos (by omega))
      (ne_of_pos (by omega))]
    by_cases hi₁ : i = r₁
    · rw [hi₁, v3]
      omega
    · rw [v4 i (ne_of_pos (by rw [arcPos_self]; omega)) hi₁ (ne_of_pos (by omega))]
      exact h_iii i hi hir
  · rw [v4 r (ne_of_pos (by rw [arcPos_self]; omega)) (ne_of_pos (by omega))
      (ne_of_pos (by omega))]
    by_cases hi₁ : i = l₁
    · rw [hi₁, v2]
      omega
    · rw [v4 i (ne_of_pos (by rw [arcPos_self]; omega)) (ne_of_pos (by omega)) hi₁]
      exact h_iv i hi

/-- A rectangle whose upper right corner is the point `(β, α)`, followed by a rectangle with that
point inside its left side and a rectangle with that point inside its right side, ends at a
blocked state. -/
theorem isBlockedAt_mul_swap_mul_swap_mul_swap {x : Equiv.Perm (Fin n)} {c r l : Fin n}
    (hx : x β = α) (hcβ : c ≠ β) (h0 : EmptyAt x c β)
    (hLe : InOpenArc ((x * Equiv.swap c β) β) ((x * Equiv.swap c β) r) α)
    (he : EmptyAt (x * Equiv.swap c β) β r)
    (hRi : InOpenArc ((x * Equiv.swap c β * Equiv.swap β r) l)
      ((x * Equiv.swap c β * Equiv.swap β r) β) α)
    (he' : EmptyAt (x * Equiv.swap c β * Equiv.swap β r) l β) :
    IsBlockedAt β α (x * Equiv.swap c β * Equiv.swap β r * Equiv.swap l β) := by
  have hc : (x * Equiv.swap c β) c = α := (mul_swap_apply_left x c β).trans hx
  obtain ⟨hr0, hrc, hcl, hH0, hHrβ, hHrl, eLe, eRi⟩ :=
    he.lt_of_left_base_of_right_base hc hcβ hLe hRi he'
  have hrβ : r ≠ β := fun e => by rw [e, arcPos_self] at hr0; omega
  have hlβ : l ≠ β := fun e => by rw [e, arcPos_self] at hcl; omega
  have hlr : l ≠ r := fun e => by rw [e] at hcl; omega
  have ne_of_pos : ∀ {i j : Fin n}, arcPos β i ≠ arcPos β j → i ≠ j := fun h e => h (by rw [e])
  -- the points to the right of `c` are lower than the lower left corner of the first rectangle
  have e0 : ∀ i, arcPos β c < arcPos β i →
      arcPos α ((x * Equiv.swap c β) i) < arcPos α ((x * Equiv.swap c β) β) := by
    intro i hi
    rw [mul_swap_apply_right, mul_swap_apply_of_ne x (ne_of_pos (by omega))
      (ne_of_pos (by rw [arcPos_self]; omega))]
    exact h0.apply_lt_of_right_base hx hcβ hi
  obtain ⟨v1, v2, v3, v4⟩ := mul_swap_mul_swap_apply (x * Equiv.swap c β) hrβ hlβ hlr
  have e0l := e0 l hcl
  refine ⟨c, r, l, ?_, hr0, hrc, hcl, ?_, ?_, fun i hi hir => ?_, fun i hi => ?_⟩
  · rw [v4 c hcβ (ne_of_pos (by omega)) (ne_of_pos (by omega)), hc]
  · rw [v1, v3]
    exact e0l
  · rw [v1, v2]
    exact hHrl
  · rw [v2, v4 i (ne_of_pos (by rw [arcPos_self]; omega)) (ne_of_pos (by omega))
      (ne_of_pos (by omega))]
    exact (eLe i hi hir).1
  · rw [v3]
    by_cases hi₁ : i = l
    · rw [hi₁, v2]
      exact hHrβ
    · rw [v4 i (ne_of_pos (by rw [arcPos_self]; omega)) (ne_of_pos (by omega)) hi₁]
      exact e0 i hi

end Blocked


/-! ### The same statements for empty rectangles -/

namespace EmptyRectB

variable {β α : Fin n}

/-- A rectangle whose upper right corner is the point `(β, α)`, followed by a rectangle with the
point inside its left side and by a rectangle with the point inside its right side, ends at a
blocked state. -/
theorem isBlockedAt_tgt_of_three {r₀ r₁ r₂ : EmptyRectB n} (h₀₁ : r₀.tgt = r₁.src)
    (h₁₂ : r₁.tgt = r₂.src) (k₀ : r₀.rect.right = β ∧ r₀.rect.top = α)
    (k₁ : r₁.rect.left = β ∧ InOpenArc r₁.rect.bottom r₁.rect.top α)
    (k₂ : r₂.rect.right = β ∧ InOpenArc r₂.rect.bottom r₂.rect.top α) :
    IsBlockedAt β α r₂.tgt := by
  have hx : r₀.src β = α := by rw [← k₀.1, r₀.src_right, k₀.2]
  have hcβ : r₀.rect.left ≠ β := k₀.1 ▸ r₀.rect.left_ne_right
  have e₀ : EmptyAt r₀.src r₀.rect.left β := k₀.1 ▸ r₀.emptyAt
  have s₁ : r₁.src = r₀.src * Equiv.swap r₀.rect.left β := by rw [← h₀₁, r₀.tgt_eq, k₀.1]
  have s₂ : r₂.src = r₀.src * Equiv.swap r₀.rect.left β * Equiv.swap β r₁.rect.right := by
    rw [← h₁₂, r₁.tgt_eq, s₁, k₁.1]
  have e₁ : EmptyAt (r₀.src * Equiv.swap r₀.rect.left β) β r₁.rect.right := by
    rw [← s₁, ← k₁.1]
    exact r₁.emptyAt
  have a₁ : InOpenArc ((r₀.src * Equiv.swap r₀.rect.left β) β)
      ((r₀.src * Equiv.swap r₀.rect.left β) r₁.rect.right) α := by
    rw [← s₁, ← k₁.1, ← r₁.bottom_eq, ← r₁.top_eq]
    exact k₁.2
  have e₂ : EmptyAt (r₀.src * Equiv.swap r₀.rect.left β * Equiv.swap β r₁.rect.right)
      r₂.rect.left β := by
    rw [← s₂, ← k₂.1]
    exact r₂.emptyAt
  have a₂ : InOpenArc
      ((r₀.src * Equiv.swap r₀.rect.left β * Equiv.swap β r₁.rect.right) r₂.rect.left)
      ((r₀.src * Equiv.swap r₀.rect.left β * Equiv.swap β r₁.rect.right) β) α := by
    rw [← s₂, ← k₂.1, ← r₂.bottom_eq, ← r₂.top_eq]
    exact k₂.2
  rw [r₂.tgt_eq, s₂, k₂.1]
  exact isBlockedAt_mul_swap_mul_swap_mul_swap hx hcβ e₀ a₁ e₁ a₂ e₂

/-- A rectangle with the point `(β, α)` inside its left side followed by a rectangle with the
point inside its right side leads from a blocked state to a blocked state. -/
theorem isBlockedAt_tgt {r₁ r₂ : EmptyRectB n} (h : r₁.tgt = r₂.src)
    (hZ : IsBlockedAt β α r₁.src)
    (k₁ : r₁.rect.left = β ∧ InOpenArc r₁.rect.bottom r₁.rect.top α)
    (k₂ : r₂.rect.right = β ∧ InOpenArc r₂.rect.bottom r₂.rect.top α) :
    IsBlockedAt β α r₂.tgt := by
  have s₂ : r₂.src = r₁.src * Equiv.swap β r₁.rect.right := by rw [← h, r₁.tgt_eq, k₁.1]
  have e₁ : EmptyAt r₁.src β r₁.rect.right := k₁.1 ▸ r₁.emptyAt
  have a₁ : InOpenArc (r₁.src β) (r₁.src r₁.rect.right) α := by
    rw [← k₁.1, ← r₁.bottom_eq, ← r₁.top_eq]
    exact k₁.2
  have e₂ : EmptyAt (r₁.src * Equiv.swap β r₁.rect.right) r₂.rect.left β := by
    rw [← s₂, ← k₂.1]
    exact r₂.emptyAt
  have a₂ : InOpenArc ((r₁.src * Equiv.swap β r₁.rect.right) r₂.rect.left)
      ((r₁.src * Equiv.swap β r₁.rect.right) β) α := by
    rw [← s₂, ← k₂.1, ← r₂.bottom_eq, ← r₂.top_eq]
    exact k₂.2
  rw [r₂.tgt_eq, s₂, k₂.1]
  exact hZ.mul_swap_mul_swap a₁ e₁ a₂ e₂

/-- A rectangle with the point `(β, α)` inside its lower side that is followed by a rectangle
whose upper left corner is the point does not start at a blocked state. -/
theorem not_isBlockedAt_src {r₁ r₂ : EmptyRectB n} (h : r₁.tgt = r₂.src)
    (k₁ : r₁.rect.bottom = α ∧ InOpenArc r₁.rect.left r₁.rect.right β)
    (k₂ : r₂.rect.left = β ∧ r₂.rect.top = α) : ¬ IsBlockedAt β α r₁.src := by
  intro hZ
  have hc : r₁.src r₁.rect.left = α := by rw [r₁.src_left, k₁.1]
  have s₂ : r₂.src = r₁.src * Equiv.swap r₁.rect.left r₁.rect.right := by rw [← h, r₁.tgt_eq]
  -- the second rectangle ends on the circle where the first one ends
  have hr : r₂.rect.right = r₁.rect.right := by
    apply r₂.src.injective
    rw [r₂.src_right, k₂.2, s₂, mul_swap_apply_right, hc]
  have e₂ : EmptyAt (r₁.src * Equiv.swap r₁.rect.left r₁.rect.right) β r₁.rect.right := by
    rw [← s₂, ← k₂.1, ← hr]
    exact r₂.emptyAt
  exact hZ.not_emptyAt hc k₁.2 r₁.emptyAt e₂

end EmptyRectB

/-! ### The rectangles through the point as juxtapositions of three rectangles -/

section Three

variable {β α : Fin n} {x : Equiv.Perm (Fin n)} {c r : Fin n}

/-- The product of the three transpositions of a rectangle leaving the point, a rectangle with
the point inside its lower side and a rectangle returning to the point. -/
theorem swap_mul_swap_mul_swap_of_ne (hcβ : c ≠ β) (hrβ : r ≠ β) (hcr : c ≠ r) :
    Equiv.swap c β * Equiv.swap c r * Equiv.swap β r = Equiv.swap c r := by
  ext i
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  rcases eq_or_ne i β with rfl | h1
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hcβ) (Ne.symm hrβ)]
  · rcases eq_or_ne i r with rfl | h2
    · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Ne.symm hcβ) (Ne.symm h1),
        Equiv.swap_apply_right, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      rcases eq_or_ne i c with rfl | h3
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hcr) hrβ]
      · rw [Equiv.swap_apply_of_ne_of_ne h3 h2, Equiv.swap_apply_of_ne_of_ne h3 h1]

/-- A rectangle leaving the point `(β, α)`, a rectangle with the point inside its lower side and
a rectangle returning to the point are empty, one after the other, exactly when the rectangle
with the same left and right sides as the second one, which contains the point in its interior,
contains no other point of the state. -/
theorem emptyAt_three_iff (hx : x β = α) (hcβ : c ≠ β) (hrβ : r ≠ β) :
    (EmptyAt x c β ∧ InOpenArc c r β ∧ EmptyAt (x * Equiv.swap c β) c r ∧
        EmptyAt (x * Equiv.swap c β * Equiv.swap c r) β r) ↔
      InOpenArc c r β ∧ InOpenArc (x c) (x r) α ∧
        ∀ i, InOpenArc c r i → i ≠ β → ¬ InOpenArc (x c) (x r) (x i) := by
  have hHβ : arcPos α (x β) = 0 := arcPos_eq_zero_iff.2 hx
  have hc0 : 0 < arcPos β c := Nat.pos_of_ne_zero fun e => hcβ (arcPos_eq_zero_iff.1 e)
  have hr0 : 0 < arcPos β r := Nat.pos_of_ne_zero fun e => hrβ (arcPos_eq_zero_iff.1 e)
  have hHc : 0 < arcPos α (x c) := Nat.pos_of_ne_zero fun e =>
    hcβ (x.injective ((arcPos_eq_zero_iff.1 e).trans hx.symm))
  have hHr : 0 < arcPos α (x r) := Nat.pos_of_ne_zero fun e =>
    hrβ (x.injective ((arcPos_eq_zero_iff.1 e).trans hx.symm))
  have ne_of_pos : ∀ {i j : Fin n}, arcPos β i ≠ arcPos β j → i ≠ j := fun h e => h (by rw [e])
  have hHpos : ∀ i, i ≠ β → 0 < arcPos α (x i) := fun i hi => Nat.pos_of_ne_zero fun e =>
    hi (x.injective ((arcPos_eq_zero_iff.1 e).trans hx.symm))
  have v1c : (x * Equiv.swap c β) c = α := (mul_swap_apply_left x c β).trans hx
  have v1β : (x * Equiv.swap c β) β = x c := mul_swap_apply_right x c β
  constructor
  · rintro ⟨h0, hβ, h1, h2⟩
    obtain ⟨-, hrc⟩ := inOpenArc_base_mid.1 hβ
    have hcr : c ≠ r := ne_of_pos (by omega)
    have v1 : ∀ i, i ≠ c → i ≠ β → (x * Equiv.swap c β) i = x i := fun i hi hi' =>
      mul_swap_apply_of_ne x hi hi'
    -- the second rectangle at `β`: the upper right corner is lower than the lower left corner
    have e1 := h1 β hβ
    rw [v1c, v1β, v1 r (Ne.symm hcr) hrβ, inOpenArc_base_left] at e1
    have e1' := arcPos_apply_ne β α x (i := c) (j := r) (by omega)
    have hHrc : arcPos α (x r) < arcPos α (x c) := by omega
    refine ⟨hβ, inOpenArc_base_mid.2 ⟨hHr, hHrc⟩, fun i hi hiβ => ?_⟩
    have hi' := (inOpenArc_iff_arcPos β).1 hi
    have hic : i ≠ c := hi.ne_left
    have hir : i ≠ r := hi.ne_right
    have hi0 : 0 < arcPos β i := Nat.pos_of_ne_zero fun e => hiβ (arcPos_eq_zero_iff.1 e)
    -- the second rectangle at `i`: the point is higher than the upper right corner
    have e2 := h1 i hi
    rw [v1c, v1 r (Ne.symm hcr) hrβ, v1 i hic hiβ, inOpenArc_base_left] at e2
    have e2' := arcPos_apply_ne β α x (i := i) (j := r) (by omega)
    have e2'' := hHpos i hiβ
    -- the first or the third rectangle at `i`: the point is lower than the lower left corner
    have e3 : arcPos α (x i) < arcPos α (x c) := by
      have e3' := arcPos_apply_ne β α x (i := i) (j := c) (by omega)
      rcases Nat.lt_or_ge (arcPos β c) (arcPos β i) with h | h
      · have := h0 i (inOpenArc_base_right.2 ⟨hc0, h⟩)
        rw [hx, inOpenArc_base_right] at this
        omega
      · have := h2 i (inOpenArc_base_left.2 ⟨hi0, by omega⟩)
        rw [mul_swap_apply_right, v1c, mul_swap_apply_of_ne _ (Ne.symm hcβ) (Ne.symm hrβ), v1β,
          mul_swap_apply_of_ne _ hic hir, v1 i hic hiβ, inOpenArc_base_right] at this
        omega
    rw [inOpenArc_iff_arcPos α]
    omega
  · rintro ⟨hβ, hα, h⟩
    obtain ⟨-, hrc⟩ := inOpenArc_base_mid.1 hβ
    obtain ⟨-, hHrc⟩ := inOpenArc_base_mid.1 hα
    have hcr : c ≠ r := ne_of_pos (by omega)
    have v1 : ∀ i, i ≠ c → i ≠ β → (x * Equiv.swap c β) i = x i := fun i hi hi' =>
      mul_swap_apply_of_ne x hi hi'
    -- the heights of the points on the circles between the sides
    have key : ∀ i, i ≠ β → (arcPos β c < arcPos β i ∨ arcPos β i < arcPos β r) →
        arcPos α (x r) < arcPos α (x i) ∧ arcPos α (x i) < arcPos α (x c) := by
      intro i hiβ hi
      have hic : arcPos β i ≠ arcPos β c := by omega
      have hir : arcPos β i ≠ arcPos β r := by omega
      have e := h i ((inOpenArc_iff_arcPos β).2 (by omega)) hiβ
      rw [inOpenArc_iff_arcPos α] at e
      have e1 := arcPos_apply_ne β α x hic
      have e2 := arcPos_apply_ne β α x hir
      omega
    refine ⟨fun i hi => ?_, hβ, fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨-, hci⟩ := inOpenArc_base_right.1 hi
      have hiβ : i ≠ β := ne_of_pos (by rw [arcPos_self]; omega)
      rw [hx, inOpenArc_base_right]
      have := key i hiβ (Or.inl hci)
      omega
    · rw [v1c, v1 r (Ne.symm hcr) hrβ, inOpenArc_base_left]
      rcases eq_or_ne i β with rfl | hiβ
      · rw [v1β]
        omega
      · have hi' := (inOpenArc_iff_arcPos β).1 hi
        rw [v1 i hi.ne_left hiβ]
        have := key i hiβ (by omega)
        omega
    · obtain ⟨hi0, hir⟩ := inOpenArc_base_left.1 hi
      have hiβ : i ≠ β := ne_of_pos (by rw [arcPos_self]; omega)
      have hic : i ≠ c := ne_of_pos (by omega)
      have hir' : i ≠ r := ne_of_pos (by omega)
      rw [mul_swap_apply_right, v1c, mul_swap_apply_of_ne _ (Ne.symm hcβ) (Ne.symm hrβ), v1β,
        mul_swap_apply_of_ne _ hic hir', v1 i hic hiβ, inOpenArc_base_right]
      have := key i hiβ (Or.inr hir)
      omega

/-- The 2-chains of the three rectangles add up to the 2-chain of the rectangle through the
point. -/
theorem colChain_three (hx : x β = α) (hcβ : c ≠ β) (hrβ : r ≠ β) (hβ : InOpenArc c r β)
    (hα : InOpenArc (x c) (x r) α) (i j : Fin n) :
    colChain x c β i j + colChain (x * Equiv.swap c β) c r i j +
        colChain (x * Equiv.swap c β * Equiv.swap c r) β r i j = colChain x c r i j := by
  have hcr : c ≠ r := hβ.ne
  unfold colChain
  rw [mul_swap_apply_left, mul_swap_apply_of_ne x (Ne.symm hcr) hrβ, mul_swap_apply_right,
    mul_swap_apply_of_ne _ (Ne.symm hcβ) (Ne.symm hrβ), mul_swap_apply_right,
    mul_swap_apply_left, hx, hβ.arcInd_split i, hα.arcInd_split j]
  ring

end Three

/-- For a state with an inserted point and old circles `a`, `b`: the rectangle with its sides on
these circles contains the inserted point in its interior and no other point of the state exactly
when the rectangle of the old state is empty and contains the square whose upper right corner
the point is. -/
theorem inOpenArc_insertPoint_iff {c j : Fin n} {x : Equiv.Perm (Fin n)} {a b : Fin n} :
    (InOpenArc (c.succ.succAbove a) (c.succ.succAbove b) c.succ ∧
        InOpenArc (insertPoint c.succ j.succ x (c.succ.succAbove a))
          (insertPoint c.succ j.succ x (c.succ.succAbove b)) j.succ ∧
        ∀ i, InOpenArc (c.succ.succAbove a) (c.succ.succAbove b) i → i ≠ c.succ →
          ¬ InOpenArc (insertPoint c.succ j.succ x (c.succ.succAbove a))
            (insertPoint c.succ j.succ x (c.succ.succAbove b)) (insertPoint c.succ j.succ x i)) ↔
      EmptyAt x a b ∧ InArc a b c ∧ InArc (x a) (x b) j := by
  unfold EmptyAt
  rw [Fin.forall_iff_succAbove c.succ]
  simp only [insertPoint_apply_succAbove, inOpenArc_succAbove, inOpenArc_succAbove_succ, ne_eq,
    not_true_eq_false, false_imp_iff]
  have h : ∀ i : Fin n, c.succ.succAbove i ≠ c.succ := fun i => Fin.succAbove_ne _ _
  simp only [h, not_false_eq_true, true_imp_iff]
  tauto

namespace RectB

variable (ρ : RectB n) {u₀ v₀ g₀ h₀ : Fin n}

/-- A rectangle contains the south-west cell of a block and none of the three others exactly when
its upper right corner is the central point of the block. -/
theorem chain_sw_iff (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀) :
    (ρ.chain (u₀, h₀) = 0 ∧ ρ.chain (v₀, h₀) = 0 ∧ ρ.chain (u₀, g₀) = 1 ∧ ρ.chain (v₀, g₀) = 0) ↔
      ρ.right = v₀ ∧ ρ.top = h₀ := by
  have hl := ρ.left_ne_right
  have hb := ρ.bottom_ne_top
  rw [RectB.chain_eq_zero_iff, RectB.chain_eq_zero_iff, RectB.chain_eq_one_iff,
    RectB.chain_eq_zero_iff]
  simp only [InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, ne_eq] at *
  omega

/-- A rectangle contains the south-east cell of a block and none of the three others exactly when
its upper left corner is the central point of the block. -/
theorem chain_se_iff (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀) :
    (ρ.chain (u₀, h₀) = 0 ∧ ρ.chain (v₀, h₀) = 0 ∧ ρ.chain (u₀, g₀) = 0 ∧ ρ.chain (v₀, g₀) = 1) ↔
      ρ.left = v₀ ∧ ρ.top = h₀ := by
  have hl := ρ.left_ne_right
  have hb := ρ.bottom_ne_top
  rw [RectB.chain_eq_zero_iff, RectB.chain_eq_zero_iff, RectB.chain_eq_zero_iff,
    RectB.chain_eq_one_iff]
  simp only [InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, ne_eq] at *
  omega

/-- A rectangle contains the two northern cells of a block and not the two southern ones exactly
when the central point of the block lies inside its lower side. -/
theorem chain_north_iff (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀) :
    (ρ.chain (u₀, h₀) = 1 ∧ ρ.chain (v₀, h₀) = 1 ∧ ρ.chain (u₀, g₀) = 0 ∧ ρ.chain (v₀, g₀) = 0) ↔
      ρ.bottom = h₀ ∧ InOpenArc ρ.left ρ.right v₀ := by
  have hl := ρ.left_ne_right
  have hb := ρ.bottom_ne_top
  rw [RectB.chain_eq_one_iff, RectB.chain_eq_one_iff, RectB.chain_eq_zero_iff,
    RectB.chain_eq_zero_iff]
  simp only [InArc, InOpenArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, ne_eq] at *
  omega

/-- A rectangle contains the two eastern cells of a block and not the two western ones exactly
when the central point of the block lies inside its left side. -/
theorem chain_east_iff (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀) :
    (ρ.chain (u₀, h₀) = 0 ∧ ρ.chain (v₀, h₀) = 1 ∧ ρ.chain (u₀, g₀) = 0 ∧ ρ.chain (v₀, g₀) = 1) ↔
      ρ.left = v₀ ∧ InOpenArc ρ.bottom ρ.top h₀ := by
  have hl := ρ.left_ne_right
  have hb := ρ.bottom_ne_top
  rw [RectB.chain_eq_zero_iff, RectB.chain_eq_one_iff, RectB.chain_eq_zero_iff,
    RectB.chain_eq_one_iff]
  simp only [InArc, InOpenArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, ne_eq] at *
  omega

/-- A rectangle contains the two western cells of a block and not the two eastern ones exactly
when the central point of the block lies inside its right side. -/
theorem chain_west_iff (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀) :
    (ρ.chain (u₀, h₀) = 1 ∧ ρ.chain (v₀, h₀) = 0 ∧ ρ.chain (u₀, g₀) = 1 ∧ ρ.chain (v₀, g₀) = 0) ↔
      ρ.right = v₀ ∧ InOpenArc ρ.bottom ρ.top h₀ := by
  have hl := ρ.left_ne_right
  have hb := ρ.bottom_ne_top
  rw [RectB.chain_eq_one_iff, RectB.chain_eq_zero_iff, RectB.chain_eq_one_iff,
    RectB.chain_eq_zero_iff]
  simp only [InArc, InOpenArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, ne_eq] at *
  omega

end RectB

end Grid
