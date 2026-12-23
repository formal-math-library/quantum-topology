/-
Juxtapositions of two empty rectangles on a toroidal grid: the other decomposition and the
counting identity behind `∂ ∘ ∂ = 0`.
-/
import Canon.Grid.SignAssignment
import Canon.Lemmas.Grid.EmptyRect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-!
# Juxtapositions of two empty rectangles

For a grid state `x`, consider the pairs `(r₁, r₂)` of empty rectangles with `r₁.src = x` and
`r₁.tgt = r₂.src`. This file proves, following the proof of Proposition 2.10 of Manolescu,
Ozsváth, Szabó and Thurston:

* if `r₂.tgt ≠ x`, the domain `r₁ ∗ r₂` has exactly one other such decomposition,
  `Grid.flipPair (r₁, r₂)`; the map `Grid.flipPair` is an involution without fixed points that
  keeps the 2-chain `Grid.juxt` and the final state, and the four rectangles involved are
  pairwise different;
* if `r₂.tgt = x`, the pair is `Grid.colPair x a` for a unique vertical circle `a` (the domain is
  the annulus of width one to the right of `a`) or `Grid.rowPair x c` for a unique horizontal
  circle `c` (the annulus of height one above `c`);
* hence `Grid.SignAssignment.sum_juxt` and `Grid.sum_juxt_of_add_self`: a sum over all such pairs
  of a quantity depending only on the domain and the final state, weighted by the product of the
  signs, reduces to the thin annuli;
* `Grid.juxt_eq_juxt_cases`: two different decompositions of one domain are on four different
  vertical circles, with the two rectangles exchanged, or one of them consists of two rectangles
  with a common left or right side and the other of two rectangles of which one starts on the
  vertical circle where the other stops; `Grid.cols_of_juxt_eq_vAnnulus` and
  `Grid.cols_of_juxt_eq_hAnnulus` describe the decompositions of annuli. These are proved with
  the jumps `Grid.colJump`, `Grid.rowJump` of a 2-chain across the grid circles.
-/

open Finset

namespace Grid

variable {n : ℕ}

/-- The vertical annulus of width one at the vertical circle `i` is the column `i`. -/
theorem vAnnulus_finRotate_apply (hn : 2 ≤ n) (i : Fin n) (p : Fin n × Fin n) :
    vAnnulus i (finRotate n i) p = if p.1 = i then 1 else 0 := by
  unfold vAnnulus
  exact if_congr (inArc_finRotate_iff hn) rfl rfl

/-- The horizontal annulus of height one at the horizontal circle `i` is the row `i`. -/
theorem hAnnulus_finRotate_apply (hn : 2 ≤ n) (i : Fin n) (p : Fin n × Fin n) :
    hAnnulus i (finRotate n i) p = if p.2 = i then 1 else 0 := by
  unfold hAnnulus
  exact if_congr (inArc_finRotate_iff hn) rfl rfl

/-- The 2-chain of the juxtaposition of two empty rectangles, by columns. -/
theorem juxt_apply {r₁ r₂ : EmptyRectB n} (h : r₁.tgt = r₂.src) (p : Fin n × Fin n) :
    juxt r₁ r₂ p = colChain r₁.src r₁.rect.left r₁.rect.right p.1 p.2 +
      colChain (r₁.src * Equiv.swap r₁.rect.left r₁.rect.right) r₂.rect.left r₂.rect.right
        p.1 p.2 := by
  unfold juxt colChain
  rw [Pi.add_apply, RectB.chain_apply, RectB.chain_apply, r₁.bottom_eq, r₁.top_eq, r₂.bottom_eq,
    r₂.top_eq, ← h, r₁.tgt_eq]

/-! ### The other decomposition -/

/-- The columns of the other decomposition of the juxtaposition of a pair of rectangles, as given
by `flipCols`. -/
def pairFlipCols (q : EmptyRectB n × EmptyRectB n) : Fin n × Fin n × Fin n × Fin n :=
  flipCols q.1.src q.1.rect.left q.1.rect.right q.2.rect.left q.2.rect.right

/-- The columns of the two rectangles of a juxtaposition that does not return to its initial
state, and those given by `flipCols`, are related by `IsFlip`. -/
theorem isFlip_pair {q : EmptyRectB n × EmptyRectB n} (h : q.1.tgt = q.2.src)
    (hz : q.2.tgt ≠ q.1.src) :
    IsFlip q.1.src q.1.rect.left q.1.rect.right q.2.rect.left q.2.rect.right
      (pairFlipCols q).1 (pairFlipCols q).2.1 (pairFlipCols q).2.2.1 (pairFlipCols q).2.2.2 := by
  have e₂ : EmptyAt (q.1.src * Equiv.swap q.1.rect.left q.1.rect.right) q.2.rect.left
      q.2.rect.right := by
    have := q.2.emptyAt
    rwa [← h, q.1.tgt_eq] at this
  have hne : ¬ ((q.2.rect.left = q.1.rect.left ∧ q.2.rect.right = q.1.rect.right) ∨
      (q.2.rect.left = q.1.rect.right ∧ q.2.rect.right = q.1.rect.left)) := by
    intro hc
    apply hz
    rw [q.2.tgt_eq, ← h, q.1.tgt_eq]
    exact (mul_swap_mul_swap_eq_self_iff q.1.rect.left_ne_right q.2.rect.left_ne_right).2 hc
  exact isFlip_flipCols q.1.rect.left_ne_right q.2.rect.left_ne_right q.1.emptyAt e₂
    (fun hc => hne (Or.inl hc)) (fun hc => hne (Or.inr hc))

/-- The other decomposition of the juxtaposition `r₁ ∗ r₂` of two empty rectangles into two empty
rectangles, when `r₂` starts where `r₁` ends and does not end where `r₁` starts; other pairs are
left unchanged. -/
def flipPair (q : EmptyRectB n × EmptyRectB n) : EmptyRectB n × EmptyRectB n :=
  if h : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src then
    (EmptyRectB.ofCols q.1.src (pairFlipCols q).1 (pairFlipCols q).2.1
        (isFlip_pair h.1 h.2).1 (isFlip_pair h.1 h.2).2.2.1,
      EmptyRectB.ofCols (q.1.src * Equiv.swap (pairFlipCols q).1 (pairFlipCols q).2.1)
        (pairFlipCols q).2.2.1 (pairFlipCols q).2.2.2
        (isFlip_pair h.1 h.2).2.1 (isFlip_pair h.1 h.2).2.2.2.1)
  else q

section FlipPair

variable {q : EmptyRectB n × EmptyRectB n}

/-- The flipped pair starts at the same state. -/
theorem flipPair_fst_src (hq : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src) :
    (flipPair q).1.src = q.1.src := by
  rw [flipPair, dif_pos hq]
  rfl

/-- The left side of the first rectangle of the flipped pair. -/
theorem flipPair_fst_left (hq : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src) :
    (flipPair q).1.rect.left = (pairFlipCols q).1 := by
  rw [flipPair, dif_pos hq]
  rfl

/-- The right side of the first rectangle of the flipped pair. -/
theorem flipPair_fst_right (hq : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src) :
    (flipPair q).1.rect.right = (pairFlipCols q).2.1 := by
  rw [flipPair, dif_pos hq]
  rfl

/-- The left side of the second rectangle of the flipped pair. -/
theorem flipPair_snd_left (hq : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src) :
    (flipPair q).2.rect.left = (pairFlipCols q).2.2.1 := by
  rw [flipPair, dif_pos hq]
  rfl

/-- The right side of the second rectangle of the flipped pair. -/
theorem flipPair_snd_right (hq : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src) :
    (flipPair q).2.rect.right = (pairFlipCols q).2.2.2 := by
  rw [flipPair, dif_pos hq]
  rfl

/-- The intermediate state of the flipped pair. -/
theorem flipPair_snd_src (hq : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src) :
    (flipPair q).2.src = q.1.src * Equiv.swap (pairFlipCols q).1 (pairFlipCols q).2.1 := by
  rw [flipPair, dif_pos hq]
  rfl

/-- In the flipped pair the second rectangle starts where the first ends. -/
theorem flipPair_fst_tgt (hq : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src) :
    (flipPair q).1.tgt = (flipPair q).2.src := by
  rw [(flipPair q).1.tgt_eq, flipPair_fst_src hq, flipPair_fst_left hq, flipPair_fst_right hq,
    flipPair_snd_src hq]

/-- The flipped pair ends at the same state. -/
theorem flipPair_snd_tgt (hq : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src) :
    (flipPair q).2.tgt = q.2.tgt := by
  rw [(flipPair q).2.tgt_eq, flipPair_snd_src hq, flipPair_snd_left hq, flipPair_snd_right hq,
    (isFlip_pair hq.1 hq.2).2.2.2.2.1, q.2.tgt_eq, ← hq.1, q.1.tgt_eq]

/-- The flipped pair passes through a different intermediate state. -/
theorem flipPair_snd_src_ne (hq : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src) :
    (flipPair q).2.src ≠ q.2.src := by
  rw [flipPair_snd_src hq, ← hq.1, q.1.tgt_eq]
  exact (isFlip_pair hq.1 hq.2).2.2.2.2.2.2.1

/-- The flipped pair has the same 2-chain. -/
theorem juxt_flipPair (hq : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src) :
    juxt (flipPair q).1 (flipPair q).2 = juxt q.1 q.2 := by
  funext p
  rw [juxt_apply (flipPair_fst_tgt hq), juxt_apply hq.1, flipPair_fst_src hq,
    flipPair_fst_left hq, flipPair_fst_right hq, flipPair_snd_left hq, flipPair_snd_right hq]
  exact (isFlip_pair hq.1 hq.2).2.2.2.2.2.1 p.1 p.2

/-- The flipped pair is again a juxtaposition that does not return to its initial state. -/
theorem flipPair_mem (hq : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src) :
    (flipPair q).1.tgt = (flipPair q).2.src ∧ (flipPair q).2.tgt ≠ (flipPair q).1.src := by
  refine ⟨flipPair_fst_tgt hq, ?_⟩
  rw [flipPair_snd_tgt hq, flipPair_fst_src hq]
  exact hq.2

/-- The columns of the other decomposition of the flipped pair are those of the pair. -/
theorem pairFlipCols_flipPair (hq : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src) :
    pairFlipCols (flipPair q) =
      (q.1.rect.left, q.1.rect.right, q.2.rect.left, q.2.rect.right) := by
  unfold pairFlipCols
  rw [flipPair_fst_src hq, flipPair_fst_left hq, flipPair_fst_right hq, flipPair_snd_left hq,
    flipPair_snd_right hq]
  exact (isFlip_pair hq.1 hq.2).2.2.2.2.2.2.2

/-- Flipping twice gives back the pair. -/
theorem flipPair_flipPair (hq : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src) :
    flipPair (flipPair q) = q := by
  have hq' := flipPair_mem hq
  have H := pairFlipCols_flipPair hq
  refine Prod.ext (EmptyRectB.ext_cols ?_ ?_ ?_) (EmptyRectB.ext_cols ?_ ?_ ?_)
  · rw [flipPair_fst_src hq', flipPair_fst_src hq]
  · rw [flipPair_fst_left hq', H]
  · rw [flipPair_fst_right hq', H]
  · rw [flipPair_snd_src hq', H, flipPair_fst_src hq, ← hq.1, q.1.tgt_eq]
  · rw [flipPair_snd_left hq', H]
  · rw [flipPair_snd_right hq', H]

/-- The two rectangles of a juxtaposition that does not return to its initial state and the two
rectangles of the other decomposition are four different empty rectangles. -/
theorem flipPair_nodup (hq : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src) :
    [q.1, q.2, (flipPair q).1, (flipPair q).2].Nodup := by
  have h1 : q.1.src ≠ q.2.src := by
    rw [← hq.1]
    exact q.1.tgt_ne_src.symm
  have h2 : (flipPair q).1.src = q.1.src := flipPair_fst_src hq
  have h3 : (flipPair q).2.src ≠ q.2.src := flipPair_snd_src_ne hq
  have h4 : (flipPair q).2.src ≠ (flipPair q).1.src := by
    rw [← flipPair_fst_tgt hq]
    exact (flipPair q).1.tgt_ne_src
  have a1 : q.1 ≠ q.2 := fun e => h1 (congrArg EmptyRectB.src e)
  have a2 : q.1 ≠ (flipPair q).1 := by
    intro e
    apply h3
    rw [← flipPair_fst_tgt hq, ← e, hq.1]
  have a3 : q.1 ≠ (flipPair q).2 := by
    intro e
    apply h4
    rw [← e, h2]
  have a4 : q.2 ≠ (flipPair q).1 := by
    intro e
    apply h1
    rw [e, h2]
  have a5 : q.2 ≠ (flipPair q).2 := fun e => h3 (congrArg EmptyRectB.src e).symm
  have a6 : (flipPair q).1 ≠ (flipPair q).2 := fun e => h4 (congrArg EmptyRectB.src e).symm
  simp [a1, a2, a3, a4, a5, a6]

end FlipPair

/-! ### Juxtapositions that return to the initial state -/

section Thin

/-- A rectangle whose right side is the cyclic successor of its left side is empty. -/
theorem emptyAt_finRotate (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (a : Fin n) :
    EmptyAt x a (finRotate n a) :=
  emptyAt_of_forall_not_col x ((forall_not_inOpenArc_iff (finRotate_ne_self hn).symm).2 rfl)

/-- The two columns of the state `x` on the horizontal circle `c` and on its cyclic successor are
different. -/
theorem symm_ne_symm_finRotate (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (c : Fin n) :
    x.symm c ≠ x.symm (finRotate n c) :=
  fun h => finRotate_ne_self hn (x.symm.injective h).symm

/-- The rectangle from `x` whose lower side is on `c` and whose upper side is on the cyclic
successor of `c` is empty. -/
theorem emptyAt_symm_finRotate (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (c : Fin n) :
    EmptyAt x (x.symm c) (x.symm (finRotate n c)) := by
  refine emptyAt_of_forall_not_row ?_
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (forall_not_inOpenArc_iff (finRotate_ne_self hn).symm).2 rfl

/-- The rectangle that follows the one of `emptyAt_symm_finRotate` and completes the row above
`c` is empty. -/
theorem emptyAt_swap_symm_finRotate (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (c : Fin n) :
    EmptyAt (x * Equiv.swap (x.symm c) (x.symm (finRotate n c))) (x.symm (finRotate n c))
      (x.symm c) := by
  refine emptyAt_of_forall_not_row ?_
  rw [mul_swap_apply_right, mul_swap_apply_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (forall_not_inOpenArc_iff (finRotate_ne_self hn).symm).2 rfl

/-- The two empty rectangles starting at `x` whose juxtaposition is the vertical annulus of width
one to the right of the vertical circle `a`. -/
def colPair (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (a : Fin n) : EmptyRectB n × EmptyRectB n :=
  (EmptyRectB.ofCols x a (finRotate n a) (finRotate_ne_self hn).symm (emptyAt_finRotate hn x a),
    EmptyRectB.ofCols (x * Equiv.swap a (finRotate n a)) a (finRotate n a)
      (finRotate_ne_self hn).symm (emptyAt_finRotate hn _ a))

/-- The two empty rectangles starting at `x` whose juxtaposition is the horizontal annulus of
height one above the horizontal circle `c`. -/
def rowPair (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (c : Fin n) : EmptyRectB n × EmptyRectB n :=
  (EmptyRectB.ofCols x (x.symm c) (x.symm (finRotate n c)) (symm_ne_symm_finRotate hn x c)
      (emptyAt_symm_finRotate hn x c),
    EmptyRectB.ofCols (x * Equiv.swap (x.symm c) (x.symm (finRotate n c)))
      (x.symm (finRotate n c)) (x.symm c) (symm_ne_symm_finRotate hn x c).symm
      (emptyAt_swap_symm_finRotate hn x c))

variable (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))

/-- `colPair` ends where it starts. -/
theorem colPair_snd_tgt (a : Fin n) : (colPair hn x a).2.tgt = x := by
  change x * Equiv.swap a (finRotate n a) * Equiv.swap a (finRotate n a) = x
  rw [mul_assoc, Equiv.swap_mul_self, mul_one]

/-- `rowPair` ends where it starts. -/
theorem rowPair_snd_tgt (c : Fin n) : (rowPair hn x c).2.tgt = x := by
  change x * Equiv.swap (x.symm c) (x.symm (finRotate n c)) *
    Equiv.swap (x.symm (finRotate n c)) (x.symm c) = x
  rw [mul_assoc, Equiv.swap_comm (x.symm (finRotate n c)), Equiv.swap_mul_self, mul_one]

/-- The 2-chain of `colPair` is the vertical annulus of width one. -/
theorem juxt_colPair (a : Fin n) :
    juxt (colPair hn x a).1 (colPair hn x a).2 = vAnnulus a (finRotate n a) := by
  funext p
  rw [juxt_apply rfl]
  exact colChain_add_same x (finRotate_ne_self hn).symm p.1 p.2

/-- The 2-chain of `rowPair` is the horizontal annulus of height one. -/
theorem juxt_rowPair (c : Fin n) :
    juxt (rowPair hn x c).1 (rowPair hn x c).2 = hAnnulus c (finRotate n c) := by
  funext p
  rw [juxt_apply rfl]
  have h := colChain_add_swap x (symm_ne_symm_finRotate hn x c) p.1 p.2
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact h

/-- A juxtaposition of two empty rectangles that returns to its initial state is a `colPair` or a
`rowPair`. -/
theorem eq_colPair_or_eq_rowPair {q : EmptyRectB n × EmptyRectB n} (h : q.1.tgt = q.2.src)
    (hz : q.2.tgt = q.1.src) :
    q = colPair hn q.1.src q.1.rect.left ∨ q = rowPair hn q.1.src q.1.rect.bottom := by
  have h2 : q.2.src = q.1.src * Equiv.swap q.1.rect.left q.1.rect.right := by
    rw [← h, q.1.tgt_eq]
  have e₂ : EmptyAt (q.1.src * Equiv.swap q.1.rect.left q.1.rect.right) q.2.rect.left
      q.2.rect.right := by
    have := q.2.emptyAt
    rwa [h2] at this
  have hz' : q.1.src * Equiv.swap q.1.rect.left q.1.rect.right *
      Equiv.swap q.2.rect.left q.2.rect.right = q.1.src := by
    rw [← h2, ← q.2.tgt_eq, hz]
  rcases (mul_swap_mul_swap_eq_self_iff q.1.rect.left_ne_right q.2.rect.left_ne_right).1 hz'
    with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · left
    rw [hl, hr] at e₂
    have hsucc := q.1.emptyAt.eq_finRotate_of_same q.1.rect.left_ne_right e₂
    refine Prod.ext (EmptyRectB.ext_cols rfl rfl hsucc) (EmptyRectB.ext_cols ?_ hl ?_)
    · rw [h2, hsucc]
      rfl
    · rw [hr, hsucc]
      rfl
  · right
    rw [hl, hr] at e₂
    have hsucc := q.1.emptyAt.apply_eq_finRotate_of_swap q.1.rect.left_ne_right e₂
    have hb : q.1.src.symm q.1.rect.bottom = q.1.rect.left := by
      rw [q.1.bottom_eq, Equiv.symm_apply_apply]
    have ht : q.1.src.symm (finRotate n q.1.rect.bottom) = q.1.rect.right := by
      rw [q.1.bottom_eq, ← hsucc, Equiv.symm_apply_apply]
    refine Prod.ext (EmptyRectB.ext_cols rfl ?_ ?_) (EmptyRectB.ext_cols ?_ ?_ ?_)
    · exact hb.symm
    · exact ht.symm
    · rw [h2]
      change _ = q.1.src * Equiv.swap (q.1.src.symm q.1.rect.bottom)
        (q.1.src.symm (finRotate n q.1.rect.bottom))
      rw [hb, ht]
    · rw [hl]
      exact ht.symm
    · rw [hr]
      exact hb.symm

end Thin

/-! ### Sums over juxtapositions -/

section Sum

variable {M : Type*} [AddCommGroup M]

/-- The pairs of empty rectangles starting at `x` in which the second starts where the first
ends. -/
def pairsFrom (x : Equiv.Perm (Fin n)) : Finset (EmptyRectB n × EmptyRectB n) :=
  univ.filter fun q => q.1.src = x ∧ q.1.tgt = q.2.src

/-- A double sum over the rectangles starting at `x` and the rectangles starting where these end
is a sum over `pairsFrom x`. -/
theorem sum_sum_filter_src (x : Equiv.Perm (Fin n)) (f : EmptyRectB n → EmptyRectB n → M) :
    ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
      ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt), f r₁ r₂ =
    ∑ q ∈ pairsFrom x, f q.1 q.2 := by
  simp only [pairsFrom, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  by_cases h : r₁.src = x
  · simp [h, eq_comm]
  · simp [h]

/-- The two thin-annulus pairs are different: in a `colPair` the two rectangles have the same
left side, in a `rowPair` they do not. -/
theorem colPair_ne_rowPair (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (a c : Fin n) :
    colPair hn x a ≠ rowPair hn x c := by
  intro e
  have h1 : (colPair hn x a).2.rect.left = (colPair hn x a).1.rect.left := rfl
  rw [e] at h1
  exact symm_ne_symm_finRotate hn x c h1.symm

/-- The juxtapositions from `x` that return to `x` are the `colPair`s and the `rowPair`s. -/
theorem filter_pairsFrom_tgt_eq (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) :
    (pairsFrom x).filter (fun q => q.2.tgt = x) =
      univ.image (colPair hn x) ∪ univ.image (rowPair hn x) := by
  ext q
  simp only [pairsFrom, mem_filter, mem_univ, true_and, mem_union, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases eq_colPair_or_eq_rowPair hn h2 (h3.trans h1.symm) with h | h
    · exact Or.inl ⟨q.1.rect.left, by rw [← h1]; exact h.symm⟩
    · exact Or.inr ⟨q.1.rect.bottom, by rw [← h1]; exact h.symm⟩
  · rintro (⟨a, rfl⟩ | ⟨c, rfl⟩)
    · exact ⟨⟨rfl, rfl⟩, colPair_snd_tgt hn x a⟩
    · exact ⟨⟨rfl, rfl⟩, rowPair_snd_tgt hn x c⟩

/-- A sum over the juxtapositions from `x` of a quantity that cancels between a juxtaposition not
returning to `x` and its other decomposition reduces to the thin annuli. -/
theorem sum_pairsFrom_eq (hn : 2 ≤ n) (x : Equiv.Perm (Fin n))
    (w : EmptyRectB n × EmptyRectB n → M)
    (hw : ∀ q : EmptyRectB n × EmptyRectB n, q.1.src = x → q.1.tgt = q.2.src → q.2.tgt ≠ x →
      w q + w (flipPair q) = 0) :
    ∑ q ∈ pairsFrom x, w q = ∑ a, w (colPair hn x a) + ∑ c, w (rowPair hn x c) := by
  rw [← Finset.sum_filter_add_sum_filter_not (pairsFrom x) (fun q => q.2.tgt = x)]
  have h0 : ∑ q ∈ (pairsFrom x).filter (fun q => ¬ q.2.tgt = x), w q = 0 := by
    have key : ∀ q ∈ (pairsFrom x).filter (fun q => ¬ q.2.tgt = x),
        q.1.src = x ∧ q.1.tgt = q.2.src ∧ q.2.tgt ≠ x ∧
          (q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src) := by
      intro q hq
      simp only [pairsFrom, mem_filter, mem_univ, true_and] at hq
      exact ⟨hq.1.1, hq.1.2, hq.2, hq.1.2, by rw [hq.1.1]; exact hq.2⟩
    refine Finset.sum_involution (fun q _ => flipPair q) ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨h1, h2, h3, -⟩ := key q hq
      exact hw q h1 h2 h3
    · intro q hq _ e
      obtain ⟨-, -, -, h4⟩ := key q hq
      exact flipPair_snd_src_ne h4 (congrArg (fun q => q.2.src) e)
    · intro q hq
      obtain ⟨h1, -, h3, h4⟩ := key q hq
      simp only [pairsFrom, mem_filter, mem_univ, true_and]
      refine ⟨⟨(flipPair_fst_src h4).trans h1, flipPair_fst_tgt h4⟩, ?_⟩
      rw [flipPair_snd_tgt h4]
      exact h3
    · intro q hq
      obtain ⟨-, -, -, h4⟩ := key q hq
      exact flipPair_flipPair h4
  rw [h0, add_zero, filter_pairsFrom_tgt_eq hn x, Finset.sum_union, Finset.sum_image,
    Finset.sum_image]
  · intro c _ c' _ e
    have h1 : (rowPair hn x c).1.rect.bottom = c := Equiv.apply_symm_apply x c
    have h2 : (rowPair hn x c').1.rect.bottom = c' := Equiv.apply_symm_apply x c'
    rw [← h1, ← h2, e]
  · intro a _ a' _ e
    exact congrArg (fun q : EmptyRectB n × EmptyRectB n => q.1.rect.left) e
  · rw [Finset.disjoint_left]
    intro q h1 h2
    obtain ⟨a, -, rfl⟩ := mem_image.1 h1
    obtain ⟨c, -, hc⟩ := mem_image.1 h2
    exact colPair_ne_rowPair hn x a c hc.symm

/-- The 2-chain of a vertical annulus between a vertical circle and itself is zero. -/
theorem vAnnulus_self (a : Fin n) : vAnnulus a a = 0 := by
  funext p
  have : ¬ InArc a a p.1 := by simp only [InArc]; omega
  simp [vAnnulus, this]

/-- The 2-chain of a horizontal annulus between a horizontal circle and itself is zero. -/
theorem hAnnulus_self (c : Fin n) : hAnnulus c c = 0 := by
  funext p
  have : ¬ InArc c c p.2 := by simp only [InArc]; omega
  simp [hAnnulus, this]

/-- On a grid with at most one vertical circle there is no empty rectangle. -/
theorem isEmpty_emptyRect_of_lt_two (hn : n < 2) : IsEmpty (EmptyRectB n) := by
  refine ⟨fun r => r.rect.left_ne_right ?_⟩
  apply Fin.ext
  have h1 := r.rect.left.isLt
  have h2 := r.rect.right.isLt
  omega

/-- **Counting juxtapositions with signs.** Let `S` be a sign assignment and `F` any quantity
depending on a 2-chain and a state. The sum, over all pairs `r₁`, `r₂` of empty rectangles with
`r₁` starting at `x` and `r₂` starting where `r₁` ends, of the product of their signs times
`F (r₁ ∗ r₂) r₂.tgt`, equals the sum over `i` of `F` at the row above the horizontal circle `i`
minus `F` at the column to the right of the vertical circle `i`, both at the state `x`. -/
theorem SignAssignment.sum_juxt (S : SignAssignment n)
    (F : (Fin n × Fin n → ℤ) → Equiv.Perm (Fin n) → M) (x : Equiv.Perm (Fin n)) :
    ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
      ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
        ((S.sign r₁ * S.sign r₂ : ℤˣ) : ℤ) • F (juxt r₁ r₂) r₂.tgt =
    ∑ i : Fin n, (F (hAnnulus i (finRotate n i)) x - F (vAnnulus i (finRotate n i)) x) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have := isEmpty_emptyRect_of_lt_two hn
    have hs : ∀ i : Fin n, finRotate n i = i := by
      intro i
      apply Fin.ext
      have h1 := i.isLt
      have h2 := (finRotate n i).isLt
      omega
    simp [hs, vAnnulus_self, hAnnulus_self]
  · rw [sum_sum_filter_src x
        fun r₁ r₂ => ((S.sign r₁ * S.sign r₂ : ℤˣ) : ℤ) • F (juxt r₁ r₂) r₂.tgt,
      sum_pairsFrom_eq hn x
        (fun q => ((S.sign q.1 * S.sign q.2 : ℤˣ) : ℤ) • F (juxt q.1 q.2) q.2.tgt)]
    · have hc : ∀ a, ((S.sign (colPair hn x a).1 * S.sign (colPair hn x a).2 : ℤˣ) : ℤ) •
          F (juxt (colPair hn x a).1 (colPair hn x a).2) (colPair hn x a).2.tgt =
          -F (vAnnulus a (finRotate n a)) x := by
        intro a
        rw [S.vert _ _ rfl ⟨a, finRotate n a, (finRotate_ne_self hn).symm, juxt_colPair hn x a⟩,
          juxt_colPair, colPair_snd_tgt]
        simp
      have hr : ∀ c, ((S.sign (rowPair hn x c).1 * S.sign (rowPair hn x c).2 : ℤˣ) : ℤ) •
          F (juxt (rowPair hn x c).1 (rowPair hn x c).2) (rowPair hn x c).2.tgt =
          F (hAnnulus c (finRotate n c)) x := by
        intro c
        rw [S.horiz _ _ rfl ⟨c, finRotate n c, (finRotate_ne_self hn).symm, juxt_rowPair hn x c⟩,
          juxt_rowPair, rowPair_snd_tgt]
        simp
      simp only [hc, hr, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
      abel
    · intro q h1 h2 h3
      have hq : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src := ⟨h2, by rw [h1]; exact h3⟩
      have hsq := S.sq q.1 q.2 (flipPair q).1 (flipPair q).2 h2 (flipPair_fst_tgt hq)
        (flipPair_fst_src hq).symm (flipPair_snd_tgt hq).symm (juxt_flipPair hq).symm
        (flipPair_nodup hq)
      rw [juxt_flipPair hq, flipPair_snd_tgt hq, hsq]
      simp

/-- **Counting juxtapositions without signs.** In a group where `m + m = 0` for all `m`, the sum
over all pairs `r₁`, `r₂` of empty rectangles with `r₁` starting at `x` and `r₂` starting where
`r₁` ends of `F (r₁ ∗ r₂) r₂.tgt` equals the sum over `i` of `F` at the row above the horizontal
circle `i` plus `F` at the column to the right of the vertical circle `i`, at the state `x`. -/
theorem sum_juxt_of_add_self (h2 : ∀ m : M, m + m = 0)
    (F : (Fin n × Fin n → ℤ) → Equiv.Perm (Fin n) → M) (x : Equiv.Perm (Fin n)) :
    ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
      ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt), F (juxt r₁ r₂) r₂.tgt =
    ∑ i : Fin n, (F (hAnnulus i (finRotate n i)) x + F (vAnnulus i (finRotate n i)) x) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have := isEmpty_emptyRect_of_lt_two hn
    have hs : ∀ i : Fin n, finRotate n i = i := by
      intro i
      apply Fin.ext
      have h1 := i.isLt
      have h2 := (finRotate n i).isLt
      omega
    simp [hs, vAnnulus_self, hAnnulus_self, h2]
  · rw [sum_sum_filter_src x fun r₁ r₂ => F (juxt r₁ r₂) r₂.tgt,
      sum_pairsFrom_eq hn x (fun q => F (juxt q.1 q.2) q.2.tgt)]
    · simp only [juxt_colPair, juxt_rowPair, colPair_snd_tgt, rowPair_snd_tgt,
        Finset.sum_add_distrib]
      abel
    · intro q h1 h3 h4
      have hq : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src := ⟨h3, by rw [h1]; exact h4⟩
      rw [juxt_flipPair hq, flipPair_snd_tgt hq]
      exact h2 _

end Sum

/-! ### Jumps of 2-chains across the grid circles -/

/-- The indicator of a half-open arc jumps by `1` at its initial point and by `-1` at its final
point, when passing from a circle to its cyclic successor. -/
theorem arcInd_finRotate_sub (a b i : Fin n) :
    arcInd a b (finRotate n i) - arcInd a b i =
      (if finRotate n i = a then 1 else 0) - (if finRotate n i = b then 1 else 0) := by
  have hv := coe_finRotate_eq i
  unfold arcInd
  split_ifs with h1 h2 h3 h4 <;> simp only [InArc] at * <;> split_ifs at hv <;> omega

/-- The indicator of a half-open arc jumps by `1` at its initial point and by `-1` at its final
point, when arriving from the cyclic predecessor. -/
theorem arcInd_sub_symm (a b c : Fin n) :
    arcInd a b c - arcInd a b ((finRotate n).symm c) =
      (if c = a then 1 else 0) - (if c = b then 1 else 0) := by
  obtain ⟨i, rfl⟩ := (finRotate n).surjective c
  rw [Equiv.symm_apply_apply]
  exact arcInd_finRotate_sub a b i

/-- A half-open arc between different points has a positive number of points. -/
theorem sum_arcInd_pos {a b : Fin n} (hab : a ≠ b) : 0 < ∑ j, arcInd a b j := by
  have h0 : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ arcInd a b j := fun j _ => by
    unfold arcInd
    split_ifs <;> simp
  have h1 : arcInd a b a = 1 := by
    unfold arcInd
    rw [if_pos (inArc_left hab)]
  calc (0 : ℤ) < arcInd a b a := by rw [h1]; exact one_pos
    _ ≤ ∑ j, arcInd a b j := Finset.single_le_sum h0 (Finset.mem_univ a)

/-- The jump of a 2-chain across the vertical circle `c`: the sum over the rows of its
multiplicity just to the right of `c` minus its multiplicity just to the left. -/
def colJump (D : Fin n × Fin n → ℤ) (c : Fin n) : ℤ :=
  ∑ j, (D (c, j) - D ((finRotate n).symm c, j))

/-- The jump of a 2-chain across the horizontal circle `c`: the sum over the columns of its
multiplicity just above `c` minus its multiplicity just below. -/
def rowJump (D : Fin n × Fin n → ℤ) (c : Fin n) : ℤ :=
  ∑ i, (D (i, c) - D (i, (finRotate n).symm c))

/-- The jump across a vertical circle is additive in the 2-chain. -/
theorem colJump_add (D D' : Fin n × Fin n → ℤ) (c : Fin n) :
    colJump (D + D') c = colJump D c + colJump D' c := by
  unfold colJump
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  ring

/-- The jump across a horizontal circle is additive in the 2-chain. -/
theorem rowJump_add (D D' : Fin n × Fin n → ℤ) (c : Fin n) :
    rowJump (D + D') c = rowJump D c + rowJump D' c := by
  unfold rowJump
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  ring

/-- A horizontal annulus does not jump across vertical circles. -/
theorem colJump_hAnnulus (a b c : Fin n) : colJump (hAnnulus a b) c = 0 := by
  simp [colJump, hAnnulus]

/-- A vertical annulus does not jump across horizontal circles. -/
theorem rowJump_vAnnulus (a b c : Fin n) : rowJump (vAnnulus a b) c = 0 := by
  simp [rowJump, vAnnulus]

/-! ### Jump functions -/

/-- The jump function of a rectangle of height `H` with its left side on `a` and its right side
on `b`: `H` at `a`, `-H` at `b`, zero elsewhere. -/
def sideJump (a b : Fin n) (H : ℤ) (c : Fin n) : ℤ :=
  (if c = a then H else 0) - (if c = b then H else 0)

/-- The jump function at the left side. -/
theorem sideJump_left {a b : Fin n} (hab : a ≠ b) (H : ℤ) : sideJump a b H a = H := by
  simp [sideJump, hab]

/-- The jump function at the right side. -/
theorem sideJump_right {a b : Fin n} (hab : a ≠ b) (H : ℤ) : sideJump a b H b = -H := by
  simp [sideJump, hab.symm]

/-- The jump function away from the two sides. -/
theorem sideJump_of_ne {a b c : Fin n} (hca : c ≠ a) (hcb : c ≠ b) (H : ℤ) :
    sideJump a b H c = 0 := by
  simp [sideJump, hca, hcb]

/-- Where the sum of the jump functions of two rectangles is positive, one of them has its left
side. -/
theorem eq_left_of_sideJump_add_pos {a b a' b' c : Fin n} {H H' : ℤ} (hH : 0 < H) (hH' : 0 < H')
    (h : 0 < sideJump a b H c + sideJump a' b' H' c) : c = a ∨ c = a' := by
  unfold sideJump at h
  by_contra hc
  rw [not_or] at hc
  rw [if_neg hc.1, if_neg hc.2] at h
  split_ifs at h <;> omega

/-- Where the sum of the jump functions of two rectangles is negative, one of them has its right
side. -/
theorem eq_right_of_sideJump_add_neg {a b a' b' c : Fin n} {H H' : ℤ} (hH : 0 < H)
    (hH' : 0 < H') (h : sideJump a b H c + sideJump a' b' H' c < 0) : c = b ∨ c = b' := by
  unfold sideJump at h
  by_contra hc
  rw [not_or] at hc
  rw [if_neg hc.1, if_neg hc.2] at h
  split_ifs at h <;> omega

/-- The jumps of a rectangle across the vertical circles form the jump function of its left and
right sides, for a positive height. -/
theorem RectB.exists_colJump_eq_sideJump (r : RectB n) :
    ∃ H : ℤ, 0 < H ∧ ∀ c, colJump r.chain c = sideJump r.left r.right H c := by
  refine ⟨∑ j, arcInd r.bottom r.top j, sum_arcInd_pos r.bottom_ne_top, fun c => ?_⟩
  unfold colJump sideJump
  simp only [RectB.chain_apply, ← sub_mul, arcInd_sub_symm, ← Finset.mul_sum]
  split_ifs <;> simp

/-- The jumps of a rectangle across the horizontal circles form the jump function of its lower
and upper sides, for a positive width. -/
theorem RectB.exists_rowJump_eq_sideJump (r : RectB n) :
    ∃ W : ℤ, 0 < W ∧ ∀ c, rowJump r.chain c = sideJump r.bottom r.top W c := by
  refine ⟨∑ i, arcInd r.left r.right i, sum_arcInd_pos r.left_ne_right, fun c => ?_⟩
  unfold rowJump sideJump
  simp only [RectB.chain_apply, ← mul_sub, arcInd_sub_symm, ← Finset.sum_mul]
  split_ifs <;> simp

/-- The jumps of a juxtaposition of two rectangles across the vertical circles. -/
theorem exists_colJump_juxt (r₁ r₂ : EmptyRectB n) :
    ∃ H₁ H₂ : ℤ, 0 < H₁ ∧ 0 < H₂ ∧ ∀ c, colJump (juxt r₁ r₂) c =
      sideJump r₁.rect.left r₁.rect.right H₁ c + sideJump r₂.rect.left r₂.rect.right H₂ c := by
  obtain ⟨H₁, h₁, e₁⟩ := r₁.rect.exists_colJump_eq_sideJump
  obtain ⟨H₂, h₂, e₂⟩ := r₂.rect.exists_colJump_eq_sideJump
  exact ⟨H₁, H₂, h₁, h₂, fun c => by rw [juxt, colJump_add, e₁, e₂]⟩

/-- The jumps of a juxtaposition of two rectangles across the horizontal circles. -/
theorem exists_rowJump_juxt (r₁ r₂ : EmptyRectB n) :
    ∃ W₁ W₂ : ℤ, 0 < W₁ ∧ 0 < W₂ ∧ ∀ c, rowJump (juxt r₁ r₂) c =
      sideJump r₁.rect.bottom r₁.rect.top W₁ c + sideJump r₂.rect.bottom r₂.rect.top W₂ c := by
  obtain ⟨W₁, h₁, e₁⟩ := r₁.rect.exists_rowJump_eq_sideJump
  obtain ⟨W₂, h₂, e₂⟩ := r₂.rect.exists_rowJump_eq_sideJump
  exact ⟨W₁, W₂, h₁, h₂, fun c => by rw [juxt, rowJump_add, e₁, e₂]⟩

/-! ### Column pairs with the same jumps -/

section Cols

variable {a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' : Fin n} {H₁ H₂ H₁' H₂' : ℤ}

/-- Two pairs of rectangles with the same jumps and the same product of transpositions, the
first of them on four different columns, are equal or exchanged. -/
theorem cols_of_disjoint (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂)
    (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (hH₁' : 0 < H₁') (hH₂' : 0 < H₂')
    (E : ∀ c : Fin n, sideJump a₁ b₁ H₁ c + sideJump a₂ b₂ H₂ c =
      sideJump a₁' b₁' H₁' c + sideJump a₂' b₂' H₂' c)
    (P : ∀ c, Equiv.swap a₁ b₁ (Equiv.swap a₂ b₂ c) = Equiv.swap a₁' b₁' (Equiv.swap a₂' b₂' c))
    (hD : a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂) :
    (a₁' = a₁ ∧ b₁' = b₁ ∧ a₂' = a₂ ∧ b₂' = b₂) ∨
      (a₁' = a₂ ∧ b₁' = b₂ ∧ a₂' = a₁ ∧ b₂' = b₁) := by
  obtain ⟨h12, h1b, hb2, hbb⟩ := hD
  have ea₁ : a₁ = a₁' ∨ a₁ = a₂' := eq_left_of_sideJump_add_pos hH₁' hH₂' (by
    rw [← E, sideJump_left hab₁, sideJump_of_ne h12 h1b]; omega)
  have ea₂ : a₂ = a₁' ∨ a₂ = a₂' := eq_left_of_sideJump_add_pos hH₁' hH₂' (by
    rw [← E, sideJump_of_ne h12.symm hb2.symm, sideJump_left hab₂]; omega)
  have eb₁ : b₁ = b₁' ∨ b₁ = b₂' := eq_right_of_sideJump_add_neg hH₁' hH₂' (by
    rw [← E, sideJump_right hab₁, sideJump_of_ne hb2 hbb]; omega)
  have eb₂ : b₂ = b₁' ∨ b₂ = b₂' := eq_right_of_sideJump_add_neg hH₁' hH₂' (by
    rw [← E, sideJump_of_ne h1b.symm hbb.symm, sideJump_right hab₂]; omega)
  have p1 := P a₁
  rw [Equiv.swap_apply_of_ne_of_ne h12 h1b, Equiv.swap_apply_left] at p1
  clear E P
  simp only [Equiv.swap_apply_def] at p1
  grind

/-- Two pairs of rectangles with the same jumps and the same product of transpositions, each of
them sharing its left sides or its right sides, are equal. -/
theorem cols_eq_of_sameSide (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂) (hab₁' : a₁' ≠ b₁')
    (hab₂' : a₂' ≠ b₂') (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (hH₁' : 0 < H₁') (hH₂' : 0 < H₂')
    (E : ∀ c : Fin n, sideJump a₁ b₁ H₁ c + sideJump a₂ b₂ H₂ c =
      sideJump a₁' b₁' H₁' c + sideJump a₂' b₂' H₂' c)
    (P : ∀ c, Equiv.swap a₁ b₁ (Equiv.swap a₂ b₂ c) = Equiv.swap a₁' b₁' (Equiv.swap a₂' b₂' c))
    (hS : (a₁ = a₂ ∧ b₁ ≠ b₂) ∨ (b₁ = b₂ ∧ a₁ ≠ a₂))
    (hS' : (a₁' = a₂' ∧ b₁' ≠ b₂') ∨ (b₁' = b₂' ∧ a₁' ≠ a₂')) :
    a₁ = a₁' ∧ b₁ = b₁' ∧ a₂ = a₂' ∧ b₂ = b₂' := by
  rcases hS with ⟨rfl, hb⟩ | ⟨rfl, ha⟩ <;> rcases hS' with ⟨rfl, hb'⟩ | ⟨rfl, ha'⟩
  · have h1 : a₁ = a₁' :=
      (eq_left_of_sideJump_add_pos hH₁' hH₂' (c := a₁) (by
        rw [← E, sideJump_left hab₁, sideJump_left hab₂]; omega)).elim id id
    have p1 := P a₁
    have p2 := P b₂
    clear E P
    simp only [Equiv.swap_apply_def] at p1 p2
    grind
  · exfalso
    have h1 : a₁' = a₁ :=
      (eq_left_of_sideJump_add_pos hH₁ hH₂ (c := a₁') (by
        rw [E, sideJump_left hab₁', sideJump_of_ne ha' hab₁']; omega)).elim id id
    have h2 : a₂' = a₁ :=
      (eq_left_of_sideJump_add_pos hH₁ hH₂ (c := a₂') (by
        rw [E, sideJump_of_ne (Ne.symm ha') hab₂', sideJump_left hab₂']; omega)).elim id id
    exact ha' (h1.trans h2.symm)
  · exfalso
    have h1 : a₁ = a₁' :=
      (eq_left_of_sideJump_add_pos hH₁' hH₂' (c := a₁) (by
        rw [← E, sideJump_left hab₁, sideJump_of_ne ha hab₁]; omega)).elim id id
    have h2 : a₂ = a₁' :=
      (eq_left_of_sideJump_add_pos hH₁' hH₂' (c := a₂) (by
        rw [← E, sideJump_of_ne (Ne.symm ha) hab₂, sideJump_left hab₂]; omega)).elim id id
    exact ha (h1.trans h2.symm)
  · have h1 : b₁ = b₁' :=
      (eq_right_of_sideJump_add_neg hH₁' hH₂' (c := b₁) (by
        rw [← E, sideJump_right hab₁, sideJump_right hab₂]; omega)).elim id id
    have p1 := P b₁
    have p2 := P a₂
    clear E P
    simp only [Equiv.swap_apply_def] at p1 p2
    grind

/-- Two rectangles of a juxtaposition that does not return to its initial state are on four
different columns, or share their left sides or their right sides only, or the right side of one
is the left side of the other and their other sides differ. -/
theorem cols_trichotomy (hne : ¬ ((a₂ = a₁ ∧ b₂ = b₁) ∨ (a₂ = b₁ ∧ b₂ = a₁))) :
    (a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂) ∨
      ((a₁ = a₂ ∧ b₁ ≠ b₂) ∨ (b₁ = b₂ ∧ a₁ ≠ a₂)) ∨
      ((b₁ = a₂ ∧ a₁ ≠ b₂) ∨ (a₁ = b₂ ∧ b₁ ≠ a₂)) := by
  grind

/-- The other decomposition of two rectangles in which the right side of one is the left side of
the other consists of two rectangles that share their left sides or their right sides. -/
theorem sameSide_flipCols (x : Equiv.Perm (Fin n)) (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂)
    (hT : (b₁ = a₂ ∧ a₁ ≠ b₂) ∨ (a₁ = b₂ ∧ b₁ ≠ a₂)) :
    ((flipCols x a₁ b₁ a₂ b₂).1 = (flipCols x a₁ b₁ a₂ b₂).2.2.1 ∧
        (flipCols x a₁ b₁ a₂ b₂).2.1 ≠ (flipCols x a₁ b₁ a₂ b₂).2.2.2) ∨
      ((flipCols x a₁ b₁ a₂ b₂).2.1 = (flipCols x a₁ b₁ a₂ b₂).2.2.2 ∧
        (flipCols x a₁ b₁ a₂ b₂).1 ≠ (flipCols x a₁ b₁ a₂ b₂).2.2.1) := by
  unfold flipCols
  split_ifs <;> grind

end Cols

/-! ### Decompositions of a domain into two empty rectangles -/

section Decompositions

variable {r₁ r₂ r₁' r₂' : EmptyRectB n}

/-- Two juxtapositions of empty rectangles with the same initial and final states have the same
product of transpositions of columns. -/
theorem swap_swap_eq_of_tgt_eq (h : r₁.tgt = r₂.src) (h' : r₁'.tgt = r₂'.src)
    (hs : r₁.src = r₁'.src) (ht : r₂.tgt = r₂'.tgt) (c : Fin n) :
    Equiv.swap r₁.rect.left r₁.rect.right (Equiv.swap r₂.rect.left r₂.rect.right c) =
      Equiv.swap r₁'.rect.left r₁'.rect.right (Equiv.swap r₂'.rect.left r₂'.rect.right c) := by
  have e : r₂.tgt = r₁.src * Equiv.swap r₁.rect.left r₁.rect.right *
      Equiv.swap r₂.rect.left r₂.rect.right := by
    rw [r₂.tgt_eq, ← h, r₁.tgt_eq]
  have e' : r₂'.tgt = r₁.src * Equiv.swap r₁'.rect.left r₁'.rect.right *
      Equiv.swap r₂'.rect.left r₂'.rect.right := by
    rw [r₂'.tgt_eq, ← h', r₁'.tgt_eq, ← hs]
  have key := DFunLike.congr_fun (e.symm.trans (ht.trans e')) c
  simp only [Equiv.Perm.mul_apply] at key
  exact r₁.src.injective key

/-- The jumps across the vertical circles of two juxtapositions with the same 2-chain. -/
theorem exists_sideJump_eq (hj : juxt r₁ r₂ = juxt r₁' r₂') :
    ∃ H₁ H₂ H₁' H₂' : ℤ, 0 < H₁ ∧ 0 < H₂ ∧ 0 < H₁' ∧ 0 < H₂' ∧ ∀ c : Fin n,
      sideJump r₁.rect.left r₁.rect.right H₁ c + sideJump r₂.rect.left r₂.rect.right H₂ c =
        sideJump r₁'.rect.left r₁'.rect.right H₁' c +
          sideJump r₂'.rect.left r₂'.rect.right H₂' c := by
  obtain ⟨H₁, H₂, p₁, p₂, e⟩ := exists_colJump_juxt r₁ r₂
  obtain ⟨H₁', H₂', p₁', p₂', e'⟩ := exists_colJump_juxt r₁' r₂'
  exact ⟨H₁, H₂, H₁', H₂', p₁, p₂, p₁', p₂', fun c => by rw [← e, ← e', hj]⟩

/-- Two decompositions of the same domain into two empty rectangles that share their left sides
or their right sides are equal. -/
theorem eq_of_sameSide (h : r₁.tgt = r₂.src) (h' : r₁'.tgt = r₂'.src) (hs : r₁.src = r₁'.src)
    (ht : r₂.tgt = r₂'.tgt) (hj : juxt r₁ r₂ = juxt r₁' r₂')
    (hS : (r₁.rect.left = r₂.rect.left ∧ r₁.rect.right ≠ r₂.rect.right) ∨
      (r₁.rect.right = r₂.rect.right ∧ r₁.rect.left ≠ r₂.rect.left))
    (hS' : (r₁'.rect.left = r₂'.rect.left ∧ r₁'.rect.right ≠ r₂'.rect.right) ∨
      (r₁'.rect.right = r₂'.rect.right ∧ r₁'.rect.left ≠ r₂'.rect.left)) :
    r₁ = r₁' ∧ r₂ = r₂' := by
  obtain ⟨H₁, H₂, H₁', H₂', p₁, p₂, p₁', p₂', E⟩ := exists_sideJump_eq hj
  obtain ⟨ha, hb, ha2, hb2⟩ := cols_eq_of_sameSide r₁.rect.left_ne_right r₂.rect.left_ne_right
    r₁'.rect.left_ne_right r₂'.rect.left_ne_right p₁ p₂ p₁' p₂' E
    (swap_swap_eq_of_tgt_eq h h' hs ht) hS hS'
  have e1 : r₁ = r₁' := EmptyRectB.ext_cols hs ha hb
  refine ⟨e1, EmptyRectB.ext_cols ?_ ha2 hb2⟩
  rw [← h, ← h', e1]

/-- Two decompositions of the same thin annulus into two empty rectangles, with the same initial
state, are equal. -/
theorem eq_of_juxt_eq_of_tgt_eq_src (h : r₁.tgt = r₂.src) (h' : r₁'.tgt = r₂'.src)
    (hs : r₁.src = r₁'.src) (hz : r₂.tgt = r₁.src) (hz' : r₂'.tgt = r₁'.src)
    (hj : juxt r₁ r₂ = juxt r₁' r₂') : r₁ = r₁' := by
  have hn : 2 ≤ n := by
    by_contra hlt
    exact (isEmpty_emptyRect_of_lt_two (Nat.lt_of_not_le hlt)).elim r₁
  rcases eq_colPair_or_eq_rowPair hn (q := (r₁, r₂)) h hz with e | e <;>
    rcases eq_colPair_or_eq_rowPair hn (q := (r₁', r₂')) h' hz' with e' | e'
  · have j := juxt_colPair hn r₁.src r₁.rect.left
    have j' := juxt_colPair hn r₁'.src r₁'.rect.left
    rw [← e] at j
    rw [← e'] at j'
    have key := congrFun (j.symm.trans (hj.trans j')) (r₁.rect.left, r₁.rect.left)
    simp only [vAnnulus, inArc_finRotate_iff hn] at key
    have haa : r₁.rect.left = r₁'.rect.left := by
      by_contra hne
      rw [if_pos trivial, if_neg hne] at key
      exact one_ne_zero key
    have e1 := congrArg Prod.fst e
    have e1' := congrArg Prod.fst e'
    simp only at e1 e1'
    rw [e1, e1', hs, haa]
  · exfalso
    have j := juxt_colPair hn r₁.src r₁.rect.left
    have j' := juxt_rowPair hn r₁'.src r₁'.rect.bottom
    rw [← e] at j
    rw [← e'] at j'
    have key := congrFun (j.symm.trans (hj.trans j'))
      (r₁.rect.left, finRotate n r₁'.rect.bottom)
    simp only [vAnnulus, hAnnulus, inArc_finRotate_iff hn] at key
    rw [if_pos trivial, if_neg (finRotate_ne_self hn)] at key
    exact one_ne_zero key
  · exfalso
    have j := juxt_rowPair hn r₁.src r₁.rect.bottom
    have j' := juxt_colPair hn r₁'.src r₁'.rect.left
    rw [← e] at j
    rw [← e'] at j'
    have key := congrFun (j.symm.trans (hj.trans j'))
      (r₁'.rect.left, finRotate n r₁.rect.bottom)
    simp only [vAnnulus, hAnnulus, inArc_finRotate_iff hn] at key
    rw [if_neg (finRotate_ne_self hn), if_pos trivial] at key
    exact zero_ne_one key
  · have j := juxt_rowPair hn r₁.src r₁.rect.bottom
    have j' := juxt_rowPair hn r₁'.src r₁'.rect.bottom
    rw [← e] at j
    rw [← e'] at j'
    have key := congrFun (j.symm.trans (hj.trans j')) (r₁.rect.left, r₁.rect.bottom)
    simp only [hAnnulus, inArc_finRotate_iff hn] at key
    have hcc : r₁.rect.bottom = r₁'.rect.bottom := by
      by_contra hne
      rw [if_pos trivial, if_neg hne] at key
      exact one_ne_zero key
    have e1 := congrArg Prod.fst e
    have e1' := congrArg Prod.fst e'
    simp only at e1 e1'
    rw [e1, e1', hs, hcc]

/-- **Two decompositions of a domain.** If two different juxtapositions of two empty rectangles
have the same initial state, the same final state and the same 2-chain, then either the four
sides of the first two rectangles are on different vertical circles and the other two rectangles
have the same sides in the other order, or in one of the juxtapositions the two rectangles share
their left sides or their right sides, and in the other one the right side of a rectangle is the
left side of the other rectangle. -/
theorem juxt_eq_juxt_cases (h : r₁.tgt = r₂.src) (h' : r₁'.tgt = r₂'.src)
    (hs : r₁.src = r₁'.src) (ht : r₂.tgt = r₂'.tgt) (hj : juxt r₁ r₂ = juxt r₁' r₂')
    (hne : r₁ ≠ r₁') :
    (r₁.rect.left ≠ r₂.rect.left ∧ r₁.rect.left ≠ r₂.rect.right ∧
        r₁.rect.right ≠ r₂.rect.left ∧ r₁.rect.right ≠ r₂.rect.right ∧
        r₁'.rect.left = r₂.rect.left ∧ r₁'.rect.right = r₂.rect.right ∧
        r₂'.rect.left = r₁.rect.left ∧ r₂'.rect.right = r₁.rect.right) ∨
      (((r₁.rect.left = r₂.rect.left ∧ r₁.rect.right ≠ r₂.rect.right) ∨
          (r₁.rect.right = r₂.rect.right ∧ r₁.rect.left ≠ r₂.rect.left)) ∧
        ((r₁'.rect.right = r₂'.rect.left ∧ r₁'.rect.left ≠ r₂'.rect.right) ∨
          (r₁'.rect.left = r₂'.rect.right ∧ r₁'.rect.right ≠ r₂'.rect.left))) ∨
      (((r₁.rect.right = r₂.rect.left ∧ r₁.rect.left ≠ r₂.rect.right) ∨
          (r₁.rect.left = r₂.rect.right ∧ r₁.rect.right ≠ r₂.rect.left)) ∧
        ((r₁'.rect.left = r₂'.rect.left ∧ r₁'.rect.right ≠ r₂'.rect.right) ∨
          (r₁'.rect.right = r₂'.rect.right ∧ r₁'.rect.left ≠ r₂'.rect.left))) := by
  by_cases hz : r₂.tgt = r₁.src
  · exact absurd (eq_of_juxt_eq_of_tgt_eq_src h h' hs hz (by rw [← ht, hz, hs]) hj) hne
  have hz' : r₂'.tgt ≠ r₁'.src := by rw [← ht, ← hs]; exact hz
  have hT : ¬ ((r₂.rect.left = r₁.rect.left ∧ r₂.rect.right = r₁.rect.right) ∨
      (r₂.rect.left = r₁.rect.right ∧ r₂.rect.right = r₁.rect.left)) := by
    intro hc
    apply hz
    rw [r₂.tgt_eq, ← h, r₁.tgt_eq]
    exact (mul_swap_mul_swap_eq_self_iff r₁.rect.left_ne_right r₂.rect.left_ne_right).2 hc
  have hT' : ¬ ((r₂'.rect.left = r₁'.rect.left ∧ r₂'.rect.right = r₁'.rect.right) ∨
      (r₂'.rect.left = r₁'.rect.right ∧ r₂'.rect.right = r₁'.rect.left)) := by
    intro hc
    apply hz'
    rw [r₂'.tgt_eq, ← h', r₁'.tgt_eq]
    exact (mul_swap_mul_swap_eq_self_iff r₁'.rect.left_ne_right r₂'.rect.left_ne_right).2 hc
  obtain ⟨H₁, H₂, H₁', H₂', p₁, p₂, p₁', p₂', E⟩ := exists_sideJump_eq hj
  have P := swap_swap_eq_of_tgt_eq h h' hs ht
  rcases cols_trichotomy hT with hD | hS | hH
  · rcases cols_of_disjoint r₁.rect.left_ne_right r₂.rect.left_ne_right p₁ p₂ p₁' p₂' E P hD
      with ⟨e1, e2, -, -⟩ | ⟨e1, e2, e3, e4⟩
    · exact absurd (EmptyRectB.ext_cols hs e1.symm e2.symm) hne
    · exact Or.inl ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2, e1, e2, e3, e4⟩
  · rcases cols_trichotomy hT' with hD' | hS' | hH'
    · rcases cols_of_disjoint r₁'.rect.left_ne_right r₂'.rect.left_ne_right p₁' p₂' p₁ p₂
        (fun c => (E c).symm) (fun c => (P c).symm) hD' with ⟨e1, e2, -, -⟩ | ⟨e1, e2, e3, e4⟩
      · exact absurd (EmptyRectB.ext_cols hs e1 e2) hne
      · rcases hS with ⟨e, -⟩ | ⟨e, -⟩
        · exact absurd (e3.symm.trans (e.symm.trans e1)) hD'.1
        · exact absurd (e4.symm.trans (e.symm.trans e2)) hD'.2.2.2
    · exact absurd (eq_of_sameSide h h' hs ht hj hS hS').1 hne
    · exact Or.inr (Or.inl ⟨hS, hH'⟩)
  · rcases cols_trichotomy hT' with hD' | hS' | hH'
    · rcases cols_of_disjoint r₁'.rect.left_ne_right r₂'.rect.left_ne_right p₁' p₂' p₁ p₂
        (fun c => (E c).symm) (fun c => (P c).symm) hD' with ⟨e1, e2, -, -⟩ | ⟨e1, e2, e3, e4⟩
      · exact absurd (EmptyRectB.ext_cols hs e1 e2) hne
      · rcases hH with ⟨e, -⟩ | ⟨e, -⟩
        · exact absurd (e3.symm.trans (e.symm.trans e2)) hD'.2.1
        · exact absurd (e4.symm.trans (e.symm.trans e1)) hD'.2.2.1
    · exact Or.inr (Or.inr ⟨hH, hS'⟩)
    · exfalso
      have hq : (r₁, r₂).1.tgt = (r₁, r₂).2.src ∧ (r₁, r₂).2.tgt ≠ (r₁, r₂).1.src := ⟨h, hz⟩
      have hq' : (r₁', r₂').1.tgt = (r₁', r₂').2.src ∧ (r₁', r₂').2.tgt ≠ (r₁', r₂').1.src :=
        ⟨h', hz'⟩
      have hf := eq_of_sameSide (flipPair_fst_tgt hq) (flipPair_fst_tgt hq')
        (by rw [flipPair_fst_src hq, flipPair_fst_src hq']; exact hs)
        (by rw [flipPair_snd_tgt hq, flipPair_snd_tgt hq']; exact ht)
        (by rw [juxt_flipPair hq, juxt_flipPair hq']; exact hj)
        (by
          rw [flipPair_fst_left hq, flipPair_fst_right hq, flipPair_snd_left hq,
            flipPair_snd_right hq]
          exact sameSide_flipCols _ r₁.rect.left_ne_right r₂.rect.left_ne_right hH)
        (by
          rw [flipPair_fst_left hq', flipPair_fst_right hq', flipPair_snd_left hq',
            flipPair_snd_right hq']
          exact sameSide_flipCols _ r₁'.rect.left_ne_right r₂'.rect.left_ne_right hH')
      have hfe : flipPair (r₁, r₂) = flipPair (r₁', r₂') := Prod.ext hf.1 hf.2
      have hqq := congrArg flipPair hfe
      rw [flipPair_flipPair hq, flipPair_flipPair hq'] at hqq
      exact hne (congrArg Prod.fst hqq)

/-- If the juxtaposition of two empty rectangles is a horizontal annulus, the left side of each
rectangle is the right side of the other. -/
theorem cols_of_juxt_eq_hAnnulus {c d : Fin n} (hj : juxt r₁ r₂ = hAnnulus c d) :
    r₂.rect.left = r₁.rect.right ∧ r₂.rect.right = r₁.rect.left := by
  obtain ⟨H₁, H₂, p₁, p₂, e⟩ := exists_colJump_juxt r₁ r₂
  have E : ∀ i, sideJump r₁.rect.left r₁.rect.right H₁ i +
      sideJump r₂.rect.left r₂.rect.right H₂ i = 0 := fun i => by
    rw [← e, hj, colJump_hAnnulus]
  have e1 := E r₁.rect.left
  have e2 := E r₁.rect.right
  rw [sideJump_left r₁.rect.left_ne_right] at e1
  rw [sideJump_right r₁.rect.left_ne_right] at e2
  unfold sideJump at e1 e2
  constructor
  · by_contra hne
    rw [if_neg (Ne.symm hne)] at e2
    split_ifs at e2 <;> omega
  · by_contra hne
    rw [if_neg (Ne.symm hne)] at e1
    split_ifs at e1 <;> omega

/-- If the juxtaposition of two empty rectangles, the second starting where the first ends, is a
vertical annulus, the two rectangles have the same left side and the same right side. -/
theorem cols_of_juxt_eq_vAnnulus (h : r₁.tgt = r₂.src) {a b : Fin n}
    (hj : juxt r₁ r₂ = vAnnulus a b) :
    r₂.rect.left = r₁.rect.left ∧ r₂.rect.right = r₁.rect.right := by
  obtain ⟨W₁, W₂, p₁, p₂, e⟩ := exists_rowJump_juxt r₁ r₂
  have E : ∀ i, sideJump r₁.rect.bottom r₁.rect.top W₁ i +
      sideJump r₂.rect.bottom r₂.rect.top W₂ i = 0 := fun i => by
    rw [← e, hj, rowJump_vAnnulus]
  have e1 := E r₁.rect.bottom
  have e2 := E r₁.rect.top
  rw [sideJump_left r₁.rect.bottom_ne_top] at e1
  rw [sideJump_right r₁.rect.bottom_ne_top] at e2
  unfold sideJump at e1 e2
  have hbt : r₂.rect.top = r₁.rect.bottom := by
    by_contra hne
    rw [if_neg (Ne.symm hne)] at e1
    split_ifs at e1 <;> omega
  have htb : r₂.rect.bottom = r₁.rect.top := by
    by_contra hne
    rw [if_neg (Ne.symm hne)] at e2
    split_ifs at e2 <;> omega
  constructor
  · apply r₂.src.injective
    rw [r₂.src_left, htb, ← h, r₁.tgt_left]
  · apply r₂.src.injective
    rw [r₂.src_right, hbt, ← h, r₁.tgt_right]

end Decompositions

end Grid
