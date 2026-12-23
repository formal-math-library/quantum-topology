import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The layers of the run of the involution

The run of the involution of a triangle passes through seeds indexed by a height for each row of
the `m`-triangulation.  The point with the weights `(a, p, c)` carries there the function of the
layer `ℓ p`; at the two ends of a row this is a product of two edge functions.  The form of such
a seed is a sum over the strips between consecutive rows, each with a sign, and a term at the top
corner, all pushed forward by these products.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.Involution.rowValue`: the values along a row at given heights.
* `GarsideBaxter.DonaldsonThomas.Involution.stateForm`: the form of the seed at given heights.

## Main statements

* `GarsideBaxter.DonaldsonThomas.Involution.stateForm_start`: the form at the start.
* `GarsideBaxter.DonaldsonThomas.Involution.stateForm_mutateRow`: the mutations of one row.
* `GarsideBaxter.DonaldsonThomas.Involution.stateForm_final`: the form at the end.
-/

namespace GarsideBaxter.DonaldsonThomas.Involution

open Finset

/-- The alternating product of two pairs of values. -/
def wedge (x y : ℤ × ℤ) : ℤ :=
  x.1 * y.2 - x.2 * y.1

/-- The form of a strip between a row `P` of `n + 1` points and a row `Q` of `n` points: the sum
of the alternating products around its triangles. -/
def strip (n : ℕ) (P Q : ℕ → ℤ × ℤ) : ℤ :=
  ∑ a ∈ range n, (wedge (P a) (P (a + 1)) + wedge (P (a + 1)) (Q a) + wedge (Q a) (P a)) +
    ∑ a ∈ range (n - 1),
      (wedge (Q a) (Q (a + 1)) + wedge (Q (a + 1)) (P (a + 1)) + wedge (P (a + 1)) (Q a))

/-- Reflected rows give the opposite form. -/
theorem strip_reflect (n : ℕ) (P Q : ℕ → ℤ × ℤ) :
    strip n (fun a => P (n - a)) (fun a => Q (n - 1 - a)) = -strip n P Q := by
  rw [strip, strip, neg_add, ← sum_neg_distrib, ← sum_neg_distrib,
    ← sum_range_reflect _ n, ← sum_range_reflect _ (n - 1)]
  refine congrArg₂ (· + ·) (sum_congr rfl fun a ha => ?_) (sum_congr rfl fun a ha => ?_) <;>
    rw [mem_range] at ha
  · rw [show n - (n - 1 - a) = a + 1 by omega, show n - (n - 1 - a + 1) = a by omega,
      show n - 1 - (n - 1 - a) = a by omega]
    simp only [wedge]
    ring
  · rw [show n - (n - 1 - 1 - a + 1) = a + 1 by omega,
      show n - 1 - (n - 1 - 1 - a) = a + 1 by omega,
      show n - 1 - (n - 1 - 1 - a + 1) = a by omega]
    simp only [wedge]
    ring

/-- The strips on the two sides of a row, one of them reversed, do not change under the mutations
of the row, which replace each value by the sum of two neighbours less it. -/
theorem strip_exchange {n : ℕ} (hn : n ≠ 0) (R P P' Q : ℕ → ℤ × ℤ)
    (h : ∀ a, a < n → P a + P' a = Q a + R a) (hlast : P n + P' n = Q (n - 1) + R (n + 1)) :
    strip (n + 1) R P - strip n P Q + (strip (n + 1) R P' - strip n P' Q) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp only [Nat.succ_eq_add_one, add_tsub_cancel_right] at *
  have hP' : ∀ a, a < k + 1 → P' a = Q a + R a - P a := fun a ha => by rw [← h a ha]; abel
  have hk : P' (k + 1) = Q k + R (k + 1 + 1) - P (k + 1) := eq_sub_of_add_eq' hlast
  simp only [strip, add_tsub_cancel_right, sum_range_succ]
  rw [hP' k (Nat.lt_succ_self k), hk]
  have hbulk : ∀ a ∈ range k,
      (wedge (R a) (R (a + 1)) + wedge (R (a + 1)) (P a) + wedge (P a) (R a)) +
          (wedge (P a) (P (a + 1)) + wedge (P (a + 1)) (R (a + 1)) + wedge (R (a + 1)) (P a)) -
        ((wedge (P a) (P (a + 1)) + wedge (P (a + 1)) (Q a) + wedge (Q a) (P a)) +
          (wedge (Q a) (Q (a + 1)) + wedge (Q (a + 1)) (P (a + 1)) + wedge (P (a + 1)) (Q a))) +
      ((wedge (R a) (R (a + 1)) + wedge (R (a + 1)) (P' a) + wedge (P' a) (R a)) +
          (wedge (P' a) (P' (a + 1)) + wedge (P' (a + 1)) (R (a + 1)) +
            wedge (R (a + 1)) (P' a)) -
        ((wedge (P' a) (P' (a + 1)) + wedge (P' (a + 1)) (Q a) + wedge (Q a) (P' a)) +
          (wedge (Q a) (Q (a + 1)) + wedge (Q (a + 1)) (P' (a + 1)) +
            wedge (P' (a + 1)) (Q a)))) = 0 := fun a ha => by
    rw [mem_range] at ha
    rw [hP' a (by omega), hP' (a + 1) (by omega)]
    simp only [wedge, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  have hsum := sum_eq_zero hbulk
  simp only [sum_add_distrib, sum_sub_distrib] at hsum
  simp only [sum_add_distrib]
  simp only [wedge, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hsum ⊢
  linear_combination hsum

/-- A strip only sees its two rows. -/
theorem strip_congr {n : ℕ} {P P' Q Q' : ℕ → ℤ × ℤ} (hP : ∀ a ≤ n, P a = P' a)
    (hQ : ∀ a < n, Q a = Q' a) : strip n P Q = strip n P' Q' := by
  refine congrArg₂ (· + ·) (sum_congr rfl fun a ha => ?_) (sum_congr rfl fun a ha => ?_) <;>
    rw [mem_range] at ha
  · rw [hP a ha.le, hP (a + 1) ha, hQ a ha]
  · rw [hQ a (by omega), hQ (a + 1) (by omega), hP (a + 1) (by omega)]

section Row

variable {G : Type*} [AddCommGroup G]

/-- Values on the points of the triangle that vanish at its corners. -/
structure IsCornerFree (m : ℕ) (φ : ℕ → ℕ → G) : Prop where
  zero_zero : φ 0 0 = 0
  zero_top : φ 0 m = 0
  right_zero : φ m 0 = 0

/-- The values along the row `p` at the height `t`: a point inside the triangle carries its own
value and the two ends of the row the sums of the values of two points on the edges. -/
def rowValue (m t : ℕ) (φ : ℕ → ℕ → G) (p a : ℕ) : G :=
  if p = 0 then φ a 0
  else if a = 0 then φ t (m - t) + φ 0 (p - t)
  else if a + p = m then φ (a + t) (p - t) + φ 0 (m - t)
  else φ a p

/-- The bottom row carries its own values. -/
theorem rowValue_base (m t : ℕ) (φ : ℕ → ℕ → G) (a : ℕ) : rowValue m t φ 0 a = φ a 0 :=
  if_pos rfl

/-- Inside the triangle a point carries its own value. -/
theorem rowValue_inner {m p a : ℕ} (t : ℕ) (φ : ℕ → ℕ → G) (ha : a ≠ 0)
    (hap : a + p ≠ m) : rowValue m t φ p a = φ a p := by
  simp only [rowValue, if_neg ha, if_neg hap]
  split_ifs with h
  · rw [h]
  · rfl

/-- The left end of a row. -/
theorem rowValue_left {m p t : ℕ} {φ : ℕ → ℕ → G} (hφ : IsCornerFree m φ) (ht : t ≤ p) :
    rowValue m t φ p 0 = φ t (m - t) + φ 0 (p - t) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [rowValue_base, Nat.le_zero.1 ht, hφ.zero_zero, hφ.zero_top]
  · simp [rowValue, hp.ne']

/-- The right end of a row. -/
theorem rowValue_right {m p t a : ℕ} {φ : ℕ → ℕ → G} (hφ : IsCornerFree m φ) (ht : t ≤ p)
    (ha : a ≠ 0) (hap : a + p = m) :
    rowValue m t φ p a = φ (a + t) (p - t) + φ 0 (m - t) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [rowValue_base, Nat.le_zero.1 ht, hφ.zero_top]
  · simp [rowValue, hp.ne', ha, hap]

/-- At height zero a row carries its own values. -/
theorem rowValue_zero {m : ℕ} {φ : ℕ → ℕ → G} (hφ : IsCornerFree m φ) (p a : ℕ) :
    rowValue m 0 φ p a = φ a p := by
  simp only [rowValue]
  split_ifs with h1 h2 h3
  · rw [h1]
  · simp [hφ.zero_top, h2]
  · simp [hφ.zero_top]
  · rfl

/-- The values of a row are additive. -/
theorem rowValue_add (m t : ℕ) (φ ψ : ℕ → ℕ → G) (p a : ℕ) :
    rowValue m t (fun a p => φ a p + ψ a p) p a = rowValue m t φ p a + rowValue m t ψ p a := by
  simp only [rowValue]
  split_ifs <;> abel

/-- The values of a row of pairs are the pairs of the values. -/
theorem rowValue_pair {m : ℕ} (t p a : ℕ) (u v : ℕ → ℕ → ℤ) :
    rowValue m t (fun a p => (u a p, v a p)) p a = (rowValue m t u p a, rowValue m t v p a) := by
  simp only [rowValue]
  split_ifs <;> rfl

/-- The values after pulling back by the mutations of the row `p` at the heights `ℓ`. -/
def mutateRow (m : ℕ) (ℓ : ℕ → ℕ) (p : ℕ) (φ : ℕ → ℕ → G) (a q : ℕ) : G :=
  if q = p ∧ a ≠ 0 ∧ a + p < m then
    rowValue m (ℓ (p + 1)) φ (p + 1) a + rowValue m (ℓ (p - 1)) φ (p - 1) a - φ a p
  else φ a q

/-- The mutations of a row leave the other points. -/
theorem mutateRow_of_edge {m : ℕ} (ℓ : ℕ → ℕ) (p : ℕ) (φ : ℕ → ℕ → G) {a q : ℕ}
    (h : a = 0 ∨ a + q = m ∨ q ≠ p) : mutateRow m ℓ p φ a q = φ a q :=
  if_neg (by omega)

/-- The mutations of a row keep the corners empty. -/
theorem IsCornerFree.mutateRow {m : ℕ} {φ : ℕ → ℕ → G} (hφ : IsCornerFree m φ) (ℓ : ℕ → ℕ)
    (p : ℕ) : IsCornerFree m (mutateRow m ℓ p φ) :=
  ⟨(mutateRow_of_edge ℓ p φ (.inl rfl)).trans hφ.zero_zero,
    (mutateRow_of_edge ℓ p φ (.inl rfl)).trans hφ.zero_top,
    (mutateRow_of_edge ℓ p φ (.inr (.inl (Nat.add_zero m)))).trans hφ.right_zero⟩

/-- The mutations of a row leave the values of the other rows. -/
theorem rowValue_mutateRow {m : ℕ} (ℓ : ℕ → ℕ) {p q : ℕ} (φ : ℕ → ℕ → G) (hp : p ≠ 0)
    (hq : q ≠ p) {t : ℕ} (a : ℕ) (ht : t ≤ q) (htm : t ≤ m) :
    rowValue m t (mutateRow m ℓ p φ) q a = rowValue m t φ q a := by
  simp only [rowValue]
  split_ifs with h1 h2 h3
  · exact mutateRow_of_edge ℓ p φ (.inr (.inr (Ne.symm hp)))
  · rw [mutateRow_of_edge ℓ p φ (.inr (.inl (by omega))),
      mutateRow_of_edge ℓ p φ (.inl rfl)]
  · rw [mutateRow_of_edge ℓ p φ (.inr (.inl (by omega))),
      mutateRow_of_edge ℓ p φ (.inl rfl)]
  · exact mutateRow_of_edge ℓ p φ (.inr (.inr hq))

end Row

/-- The heights in the stage `i` after `d` rows: the `j`-th row from the top, that is the row
`m - 1 - j`, has been mutated once in each stage from the `j`-th on before it and is mutated in
this stage among the first `d` if `i - d < j ≤ i`.  The top row is one above the row beneath. -/
def height (m i d q : ℕ) : ℕ :=
  if m ≤ q then m
  else if q + 1 = m then (if d < i then i else i + 1)
  else if i + q + 1 < m then 0
  else i + q + 1 - m + if i + q + 1 < m + d then 1 else 0

/-- The sign of the strip above the row `p`. -/
def stripSign (ℓ : ℕ → ℕ) (p : ℕ) : ℤ :=
  if ℓ (p + 1) = ℓ p then 1 else -1

/-- The part of the form at the height `t` of the top row that only sees the edges. -/
def topTerm (m t : ℕ) (φ : ℕ → ℕ → ℤ × ℤ) : ℤ :=
  wedge (φ t (m - t)) (φ (t + 1) (m - (t + 1))) -
      wedge (φ 0 (m - t)) (φ 0 (m - (t + 1))) +
    wedge (φ t (m - t)) (φ 0 (m - (t + 1))) -
      wedge (φ 0 (m - t)) (φ (t + 1) (m - (t + 1))) -
    2 * wedge (φ (t + 1) (m - (t + 1))) (φ 0 (m - (t + 1)))

/-- The form of the triangle: the sum of its strips. -/
def triangleForm (m : ℕ) (φ : ℕ → ℕ → ℤ × ℤ) : ℤ :=
  ∑ p ∈ range m, strip (m - p) (fun a => φ a p) fun a => φ a (p + 1)

/-- The form of the seed at the heights `ℓ`. -/
def stateForm (m : ℕ) (ℓ : ℕ → ℕ) (φ : ℕ → ℕ → ℤ × ℤ) : ℤ :=
  ∑ p ∈ range m,
      stripSign ℓ p * strip (m - p) (rowValue m (ℓ p) φ p) (rowValue m (ℓ (p + 1)) φ (p + 1)) +
    topTerm m (ℓ (m - 1)) φ

/-- The two strips at the top, after the height of the top row is raised by one. -/
theorem topStrip_raise {k t : ℕ} (ht : t ≤ k) {φ : ℕ → ℕ → ℤ × ℤ} (hφ : IsCornerFree (k + 2) φ) :
    strip 2 (rowValue (k + 2) t φ k) (rowValue (k + 2) t φ (k + 1)) -
        strip 1 (rowValue (k + 2) t φ (k + 1)) (rowValue (k + 2) (k + 2) φ (k + 2)) +
        topTerm (k + 2) t φ =
      -strip 2 (rowValue (k + 2) t φ k) (rowValue (k + 2) (t + 1) φ (k + 1)) -
        strip 1 (rowValue (k + 2) (t + 1) φ (k + 1)) (rowValue (k + 2) (k + 2) φ (k + 2)) +
        topTerm (k + 2) (t + 1) φ := by
  simp only [strip, sum_range_succ, sum_range_zero, zero_add, Nat.reduceSub, Nat.reduceAdd,
    tsub_self, topTerm, rowValue_left hφ ht,
    rowValue_left hφ (le_refl (k + 2)), rowValue_left hφ (Nat.le_succ_of_le ht),
    rowValue_left hφ (Nat.succ_le_succ ht), rowValue_right hφ ht two_ne_zero (Nat.add_comm 2 k),
    rowValue_right hφ (Nat.le_succ_of_le ht) one_ne_zero (show 1 + (k + 1) = k + 2 by omega),
    rowValue_right hφ (Nat.succ_le_succ ht) one_ne_zero (show 1 + (k + 1) = k + 2 by omega),
    hφ.right_zero, hφ.zero_zero, add_zero]
  simp only [show k + 2 - (t + 1) = k + 1 - t by omega, show k + 2 - (t + 1 + 1) = k - t by omega,
    show k + 1 - (t + 1) = k - t by omega, show 1 + t = t + 1 by omega,
    show 1 + (t + 1) = t + 1 + 1 by omega, show 2 + t = t + 1 + 1 by omega, wedge, Prod.fst_add,
    Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
  ring

/-- The start of the run has the form of the triangle. -/
theorem stateForm_start {m : ℕ} (hm : 2 ≤ m) {φ : ℕ → ℕ → ℤ × ℤ} (hφ : IsCornerFree m φ) :
    stateForm m (height m 1 0) φ = triangleForm m φ := by
  set ℓ := height m 1 0 with hℓ
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hlow : ∀ q ≤ k, ℓ q = 0 := fun q hq => by simp only [hℓ, height]; split_ifs <;> omega
  have htop : ℓ (k + 1) = 1 := by simp only [hℓ, height]; split_ifs <;> omega
  have hcorner : ℓ (k + 2) = k + 2 := by simp only [hℓ, height]; split_ifs <;> omega
  have hb : ∀ p ∈ range k,
      stripSign ℓ p * strip (k + 2 - p) (rowValue (k + 2) (ℓ p) φ p)
        (rowValue (k + 2) (ℓ (p + 1)) φ (p + 1)) =
      strip (k + 2 - p) (fun a => φ a p) fun a => φ a (p + 1) := fun p hp => by
    rw [mem_range] at hp
    rw [stripSign, hlow p hp.le, hlow (p + 1) hp, if_pos rfl, one_mul]
    exact strip_congr (fun a _ => rowValue_zero hφ p a) fun a _ => rowValue_zero hφ (p + 1) a
  have h := topStrip_raise (Nat.zero_le k) hφ
  rw [stateForm, triangleForm, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_congr rfl hb, show k + 2 - 1 = k + 1 from rfl, stripSign, stripSign, hlow k le_rfl, htop,
    hcorner]
  simp only [show k + 2 - k = 2 by omega, show k + 2 - (k + 1) = 1 by omega,
    if_neg (show (1 : ℕ) ≠ 0 by omega), if_neg (show k + 2 ≠ 1 by omega), zero_add] at h ⊢
  rw [show (fun a => φ a k) = rowValue (k + 2) 0 φ k from
      funext fun a => (rowValue_zero hφ k a).symm,
    show (fun a => φ a (k + 1)) = rowValue (k + 2) 0 φ (k + 1) from
      funext fun a => (rowValue_zero hφ (k + 1) a).symm]
  simp only [strip, sum_range_succ, sum_range_zero, zero_add, tsub_self, topTerm,
    rowValue_zero hφ, rowValue_left hφ (le_refl (k + 2)), hφ.right_zero, hφ.zero_zero,
    hφ.zero_top, tsub_zero, add_zero, show k + 2 - 1 = k + 1 from rfl, zero_add,
    Nat.reduceAdd] at h ⊢
  simp only [wedge, Prod.fst_zero, Prod.snd_zero] at h ⊢
  linear_combination -h

/-- The mutations of a row that is a local minimum of the heights carry one form to the next; the
top row follows the row beneath it. -/
theorem stateForm_mutateRow {m s i : ℕ} (hm : i + 3 ≤ m) (hs : s ≤ i) {ℓ ℓ' : ℕ → ℕ}
    (hle : ∀ q ≤ m, ℓ q ≤ q) (htopm : ℓ m = m) (h0 : ℓ i = s) (h1 : ℓ (i + 1) = s)
    (h2 : ℓ (i + 1 + 1) = s + 1) (h1' : ℓ' (i + 1) = s + 1)
    (hne : ∀ q ≤ m, q ≠ i + 1 → ¬(i + 3 = m ∧ q = i + 1 + 1) → ℓ' q = ℓ q)
    (hnext : i + 3 = m → ℓ' (i + 1 + 1) = s + 1 + 1) {φ : ℕ → ℕ → ℤ × ℤ}
    (hφ : IsCornerFree m φ) :
    stateForm m ℓ' φ = stateForm m ℓ (mutateRow m ℓ (i + 1) φ) := by
  set ψ := mutateRow m ℓ (i + 1) φ with hψ
  have hψc : IsCornerFree m ψ := hφ.mutateRow ℓ _
  have h0' : ℓ' i = s := (hne i (by omega) (by omega) (by omega)).trans h0
  have hψ' : ∀ q ≤ m, q ≠ i + 1 → rowValue m (ℓ q) ψ q = rowValue m (ℓ q) φ q :=
    fun q hq hqp => funext fun a =>
      rowValue_mutateRow ℓ φ (by omega) hqp a (hle q hq) ((hle q hq).trans hq)
  set R := rowValue m s φ i with hR
  set Q := rowValue m (s + 1) φ (i + 1 + 1) with hQ
  set P := rowValue m s ψ (i + 1) with hP
  set P' := rowValue m (s + 1) φ (i + 1) with hP'
  have hex : ∀ a, a < m - (i + 1) → P a + P' a = Q a + R a := fun a ha => by
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · rw [hP, hP', hQ, hR, rowValue_left hψc (by omega), rowValue_left hφ (by omega),
        rowValue_left hφ (by omega), rowValue_left hφ (by omega), hψ,
        mutateRow_of_edge ℓ _ φ (.inr (.inl (by omega))), mutateRow_of_edge ℓ _ φ (.inl rfl),
        show i + 1 + 1 - (s + 1) = i + 1 - s by omega, show i + 1 - (s + 1) = i - s by omega]
      abel
    · rw [hP, hP', rowValue_inner s _ ha0.ne' (by omega),
        rowValue_inner _ φ ha0.ne' (by omega), hψ, mutateRow,
        if_pos ⟨rfl, ha0.ne', by omega⟩, h2, add_tsub_cancel_right, h0, hQ, hR]
      abel
  have hlast : P (m - (i + 1)) + P' (m - (i + 1)) =
      Q (m - (i + 1) - 1) + R (m - (i + 1) + 1) := by
    rw [hP, hP', hQ, hR, rowValue_right hψc (by omega) (by omega) (by omega),
      rowValue_right hφ (by omega) (by omega) (by omega),
      rowValue_right hφ (by omega) (by omega) (by omega),
      rowValue_right hφ (by omega) (by omega) (by omega), hψ,
      mutateRow_of_edge ℓ _ φ (.inr (.inl (by omega))), mutateRow_of_edge ℓ _ φ (.inl rfl),
      show m - (i + 1) - 1 + (s + 1) = m - (i + 1) + s by omega,
      show i + 1 + 1 - (s + 1) = i + 1 - s by omega,
      show m - (i + 1) + 1 + s = m - (i + 1) + (s + 1) by omega,
      show i + 1 - (s + 1) = i - s by omega]
    abel
  have hkey := strip_exchange (by omega : m - (i + 1) ≠ 0) R P P' Q hex hlast
  rw [show m - (i + 1) + 1 = m - i by omega] at hkey
  have hRψ : rowValue m s ψ i = R := by
    have e := hψ' i (by omega) (by omega)
    rwa [h0] at e
  have hQψ : rowValue m (s + 1) ψ (i + 1 + 1) = Q := by
    have e := hψ' (i + 1 + 1) (by omega) (by omega)
    rwa [h2] at e
  have htopψ : ∀ t ≤ m, topTerm m t ψ = topTerm m t φ := fun t ht => by
    simp only [topTerm, hψ]
    rw [mutateRow_of_edge ℓ _ φ (a := t) (.inr (.inl (by omega))),
      mutateRow_of_edge ℓ _ φ (a := 0) (.inl rfl),
      mutateRow_of_edge ℓ _ φ (a := 0) (.inl rfl)]
    by_cases h : t + 1 ≤ m
    · rw [mutateRow_of_edge ℓ _ φ (a := t + 1) (.inr (.inl (by omega)))]
    · rw [mutateRow_of_edge ℓ _ φ (a := t + 1) (.inr (.inr (by omega)))]
  by_cases htop : i + 3 < m
  · rw [stateForm, stateForm, htopψ _ ((hle _ (Nat.sub_le m 1)).trans (Nat.sub_le m 1)),
      hne (m - 1) (by omega) (by omega) (by omega), add_left_inj,
      ← sub_eq_zero, ← sum_sub_distrib,
      sum_eq_add_of_mem i (i + 1) (mem_range.2 (by omega)) (mem_range.2 (by omega)) (by omega)
        fun q hq hqne => by
          rw [mem_range] at hq
          rw [stripSign, stripSign, hne q hq.le (by omega) (by omega),
            hne (q + 1) hq (by omega) (by omega),
            hψ' q hq.le (by omega), hψ' (q + 1) hq (by omega), sub_self],
      stripSign, stripSign, stripSign, stripSign, h0, h1, h2, h0', h1',
      hne (i + 1 + 1) (by omega) (by omega) (by omega), h2,
      hRψ, hQψ, ← hR, ← hP, ← hP', ← hQ]
    simp only [↓reduceIte, if_neg (show s + 1 ≠ s by omega), neg_one_mul, one_mul]
    linear_combination -hkey
  · obtain rfl : m = i + 3 := by omega
    have h3 : ℓ (i + 3) = i + 3 := htopm
    have h2' : ℓ' (i + 1 + 1) = s + 1 + 1 := hnext rfl
    have h3' : ℓ' (i + 3) = i + 3 := (hne _ le_rfl (by omega) (by omega)).trans h3
    have hraise := topStrip_raise (show s + 1 ≤ i + 1 by omega) hφ
    have hlow : ∀ q ∈ range i,
        stripSign ℓ' q * strip (i + 3 - q) (rowValue (i + 3) (ℓ' q) φ q)
            (rowValue (i + 3) (ℓ' (q + 1)) φ (q + 1)) =
          stripSign ℓ q * strip (i + 3 - q) (rowValue (i + 3) (ℓ q) ψ q)
            (rowValue (i + 3) (ℓ (q + 1)) ψ (q + 1)) := fun q hq => by
      rw [mem_range] at hq
      rw [stripSign, stripSign, hne q (by omega) (by omega) (by omega),
        hne (q + 1) (by omega) (by omega) (by omega), hψ' q (by omega) (by omega),
        hψ' (q + 1) (by omega) (by omega)]
    rw [stateForm, stateForm, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_succ, sum_congr rfl hlow,
      htopψ _ ((hle _ (Nat.sub_le _ 1)).trans (Nat.sub_le _ 1)),
      show i + 3 - 1 = i + 1 + 1 from rfl, show i + 2 = i + 1 + 1 from rfl,
      show i + 1 + 1 + 1 = i + 3 from rfl]
    simp only [stripSign, h0, h1, h2, h0', h1', h2', h3, h3', ↓reduceIte,
      if_neg (show s + 1 ≠ s by omega), if_neg (show s + 1 + 1 ≠ s + 1 by omega),
      if_neg (show i + 3 ≠ s + 1 by omega), if_neg (show i + 3 ≠ s + 1 + 1 by omega),
      show i + 3 - i = 3 by omega, show i + 3 - (i + 1) = 2 by omega,
      show i + 3 - (i + 1 + 1) = 1 by omega] at hkey ⊢
    have hCψ : rowValue (i + 3) (i + 3) ψ (i + 3) = rowValue (i + 3) (i + 3) φ (i + 3) := by
      have e := hψ' (i + 3) le_rfl (by omega)
      rwa [h3] at e
    rw [hRψ, hQψ, hCψ, ← hR, ← hP, ← hP']
    simp only [show i + 3 = i + 1 + 2 from rfl] at hraise hkey ⊢
    rw [← hP', ← hQ] at hraise
    linear_combination -hkey - hraise

/-- The end of the run is the form of the triangle with its edges reversed and its inside
reflected. -/
theorem stateForm_final {m : ℕ} (hm : 2 ≤ m) {φ φ' : ℕ → ℕ → ℤ × ℤ} (hφ : IsCornerFree m φ)
    (h0 : ∀ a, a ≤ m → φ' a 0 = φ (m - a) 0) (hleft : ∀ p, p ≤ m → φ' 0 p = φ 0 (m - p))
    (hright : ∀ a, a ≤ m → φ' a (m - a) = φ (m - a) a)
    (hinner : ∀ a p, a ≠ 0 → p ≠ 0 → a + p < m → φ' a p = φ (m - p - a) p) :
    stateForm m (height m (m - 1) 0) φ = triangleForm m φ' := by
  set ℓ := height m (m - 1) 0 with hℓ
  have hid : ∀ q ≤ m, ℓ q = q := fun q hq => by simp only [hℓ, height]; split_ifs <;> omega
  have hrow : ∀ p ≤ m, ∀ a ≤ m - p, rowValue m p φ p a = φ' (m - p - a) p := fun p hp a ha => by
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · have e := hright (m - p) (by omega)
      rw [show m - (m - p) = p by omega] at e
      rw [rowValue_left hφ le_rfl, tsub_self, hφ.zero_zero, add_zero, tsub_zero, e]
    · rcases eq_or_ne (a + p) m with h | h
      · rw [rowValue_right hφ le_rfl ha0.ne' h, h, tsub_self, hφ.right_zero, zero_add,
          show m - p - a = 0 by omega, hleft p hp]
      · rw [rowValue_inner _ φ ha0.ne' h]
        rcases Nat.eq_zero_or_pos p with rfl | hp0
        · rw [h0 _ (by omega), show m - (m - 0 - a) = a by omega]
        · rw [hinner _ _ (by omega) (by omega) (by omega),
            show m - p - (m - p - a) = a by omega]
  have htop : topTerm m (m - 1) φ = 0 := by
    simp [topTerm, show m - 1 + 1 = m by omega, hφ.right_zero, hφ.zero_zero, wedge]
  rw [stateForm, hid _ (Nat.sub_le m 1), htop, add_zero, triangleForm]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_range] at hp
  rw [stripSign, hid p hp.le, hid (p + 1) hp, if_neg (Nat.succ_ne_self p), neg_one_mul,
    ← strip_reflect]
  refine strip_congr (fun a ha => ?_) fun a ha => ?_
  · rw [hrow p hp.le _ (by omega), show m - p - (m - p - a) = a by omega]
  · rw [hrow (p + 1) hp _ (by omega), show m - (p + 1) - (m - p - 1 - a) = a by omega]

/-- The last row of a stage leaves the heights at the beginning of the next stage. -/
theorem height_stage (m i : ℕ) : height m i i = height m (i + 1) 0 := by
  funext q
  simp only [height]
  split_ifs <;> omega

/-- The row mutated after `d` rows of the stage `i` is a local minimum of the heights, at the
height `d`. -/
theorem height_row {m i d r : ℕ} (hd : d < i) (hr : r + 2 + i = m + d) (hi : i + 2 ≤ m) :
    height m i d r = d ∧ height m i d (r + 1) = d ∧ height m i d (r + 1 + 1) = d + 1 ∧
      height m i (d + 1) (r + 1) = d + 1 ∧
      (∀ q ≤ m, height m i d q ≤ q) ∧ height m i d m = m ∧
      (∀ q ≤ m, q ≠ r + 1 → ¬(r + 3 = m ∧ q = r + 1 + 1) →
        height m i (d + 1) q = height m i d q) ∧
      (r + 3 = m → height m i (d + 1) (r + 1 + 1) = d + 1 + 1) := by
  simp only [height]
  refine ⟨?_, ?_, ?_, ?_, fun q hq => ?_, ?_, fun q _ _ _ => ?_, fun _ => ?_⟩ <;>
    split_ifs <;> omega

end GarsideBaxter.DonaldsonThomas.Involution
