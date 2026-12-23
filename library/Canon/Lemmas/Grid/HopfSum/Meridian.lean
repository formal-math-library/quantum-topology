/-
Lemmas only: a grid diagram with a meridian around one mark and its Alexander functions.
-/
import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.Grid.GradingCut
import Canon.Lemmas.Grid.GradingRect
import Canon.Lemmas.Grid.AlexanderIntegral
import Canon.Lemmas.Grid.StabilizationInsert

/-!
# A meridian around one mark

Widen the column `c` of a grid diagram `G` and the row of its `O` into three lines each, the old
marks taking the middle ones.  The two outer lines in each direction then carry the four corners
of a square around that `O`, the link drawn there being a meridian of its component
(`Grid.Diagram.IsMeridianSum`).  The Alexander functions of the old components change, on a state
through one of the two diagonal pairs of lattice points inside the square, by plus or minus one
half for the component encircled and not at all for the others
(`Grid.Diagram.IsMeridianSum.alexander_of_pair`); that of the meridian is at most one half
(`Grid.Diagram.IsMeridianSum.alexander_new_le`).  Every mark `O` can be so surrounded
(`Grid.Diagram.exists_isMeridianSum`).
-/

open Finset

namespace Grid

variable {n : ℕ}

/-- The first of the three lines into which the line `j` is widened. -/
def loLine (j : Fin n) : Fin (n + 2) := j.castSucc.castSucc

/-- The middle one of the three lines into which the line `j` is widened. -/
def midLine (j : Fin n) : Fin (n + 2) := j.succ.castSucc

/-- The last of the three lines into which the line `j` is widened. -/
def hiLine (j : Fin n) : Fin (n + 2) := j.succ.succ

/-- The line `i` after the line `j` has been widened, `j` itself becoming the middle one. -/
def oldLine (j i : Fin n) : Fin (n + 2) :=
  if i < j then loLine i else if i = j then midLine i else hiLine i

/-- The circle `i` after two circles have been inserted after the circle `j`. -/
def oldCircle (j i : Fin n) : Fin (n + 2) :=
  if i ≤ j then loLine i else hiLine i

/-- The values of the three lines. -/
theorem val_lines (j : Fin n) :
    (loLine j : ℕ) = j ∧ (midLine j : ℕ) = j + 1 ∧ (hiLine j : ℕ) = j + 2 := by
  simp [loLine, midLine, hiLine]

/-- The value of an old line. -/
theorem val_oldLine (j i : Fin n) :
    ((oldLine j i : ℕ) = i ∧ (i : ℕ) < j) ∨ ((oldLine j i : ℕ) = i + 1 ∧ (i : ℕ) = j) ∨
      ((oldLine j i : ℕ) = i + 2 ∧ (j : ℕ) < i) := by
  have h := val_lines i
  unfold oldLine
  simp only [Fin.lt_def, Fin.ext_iff]
  split_ifs <;> omega

/-- The value of an old circle. -/
theorem val_oldCircle (j i : Fin n) :
    ((oldCircle j i : ℕ) = i ∧ (i : ℕ) ≤ j) ∨ ((oldCircle j i : ℕ) = i + 2 ∧ (j : ℕ) < i) := by
  have h := val_lines i
  unfold oldCircle
  simp only [Fin.le_def]
  split_ifs <;> omega

/-- The line itself becomes the middle one. -/
theorem oldLine_self (j : Fin n) : oldLine j j = midLine j := by
  rw [oldLine, if_neg (lt_irrefl j), if_pos rfl]

/-- Old lines stay distinct. -/
theorem oldLine_injective (j : Fin n) : Function.Injective (oldLine j) := by
  intro a b h
  have := val_oldLine j a
  have := val_oldLine j b
  rw [h] at *
  exact Fin.ext (by omega)

/-- An old line is neither of the new ones. -/
theorem oldLine_ne (j i : Fin n) : oldLine j i ≠ loLine j ∧ oldLine j i ≠ hiLine j := by
  have := val_oldLine j i
  have := val_lines j
  simp only [ne_eq, Fin.ext_iff]
  omega

/-- Every line is a new one or an old one. -/
theorem eq_newLine_or_exists_oldLine (j : Fin n) (l : Fin (n + 2)) :
    (l = loLine j ∨ l = hiLine j) ∨ ∃ i, l = oldLine j i := by
  have := j.isLt
  have := l.isLt
  have hj := val_lines j
  by_cases h1 : (l : ℕ) < j
  · refine .inr ⟨⟨l, by omega⟩, Fin.ext ?_⟩
    have := val_oldLine j ⟨l, by omega⟩
    simp only at this
    omega
  by_cases h2 : (l : ℕ) = j + 1
  · exact .inr ⟨j, Fin.ext (by rw [oldLine_self]; omega)⟩
  by_cases h3 : (j : ℕ) + 2 < l
  · refine .inr ⟨⟨l - 2, by omega⟩, Fin.ext ?_⟩
    have := val_oldLine j ⟨l - 2, by omega⟩
    simp only at this
    omega
  · exact .inl (by simp only [Fin.ext_iff]; omega)

/-- A sum over the lines. -/
theorem sum_oldLine {M : Type*} [AddCommMonoid M] (j : Fin n) (f : Fin (n + 2) → M) :
    ∑ l, f l = f (loLine j) + f (hiLine j) + ∑ i, f (oldLine j i) := by
  have hne : loLine j ≠ hiLine j := by
    have := val_lines j
    simp only [ne_eq, Fin.ext_iff]
    omega
  have hu : (univ : Finset (Fin (n + 2))) =
      {loLine j, hiLine j} ∪ univ.image (oldLine j) := by
    refine (eq_univ_of_forall fun l => ?_).symm
    rcases eq_newLine_or_exists_oldLine j l with (rfl | rfl) | ⟨i, rfl⟩ <;> simp
  rw [hu, sum_union, sum_pair hne, sum_image (oldLine_injective j).injOn]
  rw [disjoint_left]
  simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and, not_exists]
  rintro l (rfl | rfl) i
  exacts [(oldLine_ne j i).1, (oldLine_ne j i).2]

/-- A sum over the circles. -/
theorem sum_oldCircle {M : Type*} [AddCommMonoid M] (j : Fin n) (f : Fin (n + 2) → M) :
    ∑ l, f l = f (midLine j) + f (hiLine j) + ∑ i, f (oldCircle j i) := by
  have h1 : ∀ i, oldCircle j i = (j.succ.succ).succAbove (j.succ.succAbove i) := fun i => by
    have := val_oldCircle j i
    refine Fin.ext ?_
    unfold Fin.succAbove
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  have h2 : (j.succ.succ).succAbove j.succ = midLine j := by
    refine Fin.ext ?_
    have := val_lines j
    unfold Fin.succAbove
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  rw [Fin.sum_univ_succAbove _ j.succ.succ, Fin.sum_univ_succAbove _ j.succ, h2]
  simp only [← h1, hiLine]
  abel

/-- The crossed difference of the products of two nested conditions. -/
theorem ite_cross_difference {A₁ A₂ B₁ B₂ : Prop} [Decidable A₁] [Decidable A₂] [Decidable B₁]
    [Decidable B₂] (hA : A₁ → A₂) (hB : B₁ → B₂) :
    ((if A₁ ∧ B₂ then 1 else 0) + (if A₂ ∧ B₁ then 1 else 0) - (if A₁ ∧ B₁ then 1 else 0) -
        if A₂ ∧ B₂ then 1 else 0 : ℤ) = -if (A₂ ∧ ¬A₁) ∧ B₂ ∧ ¬B₁ then 1 else 0 := by
  by_cases a₁ : A₁ <;> by_cases a₂ : A₂ <;> by_cases b₁ : B₁ <;> by_cases b₂ : B₂ <;>
    simp_all

/-- An old line against the new lines and circles. -/
theorem oldLine_compare (c j : Fin n) :
    (midLine c ≤ oldLine c j ↔ c ≤ j) ∧ (oldLine c j < midLine c ↔ j < c) ∧
      (hiLine c ≤ oldLine c j ↔ c < j) ∧ (oldLine c j < hiLine c ↔ j ≤ c) ∧
      (loLine c < oldLine c j ↔ c ≤ j) ∧ (oldLine c j < loLine c ↔ j < c) ∧
      (hiLine c < oldLine c j ↔ c < j) := by
  have := val_lines c
  have := val_oldLine c j
  simp only [Fin.le_def, Fin.lt_def]
  omega

/-- A count of a point against a pair of inner points, less the four corners. -/
theorem pair_count_eq (c r j t : Fin n) :
    2 * ((((if c ≤ j ∧ r ≤ t then 1 else 0) : ℤ) + if j < c ∧ t < r then 1 else 0) +
        ((if c < j ∧ r < t then 1 else 0) + if j ≤ c ∧ t ≤ r then 1 else 0)) -
      (((if c ≤ j ∧ r ≤ t then 1 else 0) + if j < c ∧ t < r then 1 else 0) +
        ((if c < j ∧ r < t then 1 else 0) + if j ≤ c ∧ t ≤ r then 1 else 0)) -
      (((if c ≤ j ∧ r < t then 1 else 0) + if j < c ∧ t ≤ r then 1 else 0) +
        ((if c < j ∧ r ≤ t then 1 else 0) + if j ≤ c ∧ t < r then 1 else 0)) =
      if j = c ∧ t = r then 2 else 0 := by
  rcases lt_trichotomy j c with h | h | h <;> rcases lt_trichotomy t r with h' | h' | h' <;>
    simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at h h' ⊢ <;>
    simp (disch := omega) only [if_pos, if_neg] <;> norm_num

/-- The crossed difference of the counts of a point against the corners of a square. -/
theorem corner_count_eq {N : ℕ} {a₁ a₂ b₁ b₂ : Fin N} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (i u : Fin N) :
    (((if i < a₁ ∧ u < b₂ then 1 else 0) : ℤ) + if a₁ < i ∧ b₂ < u then 1 else 0) +
        ((if i < a₂ ∧ u < b₁ then 1 else 0) + if a₂ < i ∧ b₁ < u then 1 else 0) -
        ((if i < a₁ ∧ u < b₁ then 1 else 0) + if a₁ < i ∧ b₁ < u then 1 else 0) -
        ((if i < a₂ ∧ u < b₂ then 1 else 0) + if a₂ < i ∧ b₂ < u then 1 else 0) =
      -((if (i < a₂ ∧ a₁ ≤ i) ∧ u < b₂ ∧ b₁ ≤ u then 1 else 0) +
        if (a₁ < i ∧ i ≤ a₂) ∧ b₁ < u ∧ u ≤ b₂ then 1 else 0) := by
  have e₁ := ite_cross_difference (A₁ := i < a₁) (A₂ := i < a₂) (B₁ := u < b₁) (B₂ := u < b₂)
    (fun h => h.trans_le ha) (fun h => h.trans_le hb)
  have e₂ := ite_cross_difference (A₁ := a₂ < i) (A₂ := a₁ < i) (B₁ := b₂ < u) (B₂ := b₁ < u)
    (fun h => ha.trans_lt h) (fun h => hb.trans_lt h)
  simp only [not_lt] at e₁ e₂
  linarith

/-- The symmetrised count of the point in the middle of the square `(j, t)` against a state. -/
def stateCount (x : Equiv.Perm (Fin n)) (j t : Fin n) : ℤ :=
  ∑ i, ((if i ≤ j ∧ x i ≤ t then 1 else 0) + if j < i ∧ t < x i then 1 else 0)

/-- The symmetrised count of the point in the middle of the square `(j, t)` against the marks of a
placement. -/
def markCount (σ : Equiv.Perm (Fin n)) (j t : Fin n) : ℤ :=
  ∑ i, ((if i < j ∧ σ i < t then 1 else 0) + if j < i ∧ t < σ i then 1 else 0)

/-- Twice the count of a point against a state less those against the two kinds of marks. -/
def markPairTerm (O X x : Equiv.Perm (Fin n)) (j t : Fin n) : ℤ :=
  2 * stateCount x j t - markCount X j t - markCount O j t

/-- Four times the Alexander function through the terms of the marks of the component. -/
theorem alexanderNum_eq_sum_markPairTerm (O X x : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    alexanderNum O X x s =
      ∑ j ∈ s, (markPairTerm O X x j (X j) - markPairTerm O X x j (O j)) - 2 * ((s.card : ℤ) - 1) := by
  have hs : ∀ σ : Equiv.Perm (Fin n), symPairCount (statePointsB x) (markPoints σ s) =
      ∑ j ∈ s, ∑ i, (((if i ≤ j ∧ x i ≤ σ j then 1 else 0) : ℤ) +
        if j < i ∧ σ j < x i then 1 else 0) := fun σ => by
    rw [symPairCount, pairCount_statePoints_markPoints, pairCount_markPoints_statePoints,
      sum_comm, ← sum_add_distrib]
    simp only [sum_add_distrib]
  have hm : ∀ σ τ : Equiv.Perm (Fin n),
      symPairCount (markPoints σ univ) (markPoints τ s) =
        ∑ j ∈ s, ∑ i, (((if i < j ∧ σ i < τ j then 1 else 0) : ℤ) +
          if j < i ∧ τ j < σ i then 1 else 0) := fun σ τ => by
    rw [symPairCount, pairCount_markPoints_markPoints, pairCount_markPoints_markPoints,
      sum_comm, ← sum_add_distrib]
    simp only [sum_add_distrib]
  unfold alexanderNum
  rw [hs, hs, hm, hm, hm, hm]
  simp only [markPairTerm, stateCount, markCount, sum_sub_distrib, ← mul_sum]
  ring

/-- The signed count of the four corners against the marks of a placement. -/
theorem markCount_corners (c r : Fin n) {σ' : Equiv.Perm (Fin (n + 2))} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, σ' (oldLine c i) = oldLine r (σ i)) :
    markCount σ' (loLine c) (hiLine r) + markCount σ' (hiLine c) (loLine r) -
        markCount σ' (loLine c) (loLine r) - markCount σ' (hiLine c) (hiLine r) =
      -((if σ' (loLine c) = loLine r then 1 else 0) +
        (if σ' (hiLine c) = hiLine r then 1 else 0) + if σ c = r then 2 else 0) := by
  have vc := val_lines c
  have vr := val_lines r
  have hc : loLine c ≤ hiLine c := Fin.le_def.2 (by omega)
  have hr : loLine r ≤ hiLine r := Fin.le_def.2 (by omega)
  have hold : ∀ i, ((((oldLine c i < hiLine c ∧ loLine c ≤ oldLine c i) ∧
        σ' (oldLine c i) < hiLine r ∧ loLine r ≤ σ' (oldLine c i)) ↔ (i = c ∧ σ c = r))) ∧
      (((loLine c < oldLine c i ∧ oldLine c i ≤ hiLine c) ∧
        loLine r < σ' (oldLine c i) ∧ σ' (oldLine c i) ≤ hiLine r) ↔ (i = c ∧ σ c = r)) := by
    intro i
    have := val_oldLine c i
    have := val_oldLine r (σ i)
    have e : i = c ∧ σ c = r ↔ (i : ℕ) = c ∧ (σ i : ℕ) = r :=
      ⟨fun ⟨e, e'⟩ => by subst e; exact ⟨rfl, congrArg Fin.val e'⟩,
        fun ⟨e, e'⟩ => by obtain rfl := Fin.ext e; exact ⟨rfl, Fin.ext e'⟩⟩
    simp only [hσ, e, Fin.lt_def, Fin.le_def]
    omega
  have hnew : ∀ l, (l = loLine c ∨ l = hiLine c) → σ' l = loLine r ∨ σ' l = hiLine r :=
    fun l hl => (eq_newLine_or_exists_oldLine r (σ' l)).resolve_right fun ⟨t, ht⟩ => by
      obtain rfl : l = oldLine c (σ.symm t) :=
        σ'.injective (by rw [hσ, Equiv.apply_symm_apply, ht])
      exact hl.elim (oldLine_ne c _).1 (oldLine_ne c _).2
  unfold markCount
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib,
    sum_congr rfl fun i _ => corner_count_eq hc hr i (σ' i), sum_oldLine c]
  simp only [hold]
  have hsum : ∑ i, -((if i = c ∧ σ c = r then 1 else 0) + if i = c ∧ σ c = r then 1 else 0) =
      -(if σ c = r then (2 : ℤ) else 0) := by
    split_ifs with h <;> simp [h, sum_add_distrib]
  rw [hsum]
  have nc : ¬ hiLine c ≤ loLine c ∧ ¬ hiLine r ≤ loLine r := by
    simp only [Fin.le_def]
    omega
  have nr : loLine r ≠ hiLine r := fun e => nc.2 e.ge
  rcases hnew _ (.inl rfl) with u | u <;> rcases hnew _ (.inr rfl) with u' | u' <;> rw [u, u'] <;>
    simp [hc, hr, nc.1, nc.2, nr, nr.symm, lt_iff_not_ge] <;> ring

/-- The signed count of the four corners against a state. -/
theorem stateCount_corners (c r : Fin n) (y : Equiv.Perm (Fin (n + 2))) :
    -4 ≤ stateCount y (loLine c) (hiLine r) + stateCount y (hiLine c) (loLine r) -
        stateCount y (loLine c) (loLine r) - stateCount y (hiLine c) (hiLine r) ∧
      stateCount y (loLine c) (hiLine r) + stateCount y (hiLine c) (loLine r) -
        stateCount y (loLine c) (loLine r) - stateCount y (hiLine c) (hiLine r) ≤ 0 := by
  have vc := val_lines c
  have vr := val_lines r
  have hc : loLine c ≤ hiLine c := Fin.le_def.2 (by omega)
  have hr : loLine r ≤ hiLine r := Fin.le_def.2 (by omega)
  have hcol : ∀ i, ((i ≤ hiLine c ∧ ¬ i ≤ loLine c) ↔ (i = midLine c ∨ i = hiLine c)) ∧
      ((loLine c < i ∧ ¬ hiLine c < i) ↔ (i = midLine c ∨ i = hiLine c)) := fun i => by
    simp only [Fin.le_def, Fin.lt_def, Fin.ext_iff]
    omega
  have hind : ∀ (P Q : Prop) [Decidable P] [Decidable Q], 0 ≤ (if P ∧ Q then 1 else 0 : ℤ) ∧
      (if P ∧ Q then 1 else 0 : ℤ) ≤ if P then 1 else 0 := by
    intro P Q _ _
    by_cases P <;> by_cases Q <;> simp [*]
  have hpt : ∀ i, -(2 * if i = midLine c ∨ i = hiLine c then 1 else 0 : ℤ) ≤
      ((if i ≤ loLine c ∧ y i ≤ hiLine r then 1 else 0) +
          if loLine c < i ∧ hiLine r < y i then 1 else 0) +
        ((if i ≤ hiLine c ∧ y i ≤ loLine r then 1 else 0) +
          if hiLine c < i ∧ loLine r < y i then 1 else 0) -
        ((if i ≤ loLine c ∧ y i ≤ loLine r then 1 else 0) +
          if loLine c < i ∧ loLine r < y i then 1 else 0) -
        ((if i ≤ hiLine c ∧ y i ≤ hiLine r then 1 else 0) +
          if hiLine c < i ∧ hiLine r < y i then 1 else 0) ∧
      ((if i ≤ loLine c ∧ y i ≤ hiLine r then 1 else 0) +
          if loLine c < i ∧ hiLine r < y i then 1 else 0) +
        ((if i ≤ hiLine c ∧ y i ≤ loLine r then 1 else 0) +
          if hiLine c < i ∧ loLine r < y i then 1 else 0) -
        ((if i ≤ loLine c ∧ y i ≤ loLine r then 1 else 0) +
          if loLine c < i ∧ loLine r < y i then 1 else 0) -
        ((if i ≤ hiLine c ∧ y i ≤ hiLine r then 1 else 0) +
          if hiLine c < i ∧ hiLine r < y i then 1 else 0) ≤ (0 : ℤ) := fun i => by
    have e₁ := ite_cross_difference (A₁ := i ≤ loLine c) (A₂ := i ≤ hiLine c)
      (B₁ := y i ≤ loLine r) (B₂ := y i ≤ hiLine r) (fun h => h.trans hc) (fun h => h.trans hr)
    have e₂ := ite_cross_difference (A₁ := hiLine c < i) (A₂ := loLine c < i)
      (B₁ := hiLine r < y i) (B₂ := loLine r < y i)
      (fun h => hc.trans_lt h) (fun h => hr.trans_lt h)
    simp only [(hcol i).1] at e₁
    simp only [(hcol i).2] at e₂
    have b₁ := hind (i = midLine c ∨ i = hiLine c) (y i ≤ hiLine r ∧ ¬ y i ≤ loLine r)
    have b₂ := hind (i = midLine c ∨ i = hiLine c) (loLine r < y i ∧ ¬ hiLine r < y i)
    exact ⟨by linarith [b₁.2, b₂.2], by linarith [b₁.1, b₂.1]⟩
  have hcount : ∑ i, (if i = midLine c ∨ i = hiLine c then 1 else 0 : ℤ) = 2 := by
    have hne : midLine c ≠ hiLine c := by
      simp only [ne_eq, Fin.ext_iff]
      omega
    have hset : univ.filter (fun i => i = midLine c ∨ i = hiLine c) =
        {midLine c, hiLine c} := by
      ext i
      simp
    rw [sum_boole, hset, card_pair hne]
    rfl
  have h₁ := sum_le_sum fun i (_ : i ∈ univ) => (hpt i).1
  have h₂ := sum_le_sum fun i (_ : i ∈ univ) => (hpt i).2
  rw [sum_neg_distrib, ← mul_sum, hcount] at h₁
  rw [sum_const_zero] at h₂
  simp only [sum_sub_distrib, sum_add_distrib] at h₁ h₂
  unfold stateCount
  simp only [sum_add_distrib]
  constructor <;> linarith

namespace Diagram

/-- `G'` is `G` with a meridian around the `O` of the column `c`: the marks of `G` lie on the
middle ones of the three lines into which the column `c` and the row of its `O` are widened. -/
structure IsMeridianSum (G : Diagram n) (G' : Diagram (n + 2)) (c : Fin n) : Prop where
  /-- The old `O`s. -/
  O_old : ∀ i, G'.O (oldLine c i) = oldLine (G.O c) (G.O i)
  /-- The old `X`s. -/
  X_old : ∀ i, G'.X (oldLine c i) = oldLine (G.O c) (G.X i)

/-- Every mark `O` of a diagram can be surrounded by a meridian. -/
theorem exists_isMeridianSum (G : Diagram n) (c : Fin n) :
    ∃ G' : Diagram (n + 2), G.IsMeridianSum G' c := by
  have hline : ∀ j i : Fin n, (loLine j).succAbove (j.succ.succAbove i) = oldLine j i ∧
      (hiLine j).succAbove (j.castSucc.succAbove i) = oldLine j i := fun j i => by
    have := val_oldLine j i
    constructor <;> refine Fin.ext ?_ <;> unfold Fin.succAbove <;>
      simp only [loLine, hiLine, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] <;> split_ifs <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  set r := G.O c
  set O' := insertPoint (loLine c) (loLine r) (insertPoint c.succ r.succ G.O) with hO'
  set X' := insertPoint (loLine c) (hiLine r) (insertPoint c.succ r.castSucc G.X) with hX'
  have hO : ∀ i, O' (oldLine c i) = oldLine r (G.O i) := fun i => by
    rw [hO', ← (hline c i).1, insertPoint_apply_succAbove, insertPoint_apply_succAbove,
      (hline r _).1]
  have hX : ∀ i, X' (oldLine c i) = oldLine r (G.X i) := fun i => by
    rw [hX', ← (hline c i).1, insertPoint_apply_succAbove, insertPoint_apply_succAbove,
      (hline r _).2]
  refine ⟨⟨O', X', fun l => ?_⟩, hO, hX⟩
  rcases eq_newLine_or_exists_oldLine c l with (rfl | rfl) | ⟨i, rfl⟩
  · rw [hO', hX', insertPoint_apply_self, insertPoint_apply_self]
    have := val_lines r
    simp only [ne_eq, Fin.ext_iff]
    omega
  · have e : hiLine c = (loLine c).succAbove c.succ := by
      rw [hiLine, loLine, Fin.succAbove_of_le_castSucc]
      simp [Fin.le_def]
    rw [hO', hX', e, insertPoint_apply_succAbove, insertPoint_apply_succAbove,
      insertPoint_apply_self, insertPoint_apply_self]
    have := val_lines r
    simp only [ne_eq, Fin.ext_iff]
    unfold Fin.succAbove loLine hiLine
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
  · rw [hO, hX]
    exact fun e => G.O_ne_X i (oldLine_injective r e)

namespace IsMeridianSum

variable {G : Diagram n} {G' : Diagram (n + 2)} {c : Fin n}

/-- The four new marks are at the four corners, in one of two ways. -/
theorem new_marks (h : G.IsMeridianSum G' c) :
    (G'.O (loLine c) = loLine (G.O c) ∧ G'.O (hiLine c) = hiLine (G.O c) ∧
        G'.X (loLine c) = hiLine (G.O c) ∧ G'.X (hiLine c) = loLine (G.O c)) ∨
      (G'.O (loLine c) = hiLine (G.O c) ∧ G'.O (hiLine c) = loLine (G.O c) ∧
        G'.X (loLine c) = loLine (G.O c) ∧ G'.X (hiLine c) = hiLine (G.O c)) := by
  have key : ∀ (σ : Equiv.Perm (Fin (n + 2))) (τ : Equiv.Perm (Fin n)),
      (∀ i, σ (oldLine c i) = oldLine (G.O c) (τ i)) →
      ∀ l, (l = loLine c ∨ l = hiLine c) → σ l = loLine (G.O c) ∨ σ l = hiLine (G.O c) := by
    intro σ τ hσ l hl
    refine (eq_newLine_or_exists_oldLine (G.O c) (σ l)).resolve_right fun ⟨t, ht⟩ => ?_
    have : l = oldLine c (τ.symm t) := σ.injective (by rw [hσ, Equiv.apply_symm_apply, ht])
    rcases hl with rfl | rfl
    · exact (oldLine_ne c _).1 this.symm
    · exact (oldLine_ne c _).2 this.symm
  have hne : loLine c ≠ hiLine c := by
    have := val_lines c
    simp only [ne_eq, Fin.ext_iff]
    omega
  have a₁ := key _ _ h.O_old _ (.inl rfl)
  have a₂ := key _ _ h.O_old _ (.inr rfl)
  have b₁ := key _ _ h.X_old _ (.inl rfl)
  have b₂ := key _ _ h.X_old _ (.inr rfl)
  have i₁ : G'.O (loLine c) ≠ G'.O (hiLine c) := G'.O.injective.ne hne
  have i₂ : G'.X (loLine c) ≠ G'.X (hiLine c) := G'.X.injective.ne hne
  have e₁ := G'.O_ne_X (loLine c)
  have e₂ := G'.O_ne_X (hiLine c)
  rcases a₁ with a₁ | a₁ <;> rcases a₂ with a₂ | a₂ <;> rcases b₁ with b₁ | b₁ <;>
    rcases b₂ with b₂ | b₂ <;> simp_all

/-- The old columns follow one another as before. -/
theorem next_old (h : G.IsMeridianSum G' c) (i : Fin n) :
    G'.next (oldLine c i) = oldLine c (G.next i) := by
  apply G'.X.injective
  rw [h.X_old, G'.next_apply, Equiv.apply_symm_apply, G.next_apply, Equiv.apply_symm_apply,
    h.O_old]

/-- The two new columns follow one another. -/
theorem next_new (h : G.IsMeridianSum G' c) :
    G'.next (loLine c) = hiLine c ∧ G'.next (hiLine c) = loLine c := by
  rcases h.new_marks with ⟨a, b, d, e⟩ | ⟨a, b, d, e⟩ <;>
    refine ⟨G'.X.injective ?_, G'.X.injective ?_⟩ <;>
    simp [G'.next_apply, a, b, d, e]

/-- Iterates of the successor on an old column. -/
theorem next_pow_old (h : G.IsMeridianSum G' c) (m : ℕ) (i : Fin n) :
    (G'.next ^ m) (oldLine c i) = oldLine c ((G.next ^ m) i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, h.next_old]

/-- Old columns share a component exactly as before. -/
theorem comp_old_eq_iff (h : G.IsMeridianSum G' c) (i j : Fin n) :
    G'.comp (oldLine c i) = G'.comp (oldLine c j) ↔ G.comp i = G.comp j := by
  rw [comp_eq_comp_iff, comp_eq_comp_iff]
  constructor <;> intro hs <;> obtain ⟨m, hm⟩ := hs.exists_nat_pow_eq
  · rw [h.next_pow_old] at hm
    exact ⟨m, by simpa using oldLine_injective c hm⟩
  · exact ⟨m, by simpa [hm] using h.next_pow_old m i⟩

/-- The component of the meridian consists of the two new columns. -/
theorem comp_eq_new_iff (h : G.IsMeridianSum G' c) (l : Fin (n + 2)) :
    G'.comp l = G'.comp (loLine c) ↔ l = loLine c ∨ l = hiLine c := by
  rw [eq_comm, comp_eq_comp_iff]
  constructor
  · intro hs
    obtain ⟨m, rfl⟩ := hs.exists_nat_pow_eq
    clear hs
    induction m with
    | zero => exact .inl rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with e | e <;> rw [e]
      exacts [.inr h.next_new.1, .inl h.next_new.2]
  · rintro (rfl | rfl)
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by rw [zpow_one, h.next_new.1]⟩

/-- The component of the new diagram of an old component. -/
def component (h : G.IsMeridianSum G' c) : G.Component → G'.Component :=
  Quotient.lift (fun i => G'.comp (oldLine c i)) fun i j hij =>
    (h.comp_old_eq_iff i j).2 (Quotient.sound hij)

/-- The component of an old column. -/
theorem component_comp (h : G.IsMeridianSum G' c) (i : Fin n) :
    h.component (G.comp i) = G'.comp (oldLine c i) :=
  rfl

/-- Old components stay distinct. -/
theorem component_injective (h : G.IsMeridianSum G' c) : Function.Injective h.component := by
  intro p q hpq
  induction p using Quotient.inductionOn with
  | h i =>
    induction q using Quotient.inductionOn with
    | h j => exact (h.comp_old_eq_iff i j).1 hpq

/-- An old component is not the meridian. -/
theorem component_ne_new (h : G.IsMeridianSum G' c) (q : G.Component) :
    h.component q ≠ G'.comp (loLine c) := by
  induction q using Quotient.inductionOn with
  | h i => exact fun e => ((h.comp_eq_new_iff _).1 e).elim (oldLine_ne c i).1 (oldLine_ne c i).2

/-- The columns of an old component. -/
theorem columns_component (h : G.IsMeridianSum G' c) (q : G.Component) :
    G'.columns (h.component q) = (G.columns q).image (oldLine c) := by
  ext l
  rw [G'.mem_columns, mem_image]
  rcases eq_newLine_or_exists_oldLine c l with hl | ⟨i, rfl⟩
  · rw [(h.comp_eq_new_iff l).2 hl]
    refine iff_of_false (h.component_ne_new q).symm fun ⟨i, _, hi⟩ => ?_
    rcases hl with rfl | rfl
    exacts [(oldLine_ne c i).1 hi, (oldLine_ne c i).2 hi]
  · rw [← h.component_comp, h.component_injective.eq_iff]
    simp [(oldLine_injective c).eq_iff, G.mem_columns]

/-- The columns of the meridian. -/
theorem columns_new (h : G.IsMeridianSum G' c) :
    G'.columns (G'.comp (loLine c)) = {loLine c, hiLine c} := by
  ext l
  rw [G'.mem_columns, h.comp_eq_new_iff, mem_insert, mem_singleton]

/-- A sum over the components of the new diagram. -/
theorem sum_component {M : Type*} [AddCommMonoid M] (h : G.IsMeridianSum G' c)
    (f : G'.Component → M) :
    ∑ q, f q = ∑ q, f (h.component q) + f (G'.comp (loLine c)) := by
  classical
  have hu : (univ : Finset G'.Component) =
      univ.image h.component ∪ {G'.comp (loLine c)} := by
    refine (eq_univ_of_forall fun q => ?_).symm
    induction q using Quotient.inductionOn with
    | h l =>
      rcases eq_newLine_or_exists_oldLine c l with hl | ⟨i, rfl⟩
      · exact mem_union_right _ (mem_singleton.2 ((h.comp_eq_new_iff l).2 hl))
      · exact mem_union_left _ (mem_image.2 ⟨G.comp i, mem_univ _, rfl⟩)
  rw [hu, sum_union, sum_singleton, sum_image h.component_injective.injOn]
  rw [disjoint_singleton_right, mem_image]
  exact fun ⟨q, _, hq⟩ => h.component_ne_new q hq

/-- The sum against the marks of a placement at an old mark. -/
theorem sum_markCount_old (c r : Fin n) {σ' : Equiv.Perm (Fin (n + 2))} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, σ' (oldLine c i) = oldLine r (σ i)) (j t : Fin n) :
    markCount σ' (oldLine c j) (oldLine r t) =
      (((if c ≤ j ∧ σ' (loLine c) < oldLine r t then 1 else 0) : ℤ) +
          if j < c ∧ oldLine r t < σ' (loLine c) then 1 else 0) +
        ((if c < j ∧ σ' (hiLine c) < oldLine r t then 1 else 0) +
          if j ≤ c ∧ oldLine r t < σ' (hiLine c) then 1 else 0) +
      markCount σ j t := by
  obtain ⟨-, -, -, e4, e5, e6, e7⟩ := oldLine_compare c j
  have e : ∀ i, ((oldLine c i < oldLine c j ∧ σ' (oldLine c i) < oldLine r t) ↔ (i < j ∧ σ i < t)) ∧
      ((oldLine c j < oldLine c i ∧ oldLine r t < σ' (oldLine c i)) ↔ (j < i ∧ t < σ i)) := by
    intro i
    have := val_oldLine c i
    have := val_oldLine c j
    have := val_oldLine r (σ i)
    have := val_oldLine r t
    simp only [hσ, Fin.lt_def]
    omega
  unfold markCount
  rw [sum_oldLine c]
  simp only [e4, e5, e6, e7, e]

/-- The sum against the points of a state at an old mark. -/
theorem sum_stateCount_old (c r : Fin n) (x : Equiv.Perm (Fin n)) {y : Equiv.Perm (Fin (n + 2))}
    (hy : ∀ i, y (oldCircle c i) = oldCircle r (x i)) (j t : Fin n) :
    stateCount y (oldLine c j) (oldLine r t) =
      (((if c ≤ j ∧ y (midLine c) ≤ oldLine r t then 1 else 0) : ℤ) +
          if j < c ∧ oldLine r t < y (midLine c) then 1 else 0) +
        ((if c < j ∧ y (hiLine c) ≤ oldLine r t then 1 else 0) +
          if j ≤ c ∧ oldLine r t < y (hiLine c) then 1 else 0) +
      stateCount x j t := by
  obtain ⟨e1, e2, e3, e4, -, -, -⟩ := oldLine_compare c j
  have e : ∀ i, ((oldCircle c i ≤ oldLine c j ∧ y (oldCircle c i) ≤ oldLine r t) ↔
        (i ≤ j ∧ x i ≤ t)) ∧
      ((oldLine c j < oldCircle c i ∧ oldLine r t < y (oldCircle c i)) ↔ (j < i ∧ t < x i)) := by
    intro i
    have := val_oldCircle c i
    have := val_oldLine c j
    have := val_oldCircle r (x i)
    have := val_oldLine r t
    simp only [hy, Fin.le_def, Fin.lt_def]
    omega
  unfold stateCount
  rw [sum_oldCircle c]
  simp only [e1, e2, e3, e4, e]

/-- The term of an old mark after the insertion, on a state through a diagonal pair. -/
theorem markPairTerm_old (h : G.IsMeridianSum G' c) (x : Equiv.Perm (Fin n))
    {y : Equiv.Perm (Fin (n + 2))} (hy : ∀ i, y (oldCircle c i) = oldCircle (G.O c) (x i))
    (hpair : (y (midLine c) = midLine (G.O c) ∧ y (hiLine c) = hiLine (G.O c)) ∨
      (y (midLine c) = hiLine (G.O c) ∧ y (hiLine c) = midLine (G.O c))) (j t : Fin n) :
    markPairTerm G'.O G'.X y (oldLine c j) (oldLine (G.O c) t) = markPairTerm G.O G.X x j t +
      if j = c ∧ t = G.O c then (if y (midLine c) = midLine (G.O c) then 2 else -2) else 0 := by
  unfold markPairTerm
  rw [sum_stateCount_old c (G.O c) x hy, sum_markCount_old c (G.O c) h.X_old,
    sum_markCount_old c (G.O c) h.O_old]
  have key := pair_count_eq c (G.O c) j t
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := oldLine_compare (G.O c) t
  have hne : hiLine (G.O c) ≠ midLine (G.O c) := by
    have := val_lines (G.O c)
    simp only [ne_eq, Fin.ext_iff]
    omega
  rcases h.new_marks with ⟨a, b, d, e⟩ | ⟨a, b, d, e⟩ <;> rw [a, b, d, e] <;>
    rcases hpair with ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p, q] <;>
    simp only [e1, e2, e3, e4, e5, e6, e7, if_true, hne, if_false] <;>
    by_cases hjt : j = c ∧ t = G.O c <;> simp only [hjt, and_self, if_true, if_false] at key ⊢ <;>
    linarith

/-- **The Alexander functions of the old components** on a state through a diagonal pair. -/
theorem alexander_of_pair (h : G.IsMeridianSum G' c) (x : Equiv.Perm (Fin n))
    {y : Equiv.Perm (Fin (n + 2))} (hy : ∀ i, y (oldCircle c i) = oldCircle (G.O c) (x i))
    (hpair : (y (midLine c) = midLine (G.O c) ∧ y (hiLine c) = hiLine (G.O c)) ∨
      (y (midLine c) = hiLine (G.O c) ∧ y (hiLine c) = midLine (G.O c))) (q : G.Component) :
    G'.alexander y (h.component q) = G.alexander x q +
      if G.comp c = q then (if y (midLine c) = midLine (G.O c) then (-1 : ℚ) / 2 else 1 / 2)
      else 0 := by
  have key : alexanderNum G'.O G'.X y ((G.columns q).image (oldLine c)) =
      alexanderNum G.O G.X x (G.columns q) +
        if c ∈ G.columns q then (if y (midLine c) = midLine (G.O c) then -2 else 2) else 0 := by
    rw [alexanderNum_eq_sum_markPairTerm, alexanderNum_eq_sum_markPairTerm,
      card_image_of_injective _ (oldLine_injective c), sum_image (oldLine_injective c).injOn]
    simp only [h.O_old, h.X_old, h.markPairTerm_old x hy hpair]
    have hX : ∀ j, ¬ (j = c ∧ G.X j = G.O c) := fun j ⟨e, e'⟩ => G.O_ne_X c (e ▸ e'.symm)
    have hO : ∀ j, (j = c ∧ G.O j = G.O c) ↔ j = c :=
      fun j => ⟨And.left, fun e => ⟨e, e ▸ rfl⟩⟩
    simp only [hX, hO, if_false, add_zero, sub_add_eq_sub_sub, sum_sub_distrib, sum_ite_eq']
    split_ifs <;> ring
  rw [G'.alexander_eq_mkRat, G.alexander_eq_mkRat, h.columns_component, key,
    Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  simp only [G.mem_columns]
  push_cast
  split_ifs <;> ring

/-- **The Alexander function of the meridian** is at most one half. -/
theorem alexander_new_le (h : G.IsMeridianSum G' c) (y : Equiv.Perm (Fin (n + 2))) :
    G'.alexander y (G'.comp (loLine c)) ≤ 1 / 2 := by
  have hne : loLine c ≠ hiLine c := by
    have := val_lines c
    simp only [ne_eq, Fin.ext_iff]
    omega
  have key : alexanderNum G'.O G'.X y {loLine c, hiLine c} ≤ 2 := by
    rw [alexanderNum_eq_sum_markPairTerm, card_pair hne, sum_pair hne]
    obtain ⟨hlo, hhi⟩ := stateCount_corners c (G.O c) y
    have sX := markCount_corners c (G.O c) h.X_old
    have sO := markCount_corners c (G.O c) h.O_old
    rw [if_neg (G.O_ne_X c).symm] at sX
    rw [if_pos rfl] at sO
    have hr : loLine (G.O c) ≠ hiLine (G.O c) := by
      have := val_lines (G.O c)
      simp only [ne_eq, Fin.ext_iff]
      omega
    rcases h.new_marks with ⟨a, b, d, e⟩ | ⟨a, b, d, e⟩ <;> rw [d, e] at sX <;> rw [a, b] at sO <;>
      rw [a, b, d, e] <;> simp only [hr, hr.symm, if_true, if_false] at sX sO <;>
      simp only [markPairTerm] <;> push_cast <;> linarith
  rw [G'.alexander_eq_mkRat, h.columns_new, Rat.mkRat_eq_div]
  have : ((alexanderNum G'.O G'.X y {loLine c, hiLine c} : ℤ) : ℚ) ≤ 2 := by exact_mod_cast key
  push_cast
  linarith

end IsMeridianSum

end Diagram

end Grid
