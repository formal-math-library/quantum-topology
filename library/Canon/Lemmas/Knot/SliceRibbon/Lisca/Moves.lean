/-
The possible moves on a configuration of negative excess.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Drop

/-!
# The possible moves

An irreducible configuration without bridges and of negative excess has a column with a single
unit entry, or two grown paths, or a row that undoes a growth, or a column with two unit entries in
rows of square at least three: otherwise each column of square two is paid for by a heavier one.
When the last kind of removal creates a bridge and the removed row has square three, the
configuration already had a row that undoes a growth.

## Main results

* `Knot.SliceRibbon.Lisca.exists_move`: the four possibilities.
* `Knot.SliceRibbon.Lisca.exists_isGrow_of_bridge_three`: a created bridge.
-/

open Finset

namespace Knot.SliceRibbon.Lisca

variable {v : ℕ → ℕ → ℤ} {R C : Finset ℕ}

/-- Two grown paths joined by two columns. -/
def IsTwoPaths (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) : Prop :=
  ∃ g f X Y P, IsGrown v R C g f X Y P

/-- A column with unit entries in two rows of square at least three. -/
def IsHeavyPair (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (i s t : ℕ) : Prop :=
  IsPairCol v R C i s t ∧ 3 ≤ ip v C s s ∧ 3 ≤ ip v C t t

/-- A sum of at most two nonzero squares equal to at most two consists of units. -/
private theorem sq_eq_one_of_le_two {x : ℤ} (hx : x ≠ 0) (h : x * x ≤ 2) : x * x = 1 := by
  have h1 : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  rcases (show x = 1 ∨ x = -1 by omega) with e | e <;> simp [e]

/-- A column of square at most two has one or two entries, all units. -/
theorem colSq_le_two (h : IsConfig v R C) {k : ℕ} (hk : k ∈ C) (hle : colSq v R k ≤ 2) :
    (∃ u ∈ R, v u k * v u k = 1 ∧ ∀ r ∈ R, r ≠ u → v r k = 0) ∨
      ∃ a b, IsPairCol v R C k a b := by
  obtain ⟨a, ha⟩ := h.supp_nonempty hk
  rw [mem_supp] at ha
  have hsplit := add_sum_erase R (fun r => v r k * v r k) ha.1
  rw [colSq] at hle
  have hnn : ∀ r, 0 ≤ v r k * v r k := fun r => mul_self_nonneg _
  have ha1 : v a k * v a k = 1 := sq_eq_one_of_le_two ha.2 (by
    have := sum_nonneg (s := R.erase a) fun r _ => hnn r
    linarith)
  by_cases hex : ∃ b ∈ R.erase a, v b k ≠ 0
  · obtain ⟨b, hb, hbk⟩ := hex
    obtain ⟨hba, hbR⟩ := mem_erase.1 hb
    have hsplit2 := add_sum_erase (R.erase a) (fun r => v r k * v r k) hb
    have hnn2 := sum_nonneg (s := (R.erase a).erase b) fun r _ => hnn r
    have hb1 : v b k * v b k = 1 := sq_eq_one_of_le_two hbk (by linarith)
    refine .inr ⟨a, b, hk, ha.1, hbR, hba.symm, ha1, hb1, fun r hr e1 e2 => ?_⟩
    have := (sum_eq_zero_iff_of_nonneg fun r _ => hnn r).1
      (show ∑ r ∈ (R.erase a).erase b, v r k * v r k = 0 by omega) r
      (mem_erase.2 ⟨e2, mem_erase.2 ⟨e1, hr⟩⟩)
    exact mul_self_eq_zero.1 this
  · push Not at hex
    exact .inl ⟨a, ha.1, ha1, fun r hr e => hex r (mem_erase.2 ⟨e, hr⟩)⟩

/-- Two rows of square two in one column of two entries: type A or two paths. -/
private theorem of_two_two (h : IsConfig v R C) (hirr : Irreducible v R C)
    (hnb : bridges v R C = ∅) {i s t : ℕ} (hp : IsPairCol v R C i s t)
    (hs : ip v C s s = 2) (ht : ip v C t t = 2) : IsTypeA v R C ∨ IsTwoPaths v R C := by
  obtain ⟨hsi, j, hj, hji, hsj, h0s⟩ :=
    exists_other_of_ip_two hp.mem hs fun e => by simpa [e] using hp.left_sq
  have hn : ¬ Adj v R C s t := fun ha => by
    have hm := ha.spec.2.2.2.1
    rw [ip, sum_eq_add i j hji.symm (fun l hl hne => by rw [h0s l hl hne.1 hne.2, zero_mul])
      (fun hh => absurd hp.mem hh) (fun hh => absurd hj hh)] at hm
    have hne := h.col_neighbours hp.mem ha fun r hr e1 e2 => hp.eq_zero r hr e1 e2
    have htj : v t j * v t j + v t i * v t i ≤ 2 := ht ▸ by
      rw [ip, ← add_sum_erase C (fun l => v t l * v t l) hj]
      gcongr
      exact single_le_sum (f := fun l => v t l * v t l) (fun l _ => mul_self_nonneg _)
        (mem_erase.2 ⟨hji.symm, hp.mem⟩)
    have hsi' : v s i = 1 ∨ v s i = -1 := mul_self_eq_one_iff.1 hsi
    have hti' : v t i = 1 ∨ v t i = -1 := mul_self_eq_one_iff.1 hp.right_sq
    have hsj' : v s j = 1 ∨ v s j = -1 := mul_self_eq_one_iff.1 hsj
    rw [hp.right_sq] at htj
    rcases hsi' with a | a <;> rcases hti' with b | b <;> rcases hsj' with c | c <;>
      simp only [a, b, c] at hm hne <;> norm_num at hne <;> nlinarith
  obtain ⟨j', hj', hji', hsj', htj', -, h0, hnbj, hzero⟩ := hp.exists_other h hs hn
  obtain ⟨j'', -, -, -, -, -, h0t, -, hzero'⟩ := hp.symm.exists_other h ht fun ha => hn ha.symm
  obtain rfl : j'' = j' := by
    by_contra hne
    have := h0t j' hj' hji' (Ne.symm hne)
    simp [this] at htj'
  by_cases hex : ∃ z, Adj v R C s z
  · obtain ⟨z, hz⟩ := hex
    obtain ⟨hzt, hm⟩ := hnbj z hz
    obtain ⟨-, hzR, hsz, -, -⟩ := hz.spec
    have htz : Adj v R C t z := by
      by_contra hnt
      rw [hzero' z hzR hzt hsz.symm hnt, mul_zero] at hm
      norm_num at hm
    have hzj : v z j'' * v z j'' = 1 := by
      calc v z j'' * v z j'' = (v s j'' * v s j'') * (v z j'' * v z j'') := by rw [hsj', one_mul]
        _ = (v s j'' * v z j'') * (v s j'' * v z j'') := by ring
        _ = 1 := by rw [hm]; ring
    have hmt : v z j'' * v t j'' = -1 := by
      have hm' := htz.spec.2.2.2.1
      rw [ip, sum_eq_add i j'' hji'.symm (fun l hl hne => by rw [h0t l hl hne.1 hne.2, zero_mul])
        (fun hh => absurd hp.mem hh) (fun hh => absurd hj' hh),
        hp.eq_zero z hzR hsz.symm hzt, mul_zero, zero_add] at hm'
      rw [mul_comm]; exact hm'
    have hsupp : ∀ r ∈ R, r ≠ s → r ≠ z → r ≠ t → v r j'' = 0 := fun r hr e1 e2 e3 =>
      hzero r hr e1 e3 fun ha => by
        have htr : Adj v R C t r := by
          by_contra hnt
          obtain ⟨-, hm'⟩ := hnbj r ha
          rw [hzero' r hr e3 e1 hnt, mul_zero] at hm'
          norm_num at hm'
        rcases hz with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases ha with ⟨e', -⟩ | ⟨e', -⟩ <;>
          rcases htz with ⟨e'', -⟩ | ⟨e'', -⟩ <;> rcases htr with ⟨e₃, -⟩ | ⟨e₃, -⟩ <;>
          (have := hp.ne; omega)
    rcases eq_or_lt_of_le (h.two_le z hzR) with hz2 | hz3
    · obtain ⟨-, m, hm₁, hmj, hzm, h0z⟩ :=
        exists_other_of_ip_two hj' hz2.symm fun e => by simp [e] at hzj
      have hzi : v z i = 0 := hp.eq_zero z hzR hsz.symm hzt
      have hmi : m ≠ i := fun e => by simp [e, hzi] at hzm
      refine .inl (hirr.isTypeA h hm₁ hzR hzm fun r hr hrz => ?_)
      by_cases hrs : r = s
      · exact hrs ▸ h0 m hm₁ hmi hmj
      by_cases hrt : r = t
      · exact hrt ▸ h0t m hm₁ hmi hmj
      have hnadj : ¬ Adj v R C z r := fun ha =>
        (hz.symm.eq_or_eq htz.symm ha hp.ne).elim hrs hrt
      have := h.ip_eq_zero_of_not_adj hzR hr (Ne.symm hrz) hnadj
      rw [ip, sum_eq_add j'' m hmj.symm
        (fun l hl hne => by rw [h0z l hl hne.1 hne.2, zero_mul])
        (fun hh => absurd hj' hh) (fun hh => absurd hm₁ hh),
        hsupp r hr hrs hrz hrt, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_left fun e => by simp [e] at hzm
    · have : z ∈ bridges v R C := mem_bridges.2
        ⟨j'', hj', s, t, hp.ne, hz.symm, htz.symm, hsupp, hm, hmt, hz3⟩
      simp [hnb] at this
  · push Not at hex
    have hiso : ∀ z, ¬ Adj v R C t z := fun z hz => by
      obtain ⟨hzs, -⟩ := (hz : Adj v R C t z).spec
      have hz' : v z j'' = 0 := hzero z hz.spec.2.1
        (fun e => hn (e ▸ hz).symm) hz.spec.2.2.1.symm (hex z)
      have hm := hz.spec.2.2.2.1
      rw [ip, sum_eq_add i j'' hji'.symm (fun l hl hne => by rw [h0t l hl hne.1 hne.2, zero_mul])
        (fun hh => absurd hp.mem hh) (fun hh => absurd hj' hh), hz',
        hp.eq_zero z hz.spec.2.1 (fun e => hn (e ▸ hz).symm) hz.spec.2.2.1.symm] at hm
      simp at hm
    have hcl : Closed v R C [s] := fun x hx y ha =>
      absurd (List.mem_singleton.1 hx ▸ ha) (hex y)
    obtain ⟨X, Y, f, P, hG⟩ := h.exists_isGrown hp
      (isEnd_of_adj_unique hp.left_mem fun a _ ha _ => absurd ha (hex a))
      (isEnd_of_adj_unique hp.right_mem fun a _ ha _ => absurd ha (hiso a))
      fun hsp => hp.ne.symm (List.mem_singleton.1
        (hcl.mem_of_samePath hsp (List.mem_singleton_self s)))
    exact .inr ⟨i, f, s :: X, t :: Y, P, hG⟩

/-- A row `s` of square two with a column `i` shared only with a row of square at least three,
but not at an end or beside that row; its other column is `j`. -/
private structure Charge (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (i s t j : ℕ) : Prop
    extends IsPairCol v R C i s t where
  left_two : ip v C s s = 2
  right_three : 3 ≤ ip v C t t
  col_mem : j ∈ C
  col_ne : j ≠ i
  col_sq : v s j * v s j = 1
  eq_zero_left : ∀ l ∈ C, l ≠ i → l ≠ j → v s l = 0
  not_grow : Adj v R C s t ∨ ¬ IsEnd v R C s

/-- The products of the row of a charge with rows off its column. -/
private theorem Charge.ip_eq {i s t j : ℕ} (hc : Charge v R C i s t j) (r : ℕ) :
    ip v C s r = v s i * v r i + v s j * v r j := by
  rw [ip, sum_eq_add i j hc.col_ne.symm
    (fun l hl hne => by rw [hc.eq_zero_left l hl hne.1 hne.2, zero_mul])
    (fun hh => absurd hc.mem hh) (fun hh => absurd hc.col_mem hh)]

/-- A neighbour of the row of a charge, other than the partner, meets the column in a unit. -/
private theorem Charge.adj {i s t j r : ℕ} (hc : Charge v R C i s t j) (ha : Adj v R C s r)
    (hrt : r ≠ t) : v s j * v r j = -1 ∧ v r j * v r j = 1 := by
  have hm := ha.spec.2.2.2.1
  rw [hc.ip_eq, hc.eq_zero r ha.spec.2.1 ha.spec.2.2.1.symm hrt, mul_zero, zero_add] at hm
  refine ⟨hm, ?_⟩
  calc v r j * v r j = (v s j * v s j) * (v r j * v r j) := by rw [hc.col_sq, one_mul]
    _ = (v s j * v r j) * (v s j * v r j) := by ring
    _ = 1 := by rw [hm]; ring

/-- If the row of a charge is beside its partner, that one meets the column with square four. -/
private theorem Charge.sq_of_adj {i s t j : ℕ} (h : IsConfig v R C) (hc : Charge v R C i s t j)
    (ha : Adj v R C s t) : v t j * v t j = 4 := by
  have hne := h.col_neighbours hc.mem ha fun r hr e1 e2 => hc.eq_zero r hr e1 e2
  have hm := ha.spec.2.2.2.1
  rw [hc.ip_eq] at hm
  rcases mul_self_eq_one_iff.1 hc.left_sq with a | a <;>
    rcases mul_self_eq_one_iff.1 hc.right_sq with b | b <;>
    rcases mul_self_eq_one_iff.1 hc.col_sq with c | c <;>
    simp only [a, b, c] at hm hne <;> norm_num at hne <;> nlinarith

/-- The partner meets the column in a unit when it is not beside the row. -/
private theorem Charge.sq_of_not_adj {i s t j : ℕ} (h : IsConfig v R C)
    (hc : Charge v R C i s t j) (ha : ¬ Adj v R C s t) : v t j * v t j = 1 := by
  obtain ⟨j', hj', hji', -, htj', -, h0, -⟩ := hc.toIsPairCol.exists_other h hc.left_two ha
  obtain rfl : j = j' := by_contra fun e => by
    have := h0 j hc.col_mem hc.col_ne e
    have := hc.col_sq
    simp_all
  exact htj'

/-- Four different rows, or a row of square four and another, in one column. -/
private theorem sum_le_colSq {T : Finset ℕ} (hT : T ⊆ R) {k : ℕ} :
    ∑ r ∈ T, v r k * v r k ≤ colSq v R k :=
  sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => mul_self_nonneg _

/-- The column of a charge has square at least four, and at least five beside its partner. -/
private theorem Charge.four_le {i s t j : ℕ} (h : IsConfig v R C) (hc : Charge v R C i s t j) :
    4 ≤ colSq v R j ∧ (Adj v R C s t → 5 ≤ colSq v R j) := by
  have five : Adj v R C s t → 5 ≤ colSq v R j := fun ha => by
    refine le_trans ?_ (sum_le_colSq (T := {s, t})
      (by simp [insert_subset_iff, hc.left_mem, hc.right_mem]))
    rw [sum_pair hc.ne, hc.col_sq, hc.sq_of_adj h ha]
    norm_num
  refine ⟨?_, five⟩
  by_cases ha : Adj v R C s t
  · linarith [five ha]
  obtain ⟨p, q, hpq, hsp, hsq⟩ : ∃ p q, p ≠ q ∧ Adj v R C s p ∧ Adj v R C s q := by
    by_contra hcon
    push Not at hcon
    exact (hc.not_grow.resolve_left ha) (isEnd_of_adj_unique hc.left_mem fun a b x y =>
      by_contra fun hab => hcon a b hab x y)
  have hpt : p ≠ t := fun e => ha (e ▸ hsp)
  have hqt : q ≠ t := fun e => ha (e ▸ hsq)
  refine le_trans (le_of_eq ?_) (sum_le_colSq (T := {s, t, p, q})
    (by simp [insert_subset_iff, hc.left_mem, hc.right_mem, hsp.spec.2.1, hsq.spec.2.1]))
  rw [sum_insert (by simp [hc.ne, hsp.spec.2.2.1, hsq.spec.2.2.1]),
    sum_insert (by simp [hpt.symm, hqt.symm]), sum_pair hpq, hc.col_sq, hc.sq_of_not_adj h ha,
    (hc.adj hsp hpt).2, (hc.adj hsq hqt).2]
  norm_num

/-- Two charges on one column of square four: some row undoes a growth or some column is a heavy
pair. -/
private theorem Charge.move_of_two (h : IsConfig v R C) {i s t i' s' t' j : ℕ}
    (hc : Charge v R C i s t j) (hc' : Charge v R C i' s' t' j) (hss : s ≠ s')
    (hii : i ≠ i') (hW : colSq v R j ≤ 4) :
    (∃ i s t, IsGrow v R C i s t) ∨ ∃ i s t, IsHeavyPair v R C i s t := by
  have hna : ¬ Adj v R C s t := fun ha => by linarith [(hc.four_le h).2 ha]
  have hna' : ¬ Adj v R C s' t' := fun ha => by linarith [(hc'.four_le h).2 ha]
  have hs't : s' ≠ t := fun e => by
    have := hc'.left_two
    rw [e] at this
    linarith [hc.right_three]
  have hst' : s ≠ t' := fun e => by
    have := hc.left_two
    rw [e] at this
    linarith [hc'.right_three]
  have hs'i : v s' i = 0 := hc.eq_zero s' hc'.left_mem (Ne.symm hss) hs't
  have hadj : Adj v R C s s' := by
    refine h.adj_of_ip_ne hc.left_mem hc'.left_mem hss ?_
    rw [hc.ip_eq, hs'i, mul_zero, zero_add]
    exact mul_ne_zero (fun e => by simpa [e] using hc.col_sq)
      fun e => by simpa [e] using hc'.col_sq
  have second : ∀ {i s t : ℕ}, Charge v R C i s t j → ¬ Adj v R C s t → ∀ {z}, Adj v R C s z →
      ∃ p, p ≠ z ∧ p ≠ t ∧ Adj v R C s p := fun {i s t} hc ha {z} hz => by
    by_contra hcon
    push Not at hcon
    exact (hc.not_grow.resolve_left ha) (isEnd_of_adj_unique hc.left_mem fun a b x y => by
      have := hcon a
      have := hcon b
      by_contra hab
      by_cases hat : a = t
      · exact ha (hat ▸ x)
      by_cases hbt : b = t
      · exact ha (hbt ▸ y)
      by_cases haz : a = z
      · exact hcon b (fun e => hab (haz.trans e.symm)) hbt y
      · exact hcon a haz hat x)
  obtain ⟨p, hps', hpt, hsp⟩ := second hc hna hadj
  obtain ⟨p', hp's, hp't', hs'p'⟩ := second hc' hna' hadj.symm
  have hpp' : p ≠ p' := fun e => by
    rcases hadj with ⟨a, -⟩ | ⟨a, -⟩ <;> rcases hsp with ⟨b, -⟩ | ⟨b, -⟩ <;>
      rcases hs'p' with ⟨c, -⟩ | ⟨c, -⟩ <;> omega
  have hts' : t ≠ s' := hs't.symm
  have hsub4 : ({s, s', p, t} : Finset ℕ) ⊆ R := by
    simp [insert_subset_iff, hc.left_mem, hc'.left_mem, hsp.spec.2.1, hc.right_mem]
  have hsum4 : ∑ r ∈ ({s, s', p, t} : Finset ℕ), v r j * v r j = 4 := by
    rw [sum_insert (by simp [hss, hsp.spec.2.2.1, hc.ne]),
      sum_insert (by simp [hps'.symm, hs't]), sum_pair hpt, hc.col_sq, hc'.col_sq,
      (hc.adj hsp hpt).2, hc.sq_of_not_adj h hna]
    norm_num
  have hzero : ∀ r ∈ R, r ≠ s → r ≠ s' → r ≠ p → r ≠ t → v r j = 0 := fun r hr a b c d => by
    have hsplit := sum_sdiff hsub4 (f := fun r => v r j * v r j)
    have hnn : ∀ r ∈ R \ ({s, s', p, t} : Finset ℕ), 0 ≤ v r j * v r j := fun r _ =>
      mul_self_nonneg _
    have h0 : ∑ r ∈ R \ ({s, s', p, t} : Finset ℕ), v r j * v r j = 0 := by
      have := sum_nonneg hnn
      rw [colSq] at hW
      linarith
    exact mul_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg hnn).1 h0 r (by simp [hr, a, b, c, d]))
  have ht : t = p' := by
    by_contra hne
    have := hzero p' hs'p'.spec.2.1 hp's hs'p'.spec.2.2.1.symm hpp'.symm (Ne.symm hne)
    simpa [this] using (hc'.adj hs'p' hp't').2
  have ht' : t' = p := by
    by_contra hne
    have := hzero t' hc'.right_mem hst'.symm hc'.ne.symm hne fun e => hp't' (ht ▸ e.symm)
    simpa [this] using hc'.sq_of_not_adj h hna'
  subst ht ht'
  -- remove the two rows with their columns
  have hsubR : (R.erase s).erase s' ⊆ R := (erase_subset _ _).trans (erase_subset _ _)
  have hmem : ∀ {x}, x ∈ (R.erase s).erase s' ↔ x ≠ s' ∧ x ≠ s ∧ x ∈ R := by simp
  have hi'C : i' ∈ C.erase i := mem_erase.2 ⟨hii.symm, hc'.mem⟩
  have hip : ∀ x y, ip v ((C.erase i).erase i') x y =
      ip v C x y - v x i * v y i - v x i' * v y i' := fun x y => by
    rw [ip_erase hi'C, ip_erase hc.mem]
  have hxi : ∀ x ∈ (R.erase s).erase s', x ≠ t → v x i = 0 := fun x hx hxt =>
    hc.eq_zero x (hmem.1 hx).2.2 (hmem.1 hx).2.1 hxt
  have hxi' : ∀ x ∈ (R.erase s).erase s', x ≠ t' → v x i' = 0 := fun x hx hxt =>
    hc'.eq_zero x (hmem.1 hx).2.2 (hmem.1 hx).1 hxt
  have hprod : ∀ x ∈ (R.erase s).erase s', ∀ y ∈ (R.erase s).erase s', x ≠ y →
      ip v ((C.erase i).erase i') x y = ip v C x y := fun x hx y hy hxy => by
    rw [hip]
    have e1 : v x i * v y i = 0 := by
      by_cases hxt : x = t
      · rw [hxi y hy (hxt ▸ hxy.symm), mul_zero]
      · rw [hxi x hx hxt, zero_mul]
    have e2 : v x i' * v y i' = 0 := by
      by_cases hxt : x = t'
      · rw [hxi' y hy (hxt ▸ hxy.symm), mul_zero]
      · rw [hxi' x hx hxt, zero_mul]
    rw [e1, e2, sub_zero, sub_zero]
  have hprod' : ∀ x ∈ (R.erase s).erase s', ∀ y ∈ (R.erase s).erase s', x ≠ y →
      ip v ((C.erase i).erase i') x y = 0 ∨ ip v ((C.erase i).erase i') x y = ip v C x y :=
    fun x hx y hy hxy => .inr (hprod x hx y hy hxy)
  have htR : t ∈ (R.erase s).erase s' := hmem.2 ⟨hts', hc.ne.symm, hc.right_mem⟩
  have ht'R : t' ∈ (R.erase s).erase s' := hmem.2 ⟨hc'.ne.symm, hst'.symm, hc'.right_mem⟩
  have hwt : ∀ x ∈ (R.erase s).erase s', x ≠ t → x ≠ t' →
      ip v ((C.erase i).erase i') x x = ip v C x x := fun x hx a b => by
    rw [hip, hxi x hx a, hxi' x hx b]; ring
  have hwtt : ip v ((C.erase i).erase i') t t = ip v C t t - 1 := by
    rw [hip, hc.right_sq, hxi' t htR (Ne.symm hpt)]; ring
  have hwtt' : ip v ((C.erase i).erase i') t' t' = ip v C t' t' - 1 := by
    rw [hip, hc'.right_sq, hxi t' ht'R hpt]; ring
  have h' : IsConfig v ((R.erase s).erase s') ((C.erase i).erase i') := h.restrict hsubR
    (by rw [card_erase_of_mem (mem_erase.2 ⟨hss.symm, hc'.left_mem⟩),
      card_erase_of_mem hc.left_mem, card_erase_of_mem hi'C, card_erase_of_mem hc.mem,
      h.card_eq])
    (fun x hx => by
      by_cases a : x = t
      · rw [a, hwtt]; linarith [hc.right_three]
      by_cases b : x = t'
      · rw [b, hwtt']; linarith [hc'.right_three]
      rw [hwt x hx a b]; exact h.two_le x (hmem.1 hx).2.2) hprod'
  have hji' : j ≠ i' := hc'.col_ne
  have hj2 : IsPairCol v ((R.erase s).erase s') ((C.erase i).erase i') j t' t :=
    ⟨mem_erase.2 ⟨hji', mem_erase.2 ⟨hc.col_ne, hc.col_mem⟩⟩, ht'R, htR, hpt,
      (hc.adj hsp hpt).2, hc.sq_of_not_adj h hna,
      fun x hx a b => hzero x (hmem.1 hx).2.2 (hmem.1 hx).2.1 (hmem.1 hx).1 a b⟩
  have hendp : ∀ {x z}, x ∈ (R.erase s).erase s' → Adj v R C x z → (z = s ∨ z = s') →
      IsEnd v ((R.erase s).erase s') ((C.erase i).erase i') x := fun {x z} hx hxz hz =>
    isEnd_of_adj_unique hx fun a b ha hb => by
      have hza : z ≠ a := fun e => by
        rcases hz with hz | hz
        exacts [(hmem.1 ha.spec.2.1).2.1 (e ▸ hz), (hmem.1 ha.spec.2.1).1 (e ▸ hz)]
      have hzb : z ≠ b := fun e => by
        rcases hz with hz | hz
        exacts [(hmem.1 hb.spec.2.1).2.1 (e ▸ hz), (hmem.1 hb.spec.2.1).1 (e ▸ hz)]
      rcases hxz.eq_or_eq (ha.of_restrict hsubR hprod') (hb.of_restrict hsubR hprod') hza with
        e | e
      · exact absurd e.symm hzb
      · exact e.symm
  have hsep : ¬ SamePath v ((R.erase s).erase s') ((C.erase i).erase i') t' t := fun hsp' => by
    have hl := hsp' s
      (by rcases hadj with ⟨a, -⟩ | ⟨a, -⟩ <;> rcases hsp with ⟨b, -⟩ | ⟨b, -⟩ <;>
            rcases hs'p' with ⟨c, -⟩ | ⟨c, -⟩ <;> omega)
      (by rcases hadj with ⟨a, -⟩ | ⟨a, -⟩ <;> rcases hsp with ⟨b, -⟩ | ⟨b, -⟩ <;>
            rcases hs'p' with ⟨c, -⟩ | ⟨c, -⟩ <;> omega)
    exact (hmem.1 hl.1).2.1 rfl
  obtain ⟨X, Y, f, P, hG⟩ := h'.exists_isGrown hj2 (hendp ht'R hsp.symm (.inl rfl))
    (hendp htR hs'p'.symm (.inr rfl)) hsep
  -- the last rows of the two paths
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1
    (mt List.getLast?_eq_none_iff.1 hG.left_ne_nil)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1
    (mt List.getLast?_eq_none_iff.1 hG.right_ne_nil)
  have hfar := hG.far a ha b hb
  obtain ⟨hfi', hf⟩ := mem_erase.1 hfar.mem
  obtain ⟨hfi, hfC⟩ := mem_erase.1 hf
  have hsf : v s f = 0 := hc.eq_zero_left f hfC hfi hG.ne.symm
  have hs'f : v s' f = 0 := hc'.eq_zero_left f hfC hfi' hG.ne.symm
  have hpf : IsPairCol v R C f a b := by
    refine ⟨hfC, (hmem.1 hfar.left_mem).2.2, (hmem.1 hfar.right_mem).2.2, hfar.ne,
      hfar.left_sq, hfar.right_sq, fun x hx e1 e2 => ?_⟩
    by_cases e3 : x = s
    · exact e3 ▸ hsf
    by_cases e4 : x = s'
    · exact e4 ▸ hs'f
    exact hfar.eq_zero x (hmem.2 ⟨e4, e3, hx⟩) e1 e2
  by_cases h3 : 3 ≤ ip v C a a ∧ 3 ≤ ip v C b b
  · exact .inr ⟨f, a, b, hpf, h3⟩
  have hmemX : a ∈ t' :: X := List.mem_of_getLast? ha
  have hmemY : b ∈ t :: Y := List.mem_of_getLast? hb
  have hnadj : ¬ Adj v R C a b := fun hab =>
    hG.not_samePath hmemX hmemY
      (hab.restrict hfar.left_mem hfar.right_mem
        (hprod a hfar.left_mem b hfar.right_mem hfar.ne)).spec.2.2.2.2
  have hrevX := hG.reverse
  have hheadX : (t' :: X).reverse.head? = some a := by rwa [List.head?_reverse]
  have hheadY : (t :: Y).reverse.head? = some b := by rwa [List.head?_reverse]
  -- the last rows are not both of square two
  have key : ip v C a a = 2 → 3 ≤ ip v C b b := fun ha2 => by
    by_contra hb3
    have hb2 : ip v C b b = 2 := by have := h.two_le b hpf.right_mem; omega
    have hat' : a ≠ t' := fun e => by rw [e] at ha2; linarith [hc'.right_three]
    have hat : a ≠ t := fun e => by rw [e] at ha2; linarith [hc.right_three]
    have hbt' : b ≠ t' := fun e => by rw [e] at hb2; linarith [hc'.right_three]
    have hbt : b ≠ t := fun e => by rw [e] at hb2; linarith [hc.right_three]
    obtain ⟨lX, hlX⟩ : ∃ l, (t' :: X).reverse = a :: l := List.head?_eq_some_iff.1 hheadX
    obtain ⟨lY, hlY⟩ : ∃ l, (t :: Y).reverse = b :: l := List.head?_eq_some_iff.1 hheadY
    have hg := hrevX.grow
    rw [hlX, hlY, wts_cons a, wts_cons b, hwt a hfar.left_mem hat hat',
      hwt b hfar.right_mem hbt hbt', ha2, hb2] at hg
    have hnil : lX = [] := by simpa [wts] using hg.eq_base.1
    have : t' ∈ (t' :: X).reverse := List.mem_reverse.2 List.mem_cons_self
    rw [hlX, hnil, List.mem_singleton] at this
    exact hat' this.symm
  have grow : ∀ {a b : ℕ}, IsPairCol v R C f a b → ¬ Adj v R C a b → ip v C a a = 2 →
      3 ≤ ip v C b b → IsEnd v ((R.erase s).erase s') ((C.erase i).erase i') a →
      IsGrow v R C f a b := fun {a b} hp hn ha2 hb3 hend =>
    { toIsPairCol := hp
      left_two := ha2
      right_three := hb3
      not_adj := hn
      isEnd := by
        have ha' : ∀ z, Adj v R C a z →
            Adj v ((R.erase s).erase s') ((C.erase i).erase i') a z := fun z hz => by
          have hne : a ≠ t ∧ a ≠ t' := ⟨fun e => by rw [e] at ha2; linarith [hc.right_three],
            fun e => by rw [e] at ha2; linarith [hc'.right_three]⟩
          have hzs : z ≠ s := fun e => by
            rcases (e ▸ hz).symm.eq_or_eq hadj hsp (by simpa [hmem] using (hmem.1 hend.1).1)
              with c | c
            · exact hne.2 c.symm
            · exact hps' c
          have hzs' : z ≠ s' := fun e => by
            rcases (e ▸ hz).symm.eq_or_eq hadj.symm hs'p'
              (by simpa [hmem] using (hmem.1 hend.1).2.1) with c | c
            · exact hne.1 c.symm
            · exact hp's c
          have hzR : z ∈ (R.erase s).erase s' := hmem.2 ⟨hzs', hzs, hz.spec.2.1⟩
          exact hz.restrict hend.1 hzR (hprod a hend.1 z hzR hz.spec.2.2.1)
        exact isEnd_of_adj_unique hp.left_mem fun x y hx hy =>
          hend.adj_unique (ha' x hx) (ha' y hy) }
  rcases (show ip v C a a = 2 ∨ ip v C b b = 2 by
      have := h.two_le a hpf.left_mem
      have := h.two_le b hpf.right_mem
      omega) with h2 | h2
  · obtain ⟨lX, hlX⟩ : ∃ l, (t' :: X).reverse = a :: l := List.head?_eq_some_iff.1 hheadX
    exact .inl ⟨f, a, b, grow hpf hnadj h2 (key h2) (by
      rw [hlX] at hrevX; exact hrevX.isEnd_head)⟩
  · obtain ⟨lY, hlY⟩ : ∃ l, (t :: Y).reverse = b :: l := List.head?_eq_some_iff.1 hheadY
    have hkey : 3 ≤ ip v C a a := by
      by_contra hlt
      linarith [key (by have := h.two_le a hpf.left_mem; omega), h2]
    exact .inl ⟨f, b, a, grow hpf.symm (fun x => hnadj x.symm) h2 hkey (by
      have := hrevX.symm
      rw [hlY] at this; exact this.isEnd_head)⟩

/-- **The possible moves.**  An irreducible configuration without bridges and of negative excess
is of type A or consists of two grown paths, or has a row undoing a growth or a heavy pair. -/
theorem exists_move (h : IsConfig v R C) (hirr : Irreducible v R C)
    (hnb : bridges v R C = ∅) (hneg : configExcess v R C < 0) :
    IsTypeA v R C ∨ IsTwoPaths v R C ∨ (∃ i s t, IsGrow v R C i s t) ∨
      ∃ i s t, IsHeavyPair v R C i s t := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hA, hP, hG, hD⟩ := hcon
  have hcharge : ∀ i ∈ C.filter (fun k => colSq v R k ≤ 2), ∃ s t j, Charge v R C i s t j := by
    intro i hi
    obtain ⟨hiC, hle⟩ := mem_filter.1 hi
    rcases colSq_le_two h hiC hle with ⟨u, hu, hu1, hu0⟩ | ⟨a, b, hp⟩
    · exact absurd (hirr.isTypeA h hiC hu hu1 hu0) hA
    have : ∃ s t, IsPairCol v R C i s t ∧ ip v C s s = 2 ∧ 3 ≤ ip v C t t := by
      have ha := h.two_le a hp.left_mem
      have hb := h.two_le b hp.right_mem
      by_cases ha3 : 3 ≤ ip v C a a
      · by_cases hb3 : 3 ≤ ip v C b b
        · exact absurd ⟨hp, ha3, hb3⟩ (hD i a b)
        · exact ⟨b, a, hp.symm, by omega, ha3⟩
      · by_cases hb3 : 3 ≤ ip v C b b
        · exact ⟨a, b, hp, by omega, hb3⟩
        · exact absurd (of_two_two h hirr hnb hp (by omega) (by omega))
            (by rintro (e | e); exacts [hA e, hP e])
    obtain ⟨s, t, hp, hs2, ht3⟩ := this
    obtain ⟨-, j, hj, hji, hsj, h0⟩ :=
      exists_other_of_ip_two hp.mem hs2 fun e => by simpa [e] using hp.left_sq
    refine ⟨s, t, j, hp, hs2, ht3, hj, hji, hsj, h0, ?_⟩
    by_contra hng
    push Not at hng
    exact hG i s t ⟨hp, hs2, ht3, hng.2, hng.1⟩
  choose! s t j hc using hcharge
  set L := C.filter fun k => colSq v R k ≤ 2 with hL
  have hmaps : ∀ i ∈ L, j i ∈ C := fun i hi => (hc i hi).col_mem
  have hrowinj : ∀ i ∈ L, ∀ i' ∈ L, j i = j i' → i ≠ i' → s i ≠ s i' :=
    fun i hi i' hi' hj hne e => by
      have h1 := (hc i hi).eq_zero_left i' (hc i' hi').mem hne.symm
        (hj ▸ (hc i' hi').col_ne.symm)
      have := (hc i' hi').left_sq
      rw [← e, h1] at this
      norm_num at this
  have hfib : ∀ k ∈ C, 2 < colSq v R k →
      ((L.filter fun i => j i = k).card : ℤ) ≤ colSq v R k - 3 := by
    intro k hk hk3
    have hcard : (L.filter fun i => j i = k).card ≤ 2 := by
      by_contra hgt
      obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := two_lt_card.1 (not_le.1 hgt)
      rw [mem_filter] at ha hb hc'
      have adj : ∀ x ∈ L, ∀ y ∈ L, j x = k → j y = k → x ≠ y → Adj v R C (s x) (s y) := by
        intro x hx y hy ex ey hxy
        have hsne := hrowinj x hx y hy (ex.trans ey.symm) hxy
        refine h.adj_of_ip_ne (hc x hx).left_mem (hc y hy).left_mem hsne ?_
        rw [(hc x hx).ip_eq, (hc x hx).eq_zero _ (hc y hy).left_mem hsne.symm fun e => by
          have := (hc y hy).left_two
          rw [e] at this
          linarith [(hc x hx).right_three], mul_zero, zero_add]
        exact mul_ne_zero (fun e => by simpa [e] using (hc x hx).col_sq) fun e => by
          have := (hc y hy).col_sq
          rw [ey, ← ex, e] at this
          norm_num at this
      have h1 := adj a ha.1 b hb.1 ha.2 hb.2 hab
      have h2 := adj a ha.1 c hc'.1 ha.2 hc'.2 hac
      have h3 := adj b hb.1 c hc'.1 hb.2 hc'.2 hbc
      rcases h1 with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases h2 with ⟨e', -⟩ | ⟨e', -⟩ <;>
        rcases h3 with ⟨e'', -⟩ | ⟨e'', -⟩ <;> omega
    rcases Nat.eq_zero_or_pos (L.filter fun i => j i = k).card with h0 | hpos
    · rw [h0]; push_cast; omega
    obtain ⟨a, ha⟩ := card_pos.1 hpos
    rw [mem_filter] at ha
    have h4 : 4 ≤ colSq v R k := ha.2 ▸ ((hc a ha.1).four_le h).1
    by_cases h5 : 5 ≤ colSq v R k
    · omega
    by_contra hgt
    have hone : 1 < (L.filter fun i => j i = k).card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hone
    rw [mem_filter] at hx hy
    have hs := hrowinj x hx.1 y hy.1 (hx.2.trans hy.2.symm) hxy
    have cx := hc x hx.1
    have cy := hc y hy.1
    rw [hx.2] at cx
    rw [hy.2] at cy
    exact (cx.move_of_two h cy hs hxy (by omega)).elim
      (fun ⟨i, a, b, e⟩ => hG i a b e) fun ⟨i, a, b, e⟩ => hD i a b e
  -- add up the squares of the columns
  have hkey : ∀ k ∈ C, ((L.filter fun i => j i = k).card : ℤ) - (if k ∈ L then 1 else 0) ≤
      colSq v R k - 3 := fun k hk => by
    by_cases hkL : k ∈ L
    · have h2 := (mem_filter.1 hkL).2
      rw [if_pos hkL, card_eq_zero.2 (eq_empty_of_forall_notMem fun i hi => ?_)]
      · have cc := hc k hkL
        have := sum_le_colSq (v := v) (T := {s k, t k}) (k := k)
          (by simp [insert_subset_iff, cc.left_mem, cc.right_mem] : _ ⊆ R)
        rw [sum_pair cc.ne, cc.left_sq, cc.right_sq] at this
        push_cast
        omega
      · rw [mem_filter] at hi
        have := hi.2 ▸ ((hc i hi.1).four_le h).1
        omega
    · rw [if_neg hkL, sub_zero]
      exact hfib k hk (not_le.1 fun hle => hkL (mem_filter.2 ⟨hk, hle⟩))
  have hsum := sum_le_sum hkey
  rw [sum_sub_distrib, ← configExcess_eq_sum_colSq h] at hsum
  have hcount : ∑ k ∈ C, ((L.filter fun i => j i = k).card : ℤ) = L.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise hmaps).symm
  have hind : ∑ k ∈ C, (if k ∈ L then (1 : ℤ) else 0) = L.card := by
    rw [sum_ite_mem, inter_eq_right.2 (filter_subset _ _), sum_const, nsmul_one]
  rw [hcount, hind] at hsum
  linarith

/-- A row `u` outside the halves of a new bridge, beside the removed row, with the only remaining
unit entry of that row: some row undoes a growth. -/
theorem exists_isGrow_of_bridge (h : IsConfig v R C) {i s t b k d x : ℕ} {X Y : List ℕ}
    {P : Finset ℕ} (hp : IsPairCol v R C i s t) (ht3 : 3 ≤ ip v C t t)
    (hnb : bridges v R C = ∅) (hb : IsBridge v (R.erase s) (C.erase i) b)
    (hB : IsBridged v (R.erase s) (C.erase i) b k X Y P) (hx : x ∈ X ++ Y)
    (hsx : Adj v R C s x) (hd : d ∈ C.erase i) (hdP : d ∉ P) (hsd : v s d * v s d = 1)
    (hsk : v s k * v s k = 1)
    (hrest : ∀ l ∈ C.erase i, l ∉ P → l ≠ d → v s l = 0) :
    ∃ i s t, IsGrow v R C i s t := by
  obtain ⟨-, htXY⟩ := hp.mem_halves h ht3 hnb hb hB
  have h' := hp.isConfig_drop h ht3
  have hb3 : 3 ≤ ip v (C.erase i) b b := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hh⟩ := hb
    exact hh
  have h'' := hB.isConfig_cut h' hb3
  have hbR := hB.bridge_mem_cut
  have hdC : d ∈ C.erase i \ P := mem_sdiff.2 ⟨hd, hdP⟩
  have hbR' : b ∈ R.erase s := (mem_sdiff.1 hbR).1
  obtain ⟨hbs, hbR0⟩ := mem_erase.1 hbR'
  have hbXY : b ∉ X ++ Y := (List.nodup_cons.1 hB.nodup).1
  have hbt : b ≠ t := fun e => hbXY (e ▸ htXY)
  have hnsb : ¬ Adj v R C s b := fun ha => by
    obtain ⟨-, -, l, q, hlq, hl, hq, -⟩ := hb
    rcases (hp.adj_drop_iff.1 hl).1.eq_or_eq (hp.adj_drop_iff.1 hq).1 ha.symm hlq with e | e
    · exact (mem_erase.1 hl.spec.2.1).1 e.symm
    · exact (mem_erase.1 hq.spec.2.1).1 e.symm
  have hsplit : ∀ y ∈ R.erase s \ (X ++ Y).toFinset,
      ip v C s y = v s k * v y k + v s d * v y d := fun y hy => by
    obtain ⟨hy', hyL⟩ := IsBridged.mem_cut.1 hy
    obtain ⟨hys, hyR⟩ := mem_erase.1 hy'
    have hyi : v y i = 0 := hp.eq_zero y hyR hys fun e => hyL (e ▸ htXY)
    have e1 : ip v (C.erase i) s y = ip v C s y := by
      rw [ip_erase hp.mem, hyi, mul_zero, sub_zero]
    rw [← e1, ip, ← sum_sdiff hB.subset, sum_eq_single d
        (fun l hl hld => by rw [hrest l (mem_sdiff.1 hl).1 (mem_sdiff.1 hl).2 hld, zero_mul])
        (fun hh => absurd hdC hh), add_comm]
    congr 1
    refine sum_eq_single k (fun l hl hlk => ?_) fun hh => absurd hB.col_mem hh
    by_cases hyb : y = b
    · rw [hyb, hB.zero_bridge l hl hlk, mul_zero]
    · rw [hB.zero_of_mem_cut hy hyb hl, mul_zero]
  have hbd : v b d * v b d = 1 := by
    have e := hsplit b hbR
    rw [h.ip_eq_zero_of_not_adj hp.left_mem hbR0 hbs.symm hnsb] at e
    have e' : v s d * v b d = -(v s k * v b k) := by linarith
    calc v b d * v b d = (v s d * v s d) * (v b d * v b d) := by rw [hsd, one_mul]
      _ = (v s d * v b d) * (v s d * v b d) := by ring
      _ = (v s k * v s k) * (v b k * v b k) := by rw [e']; ring
      _ = 1 := by rw [hsk, hB.col_sq, one_mul]
  have hval : ∀ y ∈ R.erase s \ (X ++ Y).toFinset, y ≠ b → ip v C s y = v s d * v y d :=
    fun y hy hyb => by
      rw [hsplit y hy, hB.zero_of_mem_cut hy hyb hB.col_mem, mul_zero, zero_add]
  have hbiso : ∀ y, ¬ Adj v (R.erase s \ (X ++ Y).toFinset) (C.erase i \ P) b y := fun y =>
    hB.not_adj_cut
  have hbend : IsEnd v (R.erase s \ (X ++ Y).toFinset) (C.erase i \ P) b :=
    isEnd_of_adj_unique hbR fun a _ ha _ => absurd ha (hbiso a)
  obtain ⟨u, hu, hsu⟩ : ∃ u ∈ R.erase s \ (X ++ Y).toFinset, Adj v R C s u := by
    by_contra hno
    push Not at hno
    have := (h''.col_single hdC hbR fun y hy hyb => by
      obtain ⟨hys, hyR⟩ := mem_erase.1 (mem_sdiff.1 hy).1
      have e := hval y hy hyb
      rw [h.ip_eq_zero_of_not_adj hp.left_mem hyR hys.symm (hno y hy)] at e
      exact (mul_eq_zero.1 e.symm).resolve_left fun e' => by simp [e'] at hsd).2 hbend
    rw [hB.ip_self_cut hbR, if_pos rfl, sq, hbd] at this
    omega
  have hub : u ≠ b := fun e => hnsb (e ▸ hsu)
  have hux : u ≠ x := fun e => (IsBridged.mem_cut.1 hu).2 (e ▸ hx)
  obtain ⟨hus, huR⟩ := mem_erase.1 (mem_sdiff.1 hu).1
  have hud : v u d * v u d = 1 := by
    have e := hval u hu hub
    rw [hsu.spec.2.2.2.1] at e
    calc v u d * v u d = (v s d * v s d) * (v u d * v u d) := by rw [hsd, one_mul]
      _ = (v s d * v u d) * (v s d * v u d) := by ring
      _ = 1 := by rw [← e]; ring
  have hpd : IsPairCol v (R.erase s \ (X ++ Y).toFinset) (C.erase i \ P) d b u :=
    ⟨hdC, hbR, hu, hub.symm, hbd, hud, fun y hy e1 e2 => by
      obtain ⟨hys, hyR⟩ := mem_erase.1 (mem_sdiff.1 hy).1
      have e := hval y hy e1
      rw [h.ip_eq_zero_of_not_adj hp.left_mem hyR hys.symm fun ha => ?_] at e
      · exact (mul_eq_zero.1 e.symm).resolve_left fun e' => by simp [e'] at hsd
      · rcases hsx.eq_or_eq hsu ha hux.symm with c | c
        · exact (IsBridged.mem_cut.1 hy).2 (c ▸ hx)
        · exact e2 c⟩
  have hprodc : ∀ y ∈ R.erase s \ (X ++ Y).toFinset, ∀ z ∈ R.erase s \ (X ++ Y).toFinset,
      y ≠ z → ip v (C.erase i \ P) y z = 0 ∨
        ip v (C.erase i \ P) y z = ip v (C.erase i) y z :=
    fun y hy z hz hyz => .inr (hB.ip_cut hy hz hyz)
  have hclb : Closed v (R.erase s \ (X ++ Y).toFinset) (C.erase i \ P) [b] := fun y hy z hz =>
    absurd (List.mem_singleton.1 hy ▸ hz) (hbiso z)
  obtain ⟨Xb, Yu, f, Q, hG⟩ := h''.exists_isGrown hpd hbend
    ((hp.isEnd_drop_of_adj hsu).restrict sdiff_subset hprodc hu)
    fun hs' => hub (List.mem_singleton.1
      (hclb.mem_of_samePath hs' (List.mem_singleton_self b)))
  have hXb : Xb = [] := by
    by_contra hne
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne
    have := hclb.mem_of_isChain hG.chain_left List.mem_cons_self (List.mem_singleton_self b) z
      (List.mem_cons_of_mem _ hz)
    rw [List.mem_singleton] at this
    exact (List.nodup_cons.1 (List.nodup_append.1 hG.nodup).1).1 (this ▸ hz)
  subst hXb
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1
    (mt List.getLast?_eq_none_iff.1 hG.right_ne_nil)
  have hfar := hG.far b rfl e he
  have heY : e ∈ u :: Yu := List.mem_of_getLast? he
  have heb : e ≠ b := hfar.ne.symm
  have he2 : ip v C e e = 2 := by
    have hw : ip v (C.erase i \ P) e e = 2 := by
      have := hG.grow.eq_replicate
      have hmem : ip v (C.erase i \ P) e e ∈ wts v (C.erase i \ P) (u :: Yu) :=
        List.mem_map_of_mem heY
      rw [this] at hmem
      exact List.eq_of_mem_replicate hmem
    rw [hB.ip_self_cut hfar.right_mem, if_neg heb, sub_zero,
      hp.ip_self_drop (mem_sdiff.1 hfar.right_mem).1, if_neg fun c : e = t =>
        (IsBridged.mem_cut.1 hfar.right_mem).2 (c ▸ htXY), sub_zero] at hw
    exact hw
  obtain ⟨hfd, hfC⟩ : f ≠ d ∧ f ∈ C.erase i \ P := ⟨hG.ne.symm, hfar.mem⟩
  have hsf : v s f = 0 := hrest f (mem_sdiff.1 hfC).1 (mem_sdiff.1 hfC).2 hfd
  obtain ⟨hfi, hfC0⟩ := mem_erase.1 (mem_sdiff.1 hfC).1
  obtain ⟨hes, heR⟩ := mem_erase.1 (mem_sdiff.1 hfar.right_mem).1
  have lift : ∀ z, Adj v R C e z → z ≠ s →
      Adj v (R.erase s \ (X ++ Y).toFinset) (C.erase i \ P) e z := fun z hz hzs => by
    have hz' := hp.adj_drop_iff.2 ⟨hz, hes, hzs⟩
    have heout : e ∉ b :: (X ++ Y) := by
      simp only [List.mem_cons, not_or]
      exact ⟨heb, (IsBridged.mem_cut.1 hfar.right_mem).2⟩
    have hzc : z ∈ R.erase s \ (X ++ Y).toFinset := IsBridged.mem_cut.2 ⟨hz'.spec.2.1,
      fun hm => heout (hB.closed z (List.mem_cons_of_mem _ hm) e hz'.symm)⟩
    exact hz'.restrict hfar.right_mem hzc (hB.ip_cut hfar.right_mem hzc hz.spec.2.2.1)
  refine ⟨f, e, b, { mem := hfC0, left_mem := heR, right_mem := hbR0, ne := heb,
                     left_sq := hfar.right_sq, right_sq := hfar.left_sq, eq_zero := ?_,
                     left_two := he2, right_three := ?_, isEnd := ?_, not_adj := ?_ }⟩
  · intro y hy e1 e2
    by_cases hys : y = s
    · exact hys ▸ hsf
    by_cases hyL : y ∈ X ++ Y
    · exact hB.zero_outside y hyL f (mem_sdiff.1 hfC).1 (mem_sdiff.1 hfC).2
    · exact hfar.eq_zero y (IsBridged.mem_cut.2 ⟨mem_erase.2 ⟨hys, hy⟩, hyL⟩) e2 e1
  · rw [hp.ip_self_drop hbR', if_neg hbt, sub_zero] at hb3
    exact hb3
  · refine isEnd_of_adj_unique heR fun y z hy hz => ?_
    have hrev := hG.symm.reverse
    obtain ⟨l, hl⟩ : ∃ l, (u :: Yu).reverse = e :: l :=
      List.head?_eq_some_iff.1 (by rwa [List.head?_reverse])
    rw [hl] at hrev
    by_cases hsadj : Adj v R C e s
    · -- then `e` is `u`, whose half is a single row
      have heu : e = u := (hsx.eq_or_eq hsu hsadj.symm hux.symm).resolve_left fun c =>
        (IsBridged.mem_cut.1 hfar.right_mem).2 (c ▸ hx)
      have hYu : Yu = [] := by
        by_contra hne
        have hnd := List.nodup_cons.1 (List.nodup_append.1 hG.nodup).2.1
        have hlast : Yu.getLast? = some u := by
          obtain ⟨a, m, rfl⟩ := List.exists_cons_of_ne_nil hne
          rw [List.getLast?_cons_cons] at he
          exact heu ▸ he
        exact hnd.1 (List.mem_of_getLast? hlast)
      have only : ∀ w, Adj v R C e w → w = s := fun w hw => by
        by_contra hws
        have := hG.closed_right e heY w (lift w hw hws)
        rw [hYu, List.mem_singleton] at this
        exact hw.spec.2.2.1 (heu.trans this.symm)
      rw [only y hy, only z hz]
    · exact hrev.isEnd_head.adj_unique
        (lift y hy fun c => hsadj (c ▸ hy)) (lift z hz fun c => hsadj (c ▸ hz))
  · intro ha
    exact hbiso e ((lift b ha hbs).symm)

/-- If removing a row of square three with its pair column creates a bridge, some row undoes a
growth. -/
theorem exists_isGrow_of_bridge_three (h : IsConfig v R C) {i s t b : ℕ}
    (hp : IsPairCol v R C i s t) (ht3 : 3 ≤ ip v C t t) (hs : ip v C s s = 3)
    (hnb : bridges v R C = ∅) (hb : IsBridge v (R.erase s) (C.erase i) b) :
    ∃ i s t, IsGrow v R C i s t := by
  obtain ⟨k, X, Y, P, hB⟩ := hb.exists_isBridged (hp.isConfig_drop h ht3)
  obtain ⟨hsk, htXY⟩ := hp.mem_halves h ht3 hnb hb hB
  have hkC := hB.subset hB.col_mem
  have e1 := ip_erase (v := v) hp.mem s s
  rw [hs, hp.left_sq] at e1
  have hsk2 : v s k * v s k ≤ 2 := by
    have := single_le_sum (f := fun l => v s l * v s l) (fun l _ => mul_self_nonneg _) hkC
    rw [← ip, e1] at this
    linarith
  have hsk1 := sq_eq_one_of_le_two hsk hsk2
  obtain ⟨-, d, hd, hdk, hsd, h0⟩ := exists_other_of_ip_two hkC (by rw [e1]; norm_num) hsk
  have hbR' : b ∈ R.erase s := hb.mem
  obtain ⟨hbs, hbR⟩ := mem_erase.1 hbR'
  have hbt : b ≠ t := fun e => (List.nodup_cons.1 hB.nodup).1 (e ▸ htXY)
  have hnsb : ¬ Adj v R C s b := fun ha => by
    obtain ⟨-, -, l, q, hlq, hl, hq, -⟩ := hb
    rcases (hp.adj_drop_iff.1 hl).1.eq_or_eq (hp.adj_drop_iff.1 hq).1 ha.symm hlq with e | e
    · exact (mem_erase.1 hl.spec.2.1).1 e.symm
    · exact (mem_erase.1 hq.spec.2.1).1 e.symm
  have hip : ∀ y ∈ R, y ≠ s → y ≠ t → ip v C s y = v s k * v y k + v s d * v y d :=
    fun y hy hys hyt => by
      have e2 : ip v (C.erase i) s y = ip v C s y := by
        rw [ip_erase hp.mem, hp.eq_zero y hy hys hyt, mul_zero, sub_zero]
      rw [← e2, ip, sum_eq_add k d hdk.symm (fun l hl hne => by rw [h0 l hl hne.1 hne.2, zero_mul])
        (fun hh => absurd hkC hh) (fun hh => absurd hd hh)]
  have hbk : v b k ≠ 0 := fun e => by simpa [e] using hB.col_sq
  have hdP : d ∉ P := fun hdP => by
    have e := hip b hbR hbs hbt
    rw [h.ip_eq_zero_of_not_adj hp.left_mem hbR hbs.symm hnsb,
      hB.zero_bridge d hdP hdk, mul_zero, add_zero] at e
    exact mul_ne_zero hsk hbk e.symm
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (mt List.head?_eq_none_iff.1 hB.left_ne_nil)
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1
    (mt List.head?_eq_none_iff.1 hB.symm.left_ne_nil)
  obtain ⟨hn1, hn2, -⟩ := hB.near a ha c hc
  have haX := List.mem_of_head? ha
  have hcY := List.mem_of_head? hc
  have hac : a ≠ c := (List.nodup_append.1 (List.nodup_cons.1 hB.nodup).2).2.2 a haX c hcY
  obtain ⟨z, hz, hzt, hzk⟩ : ∃ z ∈ X ++ Y, z ≠ t ∧ v z k ≠ 0 := by
    by_cases hat : a = t
    · exact ⟨c, List.mem_append_right _ hcY, fun e => hac (hat.trans e.symm),
        fun e => by simp [e] at hn2⟩
    · exact ⟨a, List.mem_append_left _ haX, hat, fun e => by simp [e] at hn1⟩
  obtain ⟨hzs, hzR⟩ := mem_erase.1 (hB.mem_rows z (List.mem_cons_of_mem _ hz))
  have hsz : Adj v R C s z := by
    refine h.adj_of_ip_ne hp.left_mem hzR hzs.symm ?_
    rw [hip z hzR hzs hzt, hB.zero_outside z hz d hd hdP, mul_zero, add_zero]
    exact mul_ne_zero hsk hzk
  exact exists_isGrow_of_bridge h hp ht3 hnb hb hB hz hsz hd hdP hsd hsk1 fun l hl hlP hld =>
    h0 l hl (fun e => hlP (e ▸ hB.col_mem)) hld

end Knot.SliceRibbon.Lisca
