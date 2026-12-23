/-
Removing a row with a column of two unit entries.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Cut

/-!
# Removing a row with a column of two entries

If a column has two unit entries, in `s` and `t`, removing the column with the row `s` keeps all
products and takes one from the square of `t`.  When `s` is an end of square two, not beside `t`,
the excess is kept and no bridge appears; when both squares are at least three, the configuration
stays irreducible and at most one bridge appears.

## Main results

* `Knot.SliceRibbon.Lisca.IsGrow`: the first kind of removal, undoing the growth of a string.
* `Knot.SliceRibbon.Lisca.IsPairCol.irreducible_drop`, `IsPairCol.card_bridges_drop`.
-/

open Finset

namespace Knot.SliceRibbon.Lisca

variable {v : ℕ → ℕ → ℤ} {R C : Finset ℕ} {i s t : ℕ}

namespace IsPairCol

variable (hp : IsPairCol v R C i s t)
include hp

/-- The products of the remaining rows are kept. -/
theorem ip_drop {x y : ℕ} (hx : x ∈ R.erase s) (hy : y ∈ R.erase s) (hxy : x ≠ y) :
    ip v (C.erase i) x y = ip v C x y := by
  rw [ip_erase hp.mem]
  by_cases hxt : x = t
  · rw [hp.eq_zero y (mem_of_mem_erase hy) (mem_erase.1 hy).1 (hxt ▸ hxy.symm), mul_zero,
      sub_zero]
  · rw [hp.eq_zero x (mem_of_mem_erase hx) (mem_erase.1 hx).1 hxt, zero_mul, sub_zero]

/-- The squares of the remaining rows. -/
theorem ip_self_drop {x : ℕ} (hx : x ∈ R.erase s) :
    ip v (C.erase i) x x = ip v C x x - if x = t then 1 else 0 := by
  rw [ip_erase hp.mem]
  split_ifs with hxt
  · rw [hxt, hp.right_sq]
  · rw [hp.eq_zero x (mem_of_mem_erase hx) (mem_erase.1 hx).1 hxt, zero_mul]

/-- The removal keeps products, as needed to restrict. -/
theorem prod_drop : ∀ x ∈ R.erase s, ∀ y ∈ R.erase s, x ≠ y →
    ip v (C.erase i) x y = 0 ∨ ip v (C.erase i) x y = ip v C x y :=
  fun _ hx _ hy hxy => .inr (hp.ip_drop hx hy hxy)

/-- The row that loses one is left by the removal. -/
theorem right_mem_drop : t ∈ R.erase s :=
  mem_erase.2 ⟨hp.ne.symm, hp.right_mem⟩

/-- The removal leaves a configuration when the square of `t` is at least three. -/
theorem isConfig_drop (h : IsConfig v R C) (h3 : 3 ≤ ip v C t t) :
    IsConfig v (R.erase s) (C.erase i) := by
  refine h.restrict (erase_subset _ _)
    (by rw [card_erase_of_mem hp.left_mem, card_erase_of_mem hp.mem, h.card_eq])
    (fun x hx => ?_) hp.prod_drop
  rw [hp.ip_self_drop hx]
  have := h.two_le x (mem_of_mem_erase hx)
  split_ifs with e
  · subst e; omega
  · omega

/-- Neighbours after the removal. -/
theorem adj_drop_iff {x y : ℕ} :
    Adj v (R.erase s) (C.erase i) x y ↔ Adj v R C x y ∧ x ≠ s ∧ y ≠ s := by
  constructor
  · exact fun ha => ⟨ha.of_restrict (erase_subset _ _) hp.prod_drop,
      (mem_erase.1 ha.spec.1).1, (mem_erase.1 ha.spec.2.1).1⟩
  · rintro ⟨ha, hx, hy⟩
    have mx := mem_erase.2 ⟨hx, ha.spec.1⟩
    have my := mem_erase.2 ⟨hy, ha.spec.2.1⟩
    exact ha.restrict mx my (hp.ip_drop mx my ha.spec.2.2.1)

/-- A neighbour of the removed row becomes an end. -/
theorem isEnd_drop_of_adj {x : ℕ} (hx : Adj v R C s x) :
    IsEnd v (R.erase s) (C.erase i) x := by
  refine isEnd_of_adj_unique (mem_erase.2 ⟨hx.spec.2.2.1.symm, hx.spec.2.1⟩) fun a b ha hb => ?_
  rw [hp.adj_drop_iff] at ha hb
  rcases hx.symm.eq_or_eq ha.1 hb.1 ha.2.2.symm with e | e
  · exact absurd e hb.2.2
  · exact e.symm

/-- The excess after the removal. -/
theorem configExcess_drop :
    configExcess v (R.erase s) (C.erase i) = configExcess v R C - (ip v C s s - 3) - 1 := by
  simp only [configExcess]
  rw [sum_congr rfl fun x hx => show ip v (C.erase i) x x - 3 =
      (ip v C x x - 3) - if x = t then 1 else 0 by rw [hp.ip_self_drop hx]; ring,
    sum_sub_distrib, sum_ite_eq', if_pos hp.right_mem_drop, sum_erase_eq_sub hp.left_mem]

/-- A bridge after the removal comes from one before, unless the removed row meets its column. -/
theorem isBridge_of_drop {b k l q : ℕ} (hk : k ∈ C.erase i) (hlq : l ≠ q)
    (hl : Adj v (R.erase s) (C.erase i) b l) (hq : Adj v (R.erase s) (C.erase i) b q)
    (h0 : ∀ x ∈ R.erase s, x ≠ l → x ≠ b → x ≠ q → v x k = 0)
    (h1 : v l k * v b k = -1) (h2 : v b k * v q k = -1) (h3 : 3 ≤ ip v (C.erase i) b b)
    (hsk : v s k = 0) : IsBridge v R C b := by
  refine ⟨k, mem_of_mem_erase hk, l, q, hlq, (hp.adj_drop_iff.1 hl).1, (hp.adj_drop_iff.1 hq).1,
    fun x hx e1 e2 e3 => ?_, h1, h2, ?_⟩
  · by_cases hxs : x = s
    · exact hxs ▸ hsk
    · exact h0 x (mem_erase.2 ⟨hxs, hx⟩) e1 e2 e3
  · rw [hp.ip_self_drop hl.spec.1] at h3
    split_ifs at h3 <;> omega

/-- Without bridges before the removal, the removed row meets the column of a new bridge, and
`t` lies on the halves of its path. -/
theorem mem_halves (h : IsConfig v R C) (h3 : 3 ≤ ip v C t t) (hnb : bridges v R C = ∅)
    {b k : ℕ} {X Y : List ℕ} {P : Finset ℕ}
    (hb : IsBridge v (R.erase s) (C.erase i) b)
    (hB : IsBridged v (R.erase s) (C.erase i) b k X Y P) :
    v s k ≠ 0 ∧ t ∈ X ++ Y := by
  have h' := hp.isConfig_drop h h3
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (mt List.head?_eq_none_iff.1 hB.left_ne_nil)
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1
    (mt List.head?_eq_none_iff.1 hB.symm.left_ne_nil)
  obtain ⟨hn1, hn2, hn0⟩ := hB.near a ha c hc
  have hal : Adj v (R.erase s) (C.erase i) b a := (List.isChain_cons.1 hB.chain_left).1 a ha
  have hcl : Adj v (R.erase s) (C.erase i) b c := (List.isChain_cons.1 hB.chain_right).1 c hc
  have hnd := List.nodup_cons.1 hB.nodup
  have hac : a ≠ c := (List.nodup_append.1 hnd.2).2.2 a (List.mem_of_head? ha) c
    (List.mem_of_head? hc)
  have hb3 : 3 ≤ ip v (C.erase i) b b := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hh⟩ := hb
    exact hh
  have hkC := hB.subset hB.col_mem
  have hsk : v s k ≠ 0 := fun hsk => by
    have := mem_bridges.2 (hp.isBridge_of_drop hkC hac hal hcl hn0 hn1 hn2 hb3 hsk)
    simp [hnb] at this
  refine ⟨hsk, ?_⟩
  by_contra ht
  -- the halves with their columns form a configuration in which `s` meets at most one end
  have hL : (X ++ Y).toFinset ⊆ R.erase s := fun x hx =>
    hB.mem_rows x (List.mem_cons_of_mem _ (List.mem_toFinset.1 hx))
  have hout : ∀ x ∈ (X ++ Y).toFinset, ∀ y, ip v P x y = ip v (C.erase i) x y := fun x hx y =>
    ip_eq_of_subset hB.subset fun j hj hj' =>
      hB.zero_outside x (List.mem_toFinset.1 hx) j hj hj'
  have hsub : IsConfig v (X ++ Y).toFinset P := h'.restrict hL
    (by rw [List.toFinset_card_of_nodup hnd.2, List.length_append, hB.card_eq])
    (fun x hx => by rw [hout x hx]; exact h'.two_le x (hL hx))
    fun x hx y _ _ => .inr (hout x hx y)
  have hdot : ∀ x ∈ (X ++ Y).toFinset, dot v P (v s) x = ip v C s x := fun x hx => by
    obtain ⟨hxs, hxR⟩ := mem_erase.1 (hL hx)
    have hxt : x ≠ t := fun e => ht (e ▸ List.mem_toFinset.1 hx)
    rw [dot, ← ip, ip_comm, hout x hx, ip_erase hp.mem,
      hp.eq_zero x hxR hxs hxt, zero_mul, sub_zero, ip_comm]
  by_cases hex : ∃ x ∈ (X ++ Y).toFinset, Adj v R C s x
  · obtain ⟨x, hx, hsx⟩ := hex
    have hside : ∀ z ∈ X ++ Y, (z < s ↔ b < s) := fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · exact lt_iff_lt_of_isChain hB.chain_left
          (fun hm => (mem_erase.1 (hB.mem_rows s (List.mem_cons.1 hm |>.elim (fun e => by simp [e])
            fun hm => by simp [hm]))).1 rfl) z (List.mem_cons_of_mem _ hz) b List.mem_cons_self
      · exact lt_iff_lt_of_isChain hB.chain_right
          (fun hm => (mem_erase.1 (hB.mem_rows s (List.mem_cons.1 hm |>.elim (fun e => by simp [e])
            fun hm => by simp [hm]))).1 rfl) z (List.mem_cons_of_mem _ hz) b List.mem_cons_self
    have hend : IsEnd v (X ++ Y).toFinset P x := (hp.isEnd_drop_of_adj hsx).restrict hL
      (fun z hz y _ _ => .inr (hout z hz y)) hx
    have h0 : ∀ z ∈ (X ++ Y).toFinset, z ≠ x → dot v P (v s) z = 0 := fun z hz hzx => by
      obtain ⟨hzs, hzR⟩ := mem_erase.1 (hL hz)
      rw [hdot z hz, h.ip_eq_zero_of_not_adj hp.left_mem hzR hzs.symm]
      intro hsz
      have e1 := hside z (List.mem_toFinset.1 hz)
      have e2 := hside x (List.mem_toFinset.1 hx)
      rcases hsz with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases hsx with ⟨e', -⟩ | ⟨e', -⟩ <;> omega
    have hd : dot v P (v s) x ^ 2 + 1 ≤ ip v P x x := by
      rw [hdot x hx, hsx.spec.2.2.2.1]
      have := hsub.two_le x hx
      omega
    exact hsk (hsub.eq_zero_of_single hx h0 (.inr ⟨hend, hd⟩) k hB.col_mem)
  · push Not at hex
    refine hsk (hsub.eq_zero_of_ip (fun x hx => ?_) k hB.col_mem)
    obtain ⟨hxs, hxR⟩ := mem_erase.1 (hL hx)
    exact (hdot x hx).trans (h.ip_eq_zero_of_not_adj hp.left_mem hxR hxs.symm (hex x hx))

/-- The removal creates at most one bridge. -/
theorem card_bridges_drop (h : IsConfig v R C) (h3 : 3 ≤ ip v C t t)
    (hnb : bridges v R C = ∅) : (bridges v (R.erase s) (C.erase i)).card ≤ 1 := by
  refine card_le_one.2 fun b hb b' hb' => ?_
  rw [mem_bridges] at hb hb'
  have h' := hp.isConfig_drop h h3
  obtain ⟨k, X, Y, P, hB⟩ := hb.exists_isBridged h'
  obtain ⟨k', X', Y', P', hB'⟩ := hb'.exists_isBridged h'
  have ht := (hp.mem_halves h h3 hnb hb hB).2
  have ht' := List.mem_cons_of_mem b' (hp.mem_halves h h3 hnb hb' hB').2
  have hbm : b ∈ b' :: (X' ++ Y') := by
    rcases List.mem_append.1 ht with ht | ht
    · exact hB'.closed.mem_of_isChain hB.chain_left (List.mem_cons_of_mem _ ht) ht' b
        List.mem_cons_self
    · exact hB'.closed.mem_of_isChain hB.chain_right (List.mem_cons_of_mem _ ht) ht' b
        List.mem_cons_self
  exact hB'.eq_of_isBridge hbm hb

/-- The removal keeps irreducibility when the removed row is not a bridge. -/
theorem irreducible_drop (h : IsConfig v R C) (hirr : Irreducible v R C)
    (h3 : 3 ≤ ip v C t t) (hs3 : 3 ≤ ip v C s s) (hnb : ¬ IsBridge v R C s) :
    Irreducible v (R.erase s) (C.erase i) := by
  classical
  intro T hT hne hcl
  by_contra hTne
  have h' := hp.isConfig_drop h h3
  -- one of `T` and its complement avoids `t`
  obtain ⟨U, hU, hUne, htU, hUcl⟩ : ∃ U ⊆ R.erase s, U.Nonempty ∧ t ∉ U ∧
      ∀ x ∈ U, ∀ y ∈ R.erase s, ∀ j ∈ C.erase i, v x j ≠ 0 → v y j ≠ 0 → y ∈ U := by
    by_cases htT : t ∈ T
    · refine ⟨(R.erase s) \ T, sdiff_subset, ?_, fun hm => (mem_sdiff.1 hm).2 htT, ?_⟩
      · rw [sdiff_nonempty]
        exact fun hh => hTne (subset_antisymm hT hh)
      · intro x hx y hy j hj hxj hyj
        obtain ⟨hx, hxT⟩ := mem_sdiff.1 hx
        exact mem_sdiff.2 ⟨hy, fun hyT => hxT (hcl y hyT x hx j hj hyj hxj)⟩
    · exact ⟨T, hT, hne, htT, hcl⟩
  set w : ℕ → ℤ := fun j => if ∃ u ∈ U, v u j ≠ 0 then v s j else 0 with hw
  obtain ⟨j, hj, hwj⟩ : ∃ j ∈ C.erase i, w j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hUR : U = R := by
      refine hirr U (hU.trans (erase_subset _ _)) hUne fun x hx y hy j hj hxj hyj => ?_
      have hji : j ≠ i := by
        rintro rfl
        exact hxj (hp.eq_zero x (mem_of_mem_erase (hU hx)) (mem_erase.1 (hU hx)).1
          fun e => htU (e ▸ hx))
      by_cases hys : y = s
      · subst hys
        have := hcon j (mem_erase.2 ⟨hji, hj⟩)
        rw [hw] at this
        simp only [if_pos (show ∃ u ∈ U, v u j ≠ 0 from ⟨x, hx, hxj⟩)] at this
        exact absurd this hyj
      · exact hUcl x hx y (mem_erase.2 ⟨hys, hy⟩) j (mem_erase.2 ⟨hji, hj⟩) hxj hyj
    exact (mem_erase.1 (hU (hUR ▸ hp.left_mem : s ∈ U))).1 rfl
  have hdotU : ∀ x ∈ U, dot v (C.erase i) w x = ip v C s x := fun x hx => by
    obtain ⟨hxs, hxR⟩ := mem_erase.1 (hU hx)
    have hxi : v x i = 0 := hp.eq_zero x hxR hxs fun e => htU (e ▸ hx)
    calc dot v (C.erase i) w x = ip v (C.erase i) s x := sum_congr rfl fun l _ => by
          by_cases hxl : v x l = 0
          · rw [hxl, mul_zero, mul_zero]
          · simp only [hw, if_pos (show ∃ u ∈ U, v u l ≠ 0 from ⟨x, hx, hxl⟩)]
      _ = ip v C s x := by rw [ip_erase hp.mem, hxi, mul_zero, sub_zero]
  have hdot0 : ∀ x ∈ R.erase s, x ∉ U → dot v (C.erase i) w x = 0 := fun x hx hxU =>
    sum_eq_zero fun l hl => by
      simp only [hw]
      split_ifs with hl'
      · obtain ⟨u, hu, hul⟩ := hl'
        rw [show v x l = 0 from by_contra fun hxl => hxU (hUcl u hu x hx l hl hul hxl), mul_zero]
      · rw [zero_mul]
  have hzero : ∀ x ∈ R.erase s, (x ∈ U → ¬ Adj v R C s x) → dot v (C.erase i) w x = 0 :=
    fun x hx hno => by
      by_cases hxU : x ∈ U
      · rw [hdotU x hxU]
        exact h.ip_eq_zero_of_not_adj hp.left_mem (mem_of_mem_erase hx)
          (mem_erase.1 hx).1.symm (hno hxU)
      · exact hdot0 x hx hxU
  by_cases hex : ∃ p ∈ U, Adj v R C s p
  swap
  · push Not at hex
    exact hwj (h'.eq_zero_of_ip (fun x hx => hzero x hx fun hxU => hex x hxU) j hj)
  obtain ⟨p, hpU, hsp⟩ := hex
  by_cases hex2 : ∃ q ∈ U, q ≠ p ∧ Adj v R C s q
  swap
  · push Not at hex2
    refine hwj (h'.eq_zero_of_single (hU hpU)
      (fun x hx hxp => hzero x hx fun hxU => hex2 x hxU hxp)
      (.inr ⟨hp.isEnd_drop_of_adj hsp, ?_⟩) j hj)
    rw [hdotU p hpU, hsp.spec.2.2.2.1]
    have := h'.two_le p (hU hpU)
    omega
  obtain ⟨q, hqU, hqp, hsq⟩ := hex2
  have hdp : dot v (C.erase i) w p = -1 := (hdotU p hpU).trans hsp.spec.2.2.2.1
  have hdq : dot v (C.erase i) w q = -1 := (hdotU q hqU).trans hsq.spec.2.2.2.1
  have h0 : ∀ x ∈ R.erase s, x ≠ p → x ≠ q → dot v (C.erase i) w x = 0 := fun x hx e1 e2 =>
    hzero x hx fun _ ha => (hsp.eq_or_eq hsq ha hqp.symm).elim e1 e2
  have hsep : ¬ SamePath v (R.erase s) (C.erase i) p q := fun hs' => by
    have hlink := hs' s
      (by rcases hsp with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases hsq with ⟨e', -⟩ | ⟨e', -⟩ <;> omega)
      (by rcases hsp with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases hsq with ⟨e', -⟩ | ⟨e', -⟩ <;> omega)
    exact (mem_erase.1 hlink.1).1 rfl
  have hlt2 : ∑ l ∈ C.erase i, w l ^ 2 < 2 := by
    rcases lt_or_gt_of_ne hqp with hlt | hlt
    · exact h'.sq_lt_two_of_pair (hp.isEnd_drop_of_adj hsq) (hp.isEnd_drop_of_adj hsp) hlt
        (fun hs' => hsep hs'.symm) (fun x hx a b => h0 x hx b a) (by rw [hdq]; norm_num)
        (by rw [hdp]; norm_num) ⟨j, hj, hwj⟩
    · exact h'.sq_lt_two_of_pair (hp.isEnd_drop_of_adj hsp) (hp.isEnd_drop_of_adj hsq) hlt
        hsep h0 (by rw [hdp]; norm_num) (by rw [hdq]; norm_num) ⟨j, hj, hwj⟩
  have hsplit := add_sum_erase (C.erase i) (fun l => w l ^ 2) hj
  have hjsq : 1 ≤ w j ^ 2 := by
    rw [sq]
    rcases lt_or_gt_of_ne hwj with e | e <;> nlinarith
  have hrest : ∀ l ∈ C.erase i, l ≠ j → w l = 0 := fun l hl hlj => by
    have hle : w l ^ 2 ≤ ∑ l ∈ (C.erase i).erase j, w l ^ 2 :=
      single_le_sum (fun l _ => sq_nonneg (w l)) (mem_erase.2 ⟨hlj, hl⟩)
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by omega) (sq_nonneg _))
  have hdj : ∀ x, dot v (C.erase i) w x = w j * v x j := fun x =>
    sum_eq_single j (fun l hl hlj => by rw [hrest l hl hlj, zero_mul]) fun hh => absurd hj hh
  obtain ⟨u, huU, huj⟩ : ∃ u ∈ U, v u j ≠ 0 := by
    by_contra hcon
    exact hwj (by simp only [hw, if_neg hcon])
  have hwv : w j = v s j := by simp only [hw, if_pos (show ∃ u ∈ U, v u j ≠ 0 from ⟨u, huU, huj⟩)]
  refine hnb ⟨j, mem_of_mem_erase hj, p, q, hqp.symm, hsp, hsq, fun x hx e1 e2 e3 => ?_,
    ?_, ?_, hs3⟩
  · have hx' : x ∈ R.erase s := mem_erase.2 ⟨e2, hx⟩
    by_cases hxU : x ∈ U
    · have := h0 x hx' e1 e3
      rw [hdj] at this
      exact (mul_eq_zero.1 this).resolve_left hwj
    · exact by_contra fun hxj => hxU (hUcl u huU x hx' j hj huj hxj)
  · rw [mul_comm, ← hwv, ← hdj, hdp]
  · rw [← hwv, ← hdj, hdq]

end IsPairCol

/-- A row `s` of square two at the end of its path, sharing a column with a single row `t`, of
square at least three and not beside it. -/
structure IsGrow (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (i s t : ℕ) : Prop
    extends IsPairCol v R C i s t where
  /-- The removed row has square two. -/
  left_two : ip v C s s = 2
  /-- The other row has square at least three. -/
  right_three : 3 ≤ ip v C t t
  /-- The removed row is an end. -/
  isEnd : IsEnd v R C s
  /-- The two rows are not neighbours. -/
  not_adj : ¬ Adj v R C s t

namespace IsGrow

variable (hg : IsGrow v R C i s t)
include hg

/-- The removal leaves a configuration. -/
theorem isConfig (h : IsConfig v R C) : IsConfig v (R.erase s) (C.erase i) :=
  hg.toIsPairCol.isConfig_drop h hg.right_three

/-- The removal keeps the excess. -/
theorem configExcess : configExcess v (R.erase s) (C.erase i) =
    Knot.SliceRibbon.Lisca.configExcess v R C := by
  rw [hg.toIsPairCol.configExcess_drop, hg.left_two]
  ring

/-- The removal keeps irreducibility. -/
theorem irreducible (h : IsConfig v R C) (hirr : Irreducible v R C) :
    Irreducible v (R.erase s) (C.erase i) := by
  obtain ⟨j, hj, hji, hsj, htj, -, h0, -⟩ :=
    hg.toIsPairCol.exists_other h hg.left_two hg.not_adj
  intro T hT hne hcl
  have hjC : j ∈ C.erase i := mem_erase.2 ⟨hji, hj⟩
  have htj0 : v t j ≠ 0 := fun e => by simp [e] at htj
  have hT' : ∀ x ∈ T, x ≠ s ∧ x ∈ R := fun x hx => mem_erase.1 (hT hx)
  by_cases htT : t ∈ T
  · have hR : insert s T = R := by
      refine hirr _ (insert_subset hg.left_mem fun x hx => (hT' x hx).2) (insert_nonempty _ _)
        fun x hx y hy k hk hxk hyk => ?_
      by_cases hys : y = s
      · exact mem_insert.2 (.inl hys)
      refine mem_insert_of_mem ?_
      by_cases hki : k = i
      · have hyt : y = t := by_contra fun e => hyk (hki ▸ hg.eq_zero y hy hys e)
        exact hyt ▸ htT
      rcases mem_insert.1 hx with rfl | hx
      · have hkj : k = j := by_contra fun e => hxk (h0 k hk hki e)
        exact hcl t htT y (mem_erase.2 ⟨hys, hy⟩) j hjC htj0 (hkj ▸ hyk)
      · exact hcl x hx y (mem_erase.2 ⟨hys, hy⟩) k (mem_erase.2 ⟨hki, hk⟩) hxk hyk
    rw [← hR, erase_insert fun hs => (hT' s hs).1 rfl]
  · have hR : T = R := by
      refine hirr _ (fun x hx => (hT' x hx).2) hne fun x hx y hy k hk hxk hyk => ?_
      have hki : k ≠ i := by
        rintro rfl
        exact hxk (hg.eq_zero x (hT' x hx).2 (hT' x hx).1 fun e => htT (e ▸ hx))
      by_cases hys : y = s
      · have hkj : k = j := by_contra fun e => hyk (hys ▸ h0 k hk hki e)
        exact absurd
          (hcl x hx t hg.toIsPairCol.right_mem_drop j hjC (hkj ▸ hxk) htj0) htT
      · exact hcl x hx y (mem_erase.2 ⟨hys, hy⟩) k (mem_erase.2 ⟨hki, hk⟩) hxk hyk
    exact absurd rfl (hT' s (hR ▸ hg.left_mem)).1

/-- The removal creates no bridge. -/
theorem bridges_eq_empty (h : IsConfig v R C) (hnb : bridges v R C = ∅) :
    bridges v (R.erase s) (C.erase i) = ∅ := by
  obtain ⟨j, -, -, -, -, -, h0, -, hz'⟩ :=
    hg.toIsPairCol.exists_other h hg.left_two hg.not_adj
  refine eq_empty_of_forall_notMem fun b hb => ?_
  obtain ⟨k, hk, l, q, hlq, hl, hq, hz, h1, h2, h3⟩ := mem_bridges.1 hb
  by_cases hsk : v s k = 0
  · have := mem_bridges.2 (hg.toIsPairCol.isBridge_of_drop hk hlq hl hq hz h1 h2 h3 hsk)
    simp [hnb] at this
  obtain ⟨hki, hkC⟩ := mem_erase.1 hk
  obtain rfl : k = j := by_contra fun e => hsk (h0 k hkC hki e)
  -- the column of a bridge meets three rows; only `t` and one neighbour of `s` are left
  have hex : ∀ x, x ∈ R.erase s → v x k ≠ 0 → x = t ∨ Adj v R C s x := fun x hx hxk => by
    obtain ⟨hxs, hxR⟩ := mem_erase.1 hx
    by_contra hcon
    push Not at hcon
    exact hxk (hz' x hxR hxs hcon.1 hcon.2)
  have e1 := hex b hl.spec.1 fun e => by simp [e] at h1
  have e2 := hex l hl.spec.2.1 fun e => by simp [e] at h1
  have e3 := hex q hq.spec.2.1 fun e => by simp [e] at h2
  have hbl := hl.spec.2.2.1
  have hbq := hq.spec.2.2.1
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3
  all_goals first
    | omega
    | (have := hg.isEnd.adj_unique e1 e2; omega)
    | (have := hg.isEnd.adj_unique e1 e3; omega)
    | (have := hg.isEnd.adj_unique e2 e3; omega)

end IsGrow

end Knot.SliceRibbon.Lisca
