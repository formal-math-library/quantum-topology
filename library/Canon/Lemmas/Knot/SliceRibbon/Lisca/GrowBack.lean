/-
Undoing the removal of an end of square two.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.LowLevel

/-!
# Undoing the removal of an end of square two

When a row `s` undoes a growth and the configuration left is not of type A, the second column `j`
of `s` becomes a column with two entries, in `t` and in the neighbour `u` of `s`, which becomes an
end.  So the configuration before is read off the columns of two entries of the one after.

## Main results

* `Knot.SliceRibbon.Lisca.IsGrow.exists_growBack`: the data above.
* `Knot.SliceRibbon.Lisca.IsStd.eq_head_or_last`: the ends of a single path.
-/

open Finset

namespace Knot.SliceRibbon.Lisca

variable {v : ℕ → ℕ → ℤ} {R C : Finset ℕ} {i s t j u : ℕ}

/-- The two rows of a column with two entries are determined. -/
theorem IsPairCol.eq_or_eq {k a b x : ℕ} (hp : IsPairCol v R C k a b) (hx : x ∈ R)
    (hne : v x k ≠ 0) : x = a ∨ x = b := by
  by_contra hcon
  push Not at hcon
  exact hne (hp.eq_zero x hx hcon.1 hcon.2)

/-- The entries of a column with two entries are not zero. -/
theorem IsPairCol.ne_zero {k a b : ℕ} (hp : IsPairCol v R C k a b) :
    v a k ≠ 0 ∧ v b k ≠ 0 :=
  ⟨fun e => by simpa [e] using hp.left_sq, fun e => by simpa [e] using hp.right_sq⟩

/-- Two descriptions of one column with two entries agree. -/
theorem IsPairCol.unique {k a b a' b' : ℕ} (hp : IsPairCol v R C k a b)
    (hp' : IsPairCol v R C k a' b') : a' = a ∧ b' = b ∨ a' = b ∧ b' = a := by
  have := hp.eq_or_eq hp'.left_mem hp'.ne_zero.1
  have := hp.eq_or_eq hp'.right_mem hp'.ne_zero.2
  have := hp'.ne
  omega

/-- An interior row of a path is no end. -/
theorem IsStd.not_isEnd {L M : List ℕ} {x : ℕ} (hZ : IsStd v R C (L ++ x :: M)) (hL : L ≠ [])
    (hM : M ≠ []) : ¬ IsEnd v R C x := fun he => by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (mt List.getLast?_eq_none_iff.1 hL)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (mt List.head?_eq_none_iff.1 hM)
  have hch := List.isChain_append.1 hZ.chain
  have hax := hch.2.2 a ha x rfl
  have hxb := (List.isChain_cons.1 hch.2.1).1 b hb
  exact (List.nodup_append.1 hZ.nodup).2.2 a (List.mem_of_getLast? ha) b
    (List.mem_cons_of_mem _ (List.mem_of_head? hb)) (he.adj_unique hax.symm hxb)

/-- The ends of a single path are its first and its last row. -/
theorem IsStd.eq_head_or_last {Z : List ℕ} (hZ : IsStd v R C Z) {x : ℕ} (hx : IsEnd v R C x) :
    Z.head? = some x ∨ Z.getLast? = some x := by
  obtain ⟨L, M, rfl⟩ := List.append_of_mem (List.mem_toFinset.1 (hZ.rows.symm ▸ hx.1))
  rcases eq_or_ne L [] with rfl | hL
  · exact .inl rfl
  rcases eq_or_ne M [] with rfl | hM
  · exact .inr (by simp)
  exact absurd hx (hZ.not_isEnd hL hM)

/-- The first row of a path is an end. -/
theorem IsStd.isEnd_head {x : ℕ} {l : List ℕ} (hZ : IsStd v R C (x :: l)) : IsEnd v R C x := by
  refine isEnd_of_adj_unique (hZ.rows ▸ List.mem_toFinset.2 List.mem_cons_self) fun a b ha hb => ?_
  have mem : ∀ z, Adj v R C x z → l.head? = some z := fun z hz => by
    refine hz.eq_head hZ.chain (List.nodup_cons.1 hZ.nodup).1 ?_
    have := List.mem_toFinset.1 (hZ.rows.symm ▸ hz.spec.2.1)
    exact (List.mem_cons.1 this).resolve_left hz.spec.2.2.1.symm
  exact Option.some.inj ((mem a ha).symm.trans (mem b hb))

/-- The last row of a path is an end. -/
theorem IsStd.isEnd_last {x : ℕ} {Z : List ℕ} (hZ : IsStd v R C Z) (hx : Z.getLast? = some x) :
    IsEnd v R C x := by
  obtain ⟨l, hl⟩ : ∃ l, Z.reverse = x :: l :=
    List.head?_eq_some_iff.1 (by rwa [List.head?_reverse])
  exact (hl ▸ hZ.reverse).isEnd_head

/-- In an irreducible configuration of two grown paths a column with two entries joins ends of
different paths. -/
theorem IsGrown.isPairCol_ends {g f : ℕ} {X Y : List ℕ} {P : Finset ℕ}
    (hG : IsGrown v R C g f X Y P) (h : IsConfig v R C) (hirr : Irreducible v R C) {k a b : ℕ}
    (hp : IsPairCol v R C k a b) :
    IsEnd v R C a ∧ IsEnd v R C b ∧
      ((a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X)) := by
  have hkP : k ∈ P := (hG.eq_of_irreducible h hirr).2.1.symm ▸ hp.mem
  have hkgf : k = g ∨ k = f := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hc, -⟩ := hG.other k hkP hcon.1 hcon.2
    have hsub : supp v R k ⊆ {a, b} := fun x hx => by
      obtain ⟨hx, hne⟩ := mem_supp.1 hx
      rcases hp.eq_or_eq hx hne with rfl | rfl <;> simp
    have := card_le_card hsub
    have := card_le_two (a := a) (b := b)
    omega
  have main : ∀ {g f : ℕ} {X Y : List ℕ}, IsGrown v R C g f X Y P → k = g →
      IsEnd v R C a ∧ IsEnd v R C b ∧ ((a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X)) := by
    intro g f X Y hG hk
    subst hk
    obtain ⟨x, X', rfl⟩ := List.exists_cons_of_ne_nil hG.left_ne_nil
    obtain ⟨y, Y', rfl⟩ := List.exists_cons_of_ne_nil hG.right_ne_nil
    have hx := hG.isEnd_head
    have hy := hG.symm.isEnd_head
    rcases (hG.near x rfl y rfl).unique hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy, .inl ⟨List.mem_cons_self, List.mem_cons_self⟩⟩
    · exact ⟨hy, hx, .inr ⟨List.mem_cons_self, List.mem_cons_self⟩⟩
  rcases hkgf with hk | hk
  · exact main hG hk
  · obtain ⟨ha, hb, hc⟩ := main hG.reverse hk
    exact ⟨ha, hb, by simpa using hc⟩

/-- The data left by a row `s` that undoes a growth: its other column `j` now has two entries, in
`t` and in the new end `u` beside `s`. -/
structure GrowBack (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (i s t j u : ℕ) : Prop
    extends IsGrow v R C i s t where
  /-- The second column after the removal. -/
  pair : IsPairCol v (R.erase s) (C.erase i) j u t
  /-- The removed row meets it. -/
  col_sq : v s j * v s j = 1
  /-- The removed row meets no further column. -/
  eq_zero_left : ∀ l ∈ C, l ≠ i → l ≠ j → v s l = 0
  /-- The neighbour of the removed row. -/
  adj : Adj v R C s u
  /-- The neighbour becomes an end. -/
  isEnd_new : IsEnd v (R.erase s) (C.erase i) u

/-- A row that undoes a growth gives these data unless what is left is of type A. -/
theorem IsGrow.exists_growBack (h : IsConfig v R C) (hirr : Irreducible v R C)
    (hg : IsGrow v R C i s t) (hA : ¬ IsTypeA v (R.erase s) (C.erase i)) :
    ∃ j u, GrowBack v R C i s t j u := by
  obtain ⟨j, hj, hji, hsj, htj, -, h0, hnb, hzero⟩ :=
    hg.toIsPairCol.exists_other h hg.left_two hg.not_adj
  have hjC : j ∈ C.erase i := mem_erase.2 ⟨hji, hj⟩
  obtain ⟨u, hu⟩ : ∃ u, Adj v R C s u := by
    by_contra hno
    push Not at hno
    exact hA ((hg.irreducible h hirr).isTypeA (hg.isConfig h) hjC hg.toIsPairCol.right_mem_drop
      htj fun r hr hrt => hzero r (mem_of_mem_erase hr) (mem_erase.1 hr).1 hrt (hno r))
  obtain ⟨hut, hm⟩ := hnb u hu
  have huj : v u j * v u j = 1 := by
    calc v u j * v u j = (v s j * v s j) * (v u j * v u j) := by rw [hsj, one_mul]
      _ = (v s j * v u j) * (v s j * v u j) := by ring
      _ = 1 := by rw [hm]; ring
  refine ⟨j, u, ⟨hg, ⟨hjC, mem_erase.2 ⟨hu.spec.2.2.1.symm, hu.spec.2.1⟩,
    hg.toIsPairCol.right_mem_drop, hut, huj, htj, fun r hr e1 e2 => ?_⟩, hsj, h0, hu,
    hg.toIsPairCol.isEnd_drop_of_adj hu⟩⟩
  exact hzero r (mem_of_mem_erase hr) (mem_erase.1 hr).1 e2 fun ha =>
    e1 (hg.isEnd.adj_unique ha hu)

namespace GrowBack

variable (hb : GrowBack v R C i s t j u)
include hb

/-- A column with two entries afterwards, other than `j`, has them before. -/
theorem lift {k a b : ℕ} (hp : IsPairCol v (R.erase s) (C.erase i) k a b) (hkj : k ≠ j) :
    IsPairCol v R C k a b := by
  obtain ⟨hki, hkC⟩ := mem_erase.1 hp.mem
  refine ⟨hkC, mem_of_mem_erase hp.left_mem, mem_of_mem_erase hp.right_mem, hp.ne, hp.left_sq,
    hp.right_sq, fun r hr e1 e2 => ?_⟩
  by_cases hrs : r = s
  · exact hrs ▸ hb.eq_zero_left k hkC hki hkj
  · exact hp.eq_zero r (mem_erase.2 ⟨hrs, hr⟩) e1 e2

/-- A column with two entries before is `i` or has them afterwards. -/
theorem pair_cases {k a b : ℕ} (hp : IsPairCol v R C k a b) :
    k = i ∨ k ≠ j ∧ a ≠ s ∧ b ≠ s ∧ IsPairCol v (R.erase s) (C.erase i) k a b := by
  refine or_iff_not_imp_left.2 fun hki => ?_
  have hkj : k ≠ j := by
    rintro rfl
    have h1 := hp.eq_or_eq hb.left_mem fun e => by simpa [e] using hb.col_sq
    have h2 := hp.eq_or_eq (mem_of_mem_erase hb.pair.left_mem) hb.pair.ne_zero.1
    have h3 := hp.eq_or_eq hb.right_mem hb.pair.ne_zero.2
    have := hb.pair.ne
    have := hb.adj.spec.2.2.1
    have := hb.toIsPairCol.ne
    omega
  have hsk := hb.eq_zero_left k hp.mem hki hkj
  have ha : a ≠ s := fun e => hp.ne_zero.1 (e ▸ hsk)
  have hb' : b ≠ s := fun e => hp.ne_zero.2 (e ▸ hsk)
  exact ⟨hkj, ha, hb', mem_erase.2 ⟨hki, hp.mem⟩, mem_erase.2 ⟨ha, hp.left_mem⟩,
    mem_erase.2 ⟨hb', hp.right_mem⟩, hp.ne, hp.left_sq, hp.right_sq,
    fun r hr => hp.eq_zero r (mem_of_mem_erase hr)⟩

/-- The squares before. -/
theorem weight {x : ℕ} (hx : x ∈ R.erase s) :
    ip v C x x = ip v (C.erase i) x x + if x = t then 1 else 0 := by
  rw [hb.toIsPairCol.ip_self_drop hx, sub_add_cancel]

/-- An end afterwards that is not beside `s` is an end before. -/
theorem isEnd_of_drop {x : ℕ} (hx : IsEnd v (R.erase s) (C.erase i) x) (hxu : x ≠ u) :
    IsEnd v R C x := by
  obtain ⟨hxs, hxR⟩ := mem_erase.1 hx.1
  have hns : ∀ y, Adj v R C x y → y ≠ s := fun y hy e =>
    hxu (hb.isEnd.adj_unique (e ▸ hy).symm hb.adj)
  exact isEnd_of_adj_unique hxR fun a b ha hb' =>
    hx.adj_unique (hb.toIsPairCol.adj_drop_iff.2 ⟨ha, hxs, hns a ha⟩)
      (hb.toIsPairCol.adj_drop_iff.2 ⟨hb', hxs, hns b hb'⟩)

/-- The path before, when `u` is the first row of the path afterwards. -/
theorem isStd_cons {Z : List ℕ} (hZ : IsStd v (R.erase s) (C.erase i) Z)
    (hu : Z.head? = some u) : IsStd v R C (s :: Z) := by
  refine ⟨List.isChain_cons.2 ⟨fun y hy => ?_,
    hZ.chain.imp fun _ _ ha => (hb.toIsPairCol.adj_drop_iff.1 ha).1⟩,
    List.nodup_cons.2 ⟨fun hm => ?_, hZ.nodup⟩, ?_⟩
  · rw [hu, Option.mem_some_iff] at hy
    exact hy ▸ hb.adj
  · have := hZ.rows ▸ List.mem_toFinset.2 hm
    exact (mem_erase.1 this).1 rfl
  · rw [List.toFinset_cons, hZ.rows, insert_erase hb.left_mem]

/-- The path before, when `u` is the last row of the path afterwards. -/
theorem isStd_concat {Z : List ℕ} (hZ : IsStd v (R.erase s) (C.erase i) Z)
    (hu : Z.getLast? = some u) : IsStd v R C (Z ++ [s]) := by
  have := (hb.isStd_cons hZ.reverse (by rwa [List.head?_reverse])).reverse
  simpa using this

end GrowBack

end Knot.SliceRibbon.Lisca
