/-
The lowest levels of irreducible configurations.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Moves

/-!
# The lowest levels

The level of a configuration is its excess plus the number of its bridges.  Cutting off the path
of a bridge keeps the level, undoing a growth keeps it, and removing a heavy pair does not raise
it.  So the level of an irreducible configuration is at least `-3`, with equality only for type A.

## Main results

* `Knot.SliceRibbon.Lisca.neg_three_le_level`: the bound.
* `Knot.SliceRibbon.Lisca.isTypeA_of_level_le`: equality.
-/

open Finset

namespace Knot.SliceRibbon.Lisca

variable {v : ℕ → ℕ → ℤ} {R C : Finset ℕ}

/-- The excess plus the number of bridges. -/
noncomputable def level (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) : ℤ :=
  configExcess v R C + (bridges v R C).card

/-- A bridge can be cut off without changing the level. -/
theorem exists_cut (h : IsConfig v R C) (hirr : Irreducible v R C)
    (hne : (bridges v R C).Nonempty) :
    ∃ r R' C', IsConfig v R' C' ∧ Irreducible v R' C' ∧ R'.card < R.card ∧
      level v R' C' = level v R C ∧ r ∈ R' ∧ (∀ y, ¬ Adj v R' C' r y) ∧
      (bridges v R' C').card + 1 = (bridges v R C).card := by
  obtain ⟨r, hr⟩ := hne
  obtain ⟨k, X, Y, P, hB⟩ := (mem_bridges.1 hr).exists_isBridged h
  have h3 : 3 ≤ ip v C r r := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h3⟩ := mem_bridges.1 hr
    exact h3
  have hcard : (bridges v (R \ (X ++ Y).toFinset) (C \ P)).card + 1 = (bridges v R C).card := by
    rw [hB.bridges_cut, card_erase_add_one hr]
  refine ⟨r, _, _, hB.isConfig_cut h h3, hB.irreducible_cut hirr, hB.card_cut_lt, ?_,
    hB.bridge_mem_cut, fun y => hB.not_adj_cut, hcard⟩
  rw [level, level, hB.configExcess_cut, ← hcard]
  push_cast
  ring

/-- The level after removing a heavy pair. -/
theorem level_drop_le (h : IsConfig v R C) (hnb : bridges v R C = ∅) {i s t : ℕ}
    (hp : IsHeavyPair v R C i s t) :
    level v (R.erase s) (C.erase i) ≤ configExcess v R C - (ip v C s s - 3) := by
  have := hp.1.card_bridges_drop h hp.2.2 hnb
  rw [level, hp.1.configExcess_drop]
  omega

/-- The irreducibility after removing a heavy pair. -/
theorem IsHeavyPair.irreducible (h : IsConfig v R C) (hirr : Irreducible v R C)
    (hnb : bridges v R C = ∅) {i s t : ℕ} (hp : IsHeavyPair v R C i s t) :
    Irreducible v (R.erase s) (C.erase i) :=
  hp.1.irreducible_drop h hirr hp.2.2 hp.2.1 fun hb => by
    have := mem_bridges.2 hb
    simp [hnb] at this

/-- An excess of less than `-3` and no bridge is impossible. -/
theorem neg_three_le_level (h : IsConfig v R C) (hirr : Irreducible v R C) :
    -3 ≤ level v R C := by
  induction hn : R.card using Nat.strong_induction_on generalizing R C with
  | _ n ih =>
    by_contra hlt
    rcases (bridges v R C).eq_empty_or_nonempty with hnb | hne
    · have hI : configExcess v R C ≤ -4 := by
        rw [level, hnb, card_empty] at hlt
        push_cast at hlt
        omega
      rcases exists_move h hirr hnb (by omega) with hA | ⟨g, f, X, Y, P, hG⟩ |
        ⟨i, s, t, hg⟩ | ⟨i, s, t, hp⟩
      · rw [hA.configExcess_eq] at hI; omega
      · rw [(hG.eq_of_irreducible h hirr).2.2] at hI; omega
      · have := ih _ (hn ▸ card_erase_lt_of_mem hg.left_mem) (hg.isConfig h)
          (hg.irreducible h hirr) rfl
        rw [level, hg.bridges_eq_empty h hnb, card_empty, hg.configExcess] at this
        push_cast at this
        omega
      · have := ih _ (hn ▸ card_erase_lt_of_mem hp.1.left_mem) (hp.1.isConfig_drop h hp.2.2)
          (hp.irreducible h hirr hnb) rfl
        have := level_drop_le h hnb hp
        have := hp.2.1
        omega
    · obtain ⟨r, R', C', h', hirr', hlt', hlev, -⟩ := exists_cut h hirr hne
      have := ih _ (hn ▸ hlt') h' hirr' rfl
      omega

/-- A configuration of type A has no bridge, and comes by growth only from type A. -/
theorem IsGrow.isTypeA {i s t : ℕ} (h : IsConfig v R C) (hirr : Irreducible v R C)
    (hnb : bridges v R C = ∅) (hg : IsGrow v R C i s t)
    (hA : IsTypeA v (R.erase s) (C.erase i)) : IsTypeA v R C := by
  obtain ⟨m, c, f, u, X, Y, hA⟩ := hA
  obtain ⟨hmi, hmC⟩ := mem_erase.1 hA.single_mem
  have huR : u ∈ R.erase s := by
    rw [← hA.isStd.rows]; simp
  obtain ⟨hus, huR0⟩ := mem_erase.1 huR
  by_cases hsm : v s m = 0
  · exact hirr.isTypeA h hmC huR0 hA.single_sq fun r hr hru => by
      by_cases hrs : r = s
      · exact hrs ▸ hsm
      · exact hA.single_zero r (mem_erase.2 ⟨hrs, hr⟩) hru
  exfalso
  obtain ⟨j, hj, hji, -, htj, -, h0, hnbj, -⟩ :=
    hg.toIsPairCol.exists_other h hg.left_two hg.not_adj
  obtain rfl : m = j := by_contra fun e => hsm (h0 m hmC hmi e)
  have htu : t = u := by_contra fun e => by
    simp [hA.single_zero t hg.toIsPairCol.right_mem_drop e] at htj
  subst htu
  have hiso : ∀ x, ¬ Adj v R C s x := fun x hx => by
    obtain ⟨hxt, hm⟩ := hnbj x hx
    rw [hA.single_zero x (mem_erase.2 ⟨hx.spec.2.2.1.symm, hx.spec.2.1⟩) hxt, mul_zero] at hm
    norm_num at hm
  have hc := mem_erase.1 hA.col_mem
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1
    (mt List.head?_eq_none_iff.1 fun e : X = [] => hA.grow.ne_nil.1 (by simp [e]))
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1
    (mt List.head?_eq_none_iff.1 fun e : Y = [] => hA.grow.ne_nil.2 (by simp [e]))
  obtain ⟨hn1, hn2, hn0⟩ := hA.near a ha b hb
  have hch := List.isChain_append.1 hA.isStd.chain
  have hta := (hch.2.2 a (by rwa [List.getLast?_reverse]) t rfl).symm
  have htb := (List.isChain_cons.1 hch.2.1).1 b hb
  have hab : a ≠ b := fun e => by
    have := (List.nodup_append.1 hA.isStd.nodup).2.2 a
      (List.mem_reverse.2 (List.mem_of_head? ha)) b (List.mem_cons_of_mem _ (List.mem_of_head? hb))
    exact this e
  have hbr : IsBridge v R C t := by
    refine ⟨c, hc.2, a, b, hab, (hg.toIsPairCol.adj_drop_iff.1 hta).1,
      (hg.toIsPairCol.adj_drop_iff.1 htb).1, fun x hx e1 e2 e3 => ?_, hn1, hn2, hg.right_three⟩
    by_cases hxs : x = s
    · exact hxs ▸ h0 c hc.2 hc.1 hA.col_ne
    · exact hn0 x (mem_erase.2 ⟨hxs, hx⟩) e1 e2 e3
  have := mem_bridges.2 hbr
  simp [hnb] at this

/-- **Equality in the bound** holds only for type A without bridges. -/
theorem isTypeA_of_level_le (h : IsConfig v R C) (hirr : Irreducible v R C)
    (hle : level v R C ≤ -3) : bridges v R C = ∅ ∧ IsTypeA v R C := by
  induction hn : R.card using Nat.strong_induction_on generalizing R C with
  | _ n ih =>
    rcases (bridges v R C).eq_empty_or_nonempty with hnb | hne
    · refine ⟨hnb, ?_⟩
      have hI : configExcess v R C ≤ -3 := by
        rw [level, hnb, card_empty] at hle
        push_cast at hle
        omega
      rcases exists_move h hirr hnb (by omega) with hA | ⟨g, f, X, Y, P, hG⟩ |
        ⟨i, s, t, hg⟩ | ⟨i, s, t, hp⟩
      · exact hA
      · rw [(hG.eq_of_irreducible h hirr).2.2] at hI; omega
      · refine hg.isTypeA h hirr hnb (ih _ (hn ▸ card_erase_lt_of_mem hg.left_mem)
          (hg.isConfig h) (hg.irreducible h hirr) ?_ rfl).2
        rw [level, hg.bridges_eq_empty h hnb, card_empty, hg.configExcess]
        push_cast
        omega
      · have h' := hp.1.isConfig_drop h hp.2.2
        have hirr' := hp.irreducible h hirr hnb
        have hle' := level_drop_le h hnb hp
        have := hp.2.1
        obtain ⟨-, hA⟩ := ih _ (hn ▸ card_erase_lt_of_mem hp.1.left_mem) h' hirr' (by omega) rfl
        have hI' := hA.configExcess_eq
        rw [hp.1.configExcess_drop] at hI'
        omega
    · obtain ⟨r, R', C', h', hirr', hlt', hlev, hr, hiso, -⟩ := exists_cut h hirr hne
      obtain ⟨y, hy⟩ := (ih _ (hn ▸ hlt') h' hirr' (by omega) rfl).2.exists_adj hr
      exact absurd hy (hiso y)

end Knot.SliceRibbon.Lisca
