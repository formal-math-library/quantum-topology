/-
A single path of excess minus one.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Internal

/-!
# A single path of excess minus one

A single path of excess `-1` without bridges undoes its growth down to one of two strings: either
an interior row of square three in a heavy pair splits it into two grown paths, or the heavy
pairs join the two ends, which is impossible.

## Main results

* `Knot.SliceRibbon.Lisca.levelOne`: the classification.
-/

open Finset

namespace Knot.SliceRibbon.Lisca

variable {v : ℕ → ℕ → ℤ} {R C : Finset ℕ} {i s t : ℕ}

/-- A nonzero entry of square at most three is a unit. -/
private theorem unit_of_le_three {x : ℤ} (hx : x ≠ 0) (h : x * x ≤ 3) : x * x = 1 := by
  have h1 : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  rcases (show x = 1 ∨ x = -1 by omega) with e | e <;> simp [e]

/-- Two units times two units have an even sum. -/
private theorem even_of_units {a b c d : ℤ} (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hd : d * d = 1) : Even (a * b + c * d) := by
  rcases mul_self_eq_one_iff.1 ha with rfl | rfl <;>
    rcases mul_self_eq_one_iff.1 hb with rfl | rfl <;>
    rcases mul_self_eq_one_iff.1 hc with rfl | rfl <;>
    rcases mul_self_eq_one_iff.1 hd with rfl | rfl <;> decide

/-- A path without its first row is a path of what is left. -/
theorem IsStd.drop_head {Z : List ℕ} (hp : IsPairCol v R C i s t) (hZ : IsStd v R C (s :: Z)) :
    IsStd v (R.erase s) (C.erase i) Z := by
  obtain ⟨hs, hnd⟩ := List.nodup_cons.1 hZ.nodup
  refine ⟨(List.isChain_cons.1 hZ.chain).2.imp_of_mem_imp fun a b ha hb hab =>
    hp.adj_drop_iff.2 ⟨hab, ne_of_mem_of_not_mem ha hs, ne_of_mem_of_not_mem hb hs⟩, hnd, ?_⟩
  rw [← hZ.rows, List.toFinset_cons, erase_insert (by simpa using hs)]

/-- A path without an end is a path of what is left. -/
theorem IsStd.exists_drop (hp : IsPairCol v R C i s t) {Z : List ℕ} (hZ : IsStd v R C Z)
    (hs : IsEnd v R C s) : ∃ Z', IsStd v (R.erase s) (C.erase i) Z' := by
  rcases hZ.eq_head_or_last hs with e | e
  · obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.1 e
    exact ⟨l, hZ.drop_head hp⟩
  · obtain ⟨l, hl⟩ : ∃ l, Z.reverse = s :: l :=
      List.head?_eq_some_iff.1 (by rwa [List.head?_reverse])
    exact ⟨l, (hl ▸ hZ.reverse).drop_head hp⟩

/-- A removed row that leaves one path is an end. -/
theorem IsPairCol.isEnd_of_isStd (hp : IsPairCol v R C i s t) {Z : List ℕ}
    (hZ : IsStd v (R.erase s) (C.erase i) Z) : IsEnd v R C s :=
  isEnd_of_adj_unique hp.left_mem fun a b ha hb => by
    have hmem : ∀ {x}, Adj v R C s x → x ∈ Z := fun {x} hx =>
      List.mem_toFinset.1 (hZ.rows.symm ▸ mem_erase.2 ⟨hx.spec.2.2.1.symm, hx.spec.2.1⟩)
    have := lt_iff_lt_of_isChain hZ.chain (s := s) (fun hm =>
      (mem_erase.1 (hZ.rows ▸ List.mem_toFinset.2 hm)).1 rfl) a (hmem ha) b (hmem hb)
    rcases ha with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases hb with ⟨e', -⟩ | ⟨e', -⟩ <;> omega

/-- Two grown paths are not one path. -/
theorem IsTwoPaths.not_isStd {Z : List ℕ} (hP : IsTwoPaths v R C) (hZ : IsStd v R C Z) :
    False := by
  obtain ⟨g, f, X, Y, P, hG⟩ := hP
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hG.left_ne_nil
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hG.right_ne_nil
  have hmem : ∀ z ∈ X ++ Y, z ∈ Z := fun z hz =>
    List.mem_toFinset.1 (hZ.rows.symm ▸ hG.mem_rows z hz)
  exact (List.nodup_append.1 hG.nodup).2.2 y
    (hG.closed_left.mem_of_isChain hZ.chain (hmem x (List.mem_append_left _ hx)) hx y
      (hmem y (List.mem_append_right _ hy))) y hy rfl

/-- On one path, if removing a row of square at most four with its pair column creates a bridge,
some row undoes a growth. -/
theorem exists_isGrow_of_bridge_four (h : IsConfig v R C) (hirr : Irreducible v R C) {b : ℕ}
    {Z : List ℕ} (hZ : IsStd v R C Z) (hp : IsHeavyPair v R C i s t) (hs : ip v C s s = 4)
    (hnb : bridges v R C = ∅) (hb : IsBridge v (R.erase s) (C.erase i) b) :
    ∃ i s t, IsGrow v R C i s t := by
  have ht3 := hp.2.2
  have hirr' := hp.irreducible h hirr hnb
  have hp := hp.1
  have h' := hp.isConfig_drop h ht3
  obtain ⟨k, X, Y, P, hB⟩ := hb.exists_isBridged h'
  obtain ⟨hsk, htXY⟩ := hp.mem_halves h ht3 hnb hb hB
  have hkC := hB.subset hB.col_mem
  have e1 := ip_erase (v := v) hp.mem s s
  rw [hs, hp.left_sq] at e1
  have hsk1 : v s k * v s k = 1 := unit_of_le_three hsk (by
    have := single_le_sum (f := fun l => v s l * v s l) (fun l _ => mul_self_nonneg _) hkC
    rw [← ip, e1] at this
    linarith)
  have e2 := ip_erase (v := v) hkC s s
  rw [e1, hsk1] at e2
  obtain ⟨d₁, hd₁, hsd₁⟩ : ∃ d ∈ (C.erase i).erase k, v s d * v s d ≠ 0 :=
    exists_ne_zero_of_sum_ne_zero (by rw [← ip, e2]; norm_num)
  obtain ⟨hsd₁', d₂, hd₂, hd₂₁, hsd₂, h0⟩ :=
    exists_other_of_ip_two hd₁ (by rw [e2]; norm_num) fun e => hsd₁ (by simp [e])
  have hd₁C := mem_of_mem_erase hd₁
  have hd₂C := mem_of_mem_erase hd₂
  have hrest : ∀ l ∈ C.erase i, l ≠ k → l ≠ d₁ → l ≠ d₂ → v s l = 0 := fun l hl a b c =>
    h0 l (mem_erase.2 ⟨a, hl⟩) b c
  have hip : ∀ y ∈ R, y ≠ s → y ≠ t →
      ip v C s y = v s k * v y k + (v s d₁ * v y d₁ + v s d₂ * v y d₂) := fun y hy hys hyt => by
    have e : ip v (C.erase i) s y = ip v C s y := by
      rw [ip_erase hp.mem, hp.eq_zero y hy hys hyt, mul_zero, sub_zero]
    rw [← e, ip, ← add_sum_erase _ (fun l => v s l * v y l) hkC,
      sum_eq_add d₁ d₂ hd₂₁.symm (fun l hl hne => by rw [h0 l hl hne.1 hne.2, zero_mul])
      (fun hh => absurd hd₁ hh) (fun hh => absurd hd₂ hh)]
  have hbR' : b ∈ R.erase s := hb.mem
  obtain ⟨hbs, hbR⟩ := mem_erase.1 hbR'
  have hbXY : b ∉ X ++ Y := (List.nodup_cons.1 hB.nodup).1
  have hbt : b ≠ t := fun e => hbXY (e ▸ htXY)
  have hnsb : ¬ Adj v R C s b := fun ha => by
    obtain ⟨-, -, l, q, hlq, hl, hq, -⟩ := hb
    rcases (hp.adj_drop_iff.1 hl).1.eq_or_eq (hp.adj_drop_iff.1 hq).1 ha.symm hlq with e | e
    · exact (mem_erase.1 hl.spec.2.1).1 e.symm
    · exact (mem_erase.1 hq.spec.2.1).1 e.symm
  have hbsum : v s k * v b k + (v s d₁ * v b d₁ + v s d₂ * v b d₂) = 0 := by
    rw [← hip b hbR hbs hbt, h.ip_eq_zero_of_not_adj hp.left_mem hbR hbs.symm hnsb]
  -- a neighbour of `s` on the path of the bridge
  obtain ⟨x, hx, hsx⟩ : ∃ x ∈ X ++ Y, Adj v R C s x := by
    by_contra hno
    push Not at hno
    have hcl : Closed v R C (b :: (X ++ Y)) := fun z hz y hzy => by
      by_cases hys : y = s
      · subst hys
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hzy.symm hnsb
        · exact absurd hzy.symm (hno z hz)
      · exact hB.closed z hz y
          (hp.adj_drop_iff.2 ⟨hzy, (mem_erase.1 (hB.mem_rows z hz)).1, hys⟩)
    have := hcl.mem_of_isChain hZ.chain
      (List.mem_toFinset.1 (hZ.rows.symm ▸ hbR)) List.mem_cons_self s
      (List.mem_toFinset.1 (hZ.rows.symm ▸ hp.left_mem))
    exact (mem_erase.1 (hB.mem_rows s this)).1 rfl
  have one : ∀ {d d'}, d ∈ C.erase i → d' ∈ P → v s d * v s d = 1 →
      (∀ l ∈ C.erase i, l ≠ k → l ≠ d → l ≠ d' → v s l = 0) → d ∉ P →
      ∃ i s t, IsGrow v R C i s t := fun {d d'} hd hd'P hsd h0 hdP =>
    exists_isGrow_of_bridge h hp ht3 hnb hb hB hx hsx hd hdP hsd hsk1 fun l hl hlP hld =>
      h0 l hl (fun e => hlP (e ▸ hB.col_mem)) hld fun e => hlP (e ▸ hd'P)
  by_cases h1 : d₁ ∈ P <;> by_cases h2 : d₂ ∈ P
  · exfalso
    rw [hB.zero_bridge d₁ h1 (mem_erase.1 hd₁).1, hB.zero_bridge d₂ h2 (mem_erase.1 hd₂).1] at hbsum
    simp only [mul_zero, add_zero] at hbsum
    exact mul_ne_zero hsk (fun e => by simpa [e] using hB.col_sq) hbsum
  · exact one hd₂C h1 hsd₂ (fun l hl a b c => hrest l hl a c b) h2
  · exact one hd₁C h2 hsd₁' hrest h1
  · exfalso
    have hb3 : 3 ≤ ip v (C.erase i) b b := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hh⟩ := hb
      exact hh
    have h'' := hB.isConfig_cut h' hb3
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (mt List.head?_eq_none_iff.1 hB.left_ne_nil)
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1
      (mt List.head?_eq_none_iff.1 hB.symm.left_ne_nil)
    obtain ⟨hn1, hn2, -⟩ := hB.near a ha c hc
    have hac : a ≠ c := (List.nodup_append.1 (List.nodup_cons.1 hB.nodup).2).2.2 a
      (List.mem_of_head? ha) c (List.mem_of_head? hc)
    have hin : ∀ y ∈ X ++ Y, y ≠ t → ip v C s y = v s k * v y k := fun y hy hyt => by
      obtain ⟨hys, hyR⟩ := mem_erase.1 (hB.mem_rows y (List.mem_cons_of_mem _ hy))
      rw [hip y hyR hys hyt, hB.zero_outside y hy d₁ hd₁C h1, hB.zero_outside y hy d₂ hd₂C h2]
      ring
    obtain ⟨z, hz, hzt, hzk⟩ : ∃ z ∈ X ++ Y, z ≠ t ∧ v z k * v b k = -1 := by
      by_cases hat : a = t
      · exact ⟨c, List.mem_append_right _ (List.mem_of_head? hc),
          fun e => hac (hat.trans e.symm), by rw [mul_comm]; exact hn2⟩
      · exact ⟨a, List.mem_append_left _ (List.mem_of_head? ha), hat, hn1⟩
    obtain ⟨hzs, hzR⟩ := mem_erase.1 (hB.mem_rows z (List.mem_cons_of_mem _ hz))
    have hsz : Adj v R C s z := h.adj_of_ip_ne hp.left_mem hzR hzs.symm (by
      rw [hin z hz hzt]
      exact mul_ne_zero hsk fun e => by simp [e] at hzk)
    have hsb : v s k * v b k = 1 := by
      have e := hsz.spec.2.2.2.1
      rw [hin z hz hzt] at e
      rcases mul_self_eq_one_iff.1 hsk1 with p | p <;>
        rcases mul_self_eq_one_iff.1 hB.col_sq with q | q <;> rw [p] at e ⊢ <;>
        rw [q] at hzk ⊢ <;> linarith
    set R'' := R.erase s \ (X ++ Y).toFinset with hR''
    have hdot : ∀ y ∈ R'', dot v (C.erase i \ P) (v s) y = v s d₁ * v y d₁ + v s d₂ * v y d₂ :=
      fun y _ => sum_eq_add d₁ d₂ hd₂₁.symm
        (fun l hl hne => by
          rw [hrest l (mem_sdiff.1 hl).1 (fun e => (mem_sdiff.1 hl).2 (e ▸ hB.col_mem)) hne.1 hne.2,
            zero_mul])
        (fun hh => absurd (mem_sdiff.2 ⟨hd₁C, h1⟩) hh)
        (fun hh => absurd (mem_sdiff.2 ⟨hd₂C, h2⟩) hh)
    have hbR'' := hB.bridge_mem_cut
    have hdb : dot v (C.erase i \ P) (v s) b = -1 := by rw [hdot b hbR'']; linarith
    have hdy : ∀ y ∈ R'', y ≠ b → dot v (C.erase i \ P) (v s) y = ip v C s y := fun y hy hyb => by
      obtain ⟨hy', hyL⟩ := IsBridged.mem_cut.1 hy
      obtain ⟨hys, hyR⟩ := mem_erase.1 hy'
      rw [hdot y hy, hip y hyR hys fun e => hyL (e ▸ htXY),
        hB.zero_of_mem_cut hy hyb hB.col_mem, mul_zero, zero_add]
    have hnz : ∃ l ∈ C.erase i \ P, v s l ≠ 0 :=
      ⟨d₁, mem_sdiff.2 ⟨hd₁C, h1⟩, fun e => hsd₁ (by simp [e])⟩
    have hiso : ∀ y, ¬ Adj v R'' (C.erase i \ P) b y := fun y => hB.not_adj_cut
    have hbend : IsEnd v R'' (C.erase i \ P) b :=
      isEnd_of_adj_unique hbR'' fun a' _ ha' _ => absurd ha' (hiso a')
    have hzero : ∀ y ∈ R'', y ≠ b → ¬ Adj v R C s y → dot v (C.erase i \ P) (v s) y = 0 :=
      fun y hy hyb hn => by
        obtain ⟨hys, hyR⟩ := mem_erase.1 (mem_sdiff.1 hy).1
        rw [hdy y hy hyb, h.ip_eq_zero_of_not_adj hp.left_mem hyR hys.symm hn]
    have honly : ∀ y ∈ R'', Adj v R C s y → ∀ y' ∈ R'', Adj v R C s y' → y = y' :=
      fun y hy hsy y' hy' hsy' => by
        have hzne : ∀ {y}, y ∈ R'' → z ≠ y := fun hy e => (IsBridged.mem_cut.1 hy).2 (e ▸ hz)
        exact ((hsz.eq_or_eq hsy hsy' (hzne hy)).resolve_left (hzne hy').symm).symm
    by_cases hu : ∃ u ∈ R'', Adj v R C s u
    · obtain ⟨u, hu, hsu⟩ := hu
      have hub : u ≠ b := fun e => hnsb (e ▸ hsu)
      have hdu : dot v (C.erase i \ P) (v s) u = -1 := by rw [hdy u hu hub, hsu.spec.2.2.2.1]
      have huend : IsEnd v R'' (C.erase i \ P) u := (hp.isEnd_drop_of_adj hsu).restrict
        sdiff_subset (fun y hy w hw hyw => .inr (hB.ip_cut hy hw hyw)) hu
      have hclb : Closed v R'' (C.erase i \ P) [b] := fun y hy w hw =>
        absurd (List.mem_singleton.1 hy ▸ hw) (hiso w)
      have hsep : ¬ SamePath v R'' (C.erase i \ P) b u := fun hs' =>
        hub (List.mem_singleton.1 (hclb.mem_of_samePath hs' (List.mem_singleton_self b)))
      have h0' : ∀ y ∈ R'', y ≠ b → y ≠ u → dot v (C.erase i \ P) (v s) y = 0 := fun y hy e e' =>
        hzero y hy e fun ha => e' (honly y hy ha u hu hsu)
      have hlt : ∑ l ∈ C.erase i \ P, v s l ^ 2 < 2 := by
        rcases lt_or_gt_of_ne hub with hlt | hlt
        · exact h''.sq_lt_two_of_pair huend hbend hlt (fun x => hsep x.symm)
            (fun y hy p q => h0' y hy q p) (by rw [hdu]; norm_num) (by rw [hdb]; norm_num) hnz
        · exact h''.sq_lt_two_of_pair hbend huend hlt hsep h0' (by rw [hdb]; norm_num)
            (by rw [hdu]; norm_num) hnz
      have h2le : v s d₁ ^ 2 + v s d₂ ^ 2 ≤ ∑ l ∈ C.erase i \ P, v s l ^ 2 := by
        rw [← sum_pair (f := fun l => v s l ^ 2) hd₂₁.symm]
        exact sum_le_sum_of_subset_of_nonneg
          (by simp [insert_subset_iff, hd₁C, hd₂C, h1, h2]) fun l _ _ => sq_nonneg _
      rw [sq (v s d₁), sq (v s d₂), hsd₁', hsd₂] at h2le
      linarith
    · push Not at hu
      obtain ⟨l, hl, hne⟩ := hnz
      refine hne (h''.eq_zero_of_single hbR''
        (fun y hy hyb => hzero y hy hyb (hu y hy)) (.inr ⟨hbend, ?_⟩) l hl)
      rw [hdb]
      have := h''.two_le b hbR''
      omega

/-- Removing an end of square four of a heavy pair of the two ends does not leave type A. -/
private theorem not_heavy_four (h : IsConfig v R C) (hirr : Irreducible v R C) {Z : List ℕ}
    (hZ : IsStd v R C Z) (hI : configExcess v R C = -1) (hp : IsHeavyPair v R C i s t)
    (hs : ip v C s s = 4) (hse : IsEnd v R C s) (hte : IsEnd v R C t)
    (hA : IsTypeA v (R.erase s) (C.erase i)) : False := by
  obtain ⟨hp, -, ht3⟩ := hp
  have h' := hp.isConfig_drop h ht3
  obtain ⟨m, c, f, z, X, Y, hA⟩ := hA
  obtain ⟨hmi, hmC⟩ := mem_erase.1 hA.single_mem
  have hzR' : z ∈ R.erase s := by rw [← hA.isStd.rows]; simp
  obtain ⟨hzs, hzR⟩ := mem_erase.1 hzR'
  have hsm : v s m ≠ 0 := fun hsm => by
    have := (hirr.isTypeA h hmC hzR hA.single_sq fun r hr hrz => by
      by_cases hrs : r = s
      · exact hrs ▸ hsm
      · exact hA.single_zero r (mem_erase.2 ⟨hrs, hr⟩) hrz).configExcess_eq
    omega
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1
    (mt List.head?_eq_none_iff.1 fun e : X = [] => hA.grow.ne_nil.1 (by simp [e]))
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1
    (mt List.head?_eq_none_iff.1 fun e : Y = [] => hA.grow.ne_nil.2 (by simp [e]))
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1
    (mt List.getLast?_eq_none_iff.1 (List.ne_nil_of_mem (List.mem_of_head? hl)))
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1
    (mt List.getLast?_eq_none_iff.1 (List.ne_nil_of_mem (List.mem_of_head? hq)))
  obtain ⟨hn1, hn2, hn0⟩ := hA.near l hl q hq
  have hch := List.isChain_append.1 hA.isStd.chain
  have hzl := (hch.2.2 l (by rwa [List.getLast?_reverse]) z rfl).symm
  have hzq := (List.isChain_cons.1 hch.2.1).1 q hq
  have hndA := List.nodup_append.1 hA.isStd.nodup
  have hlq : l ≠ q := hndA.2.2 l (List.mem_reverse.2 (List.mem_of_head? hl)) q
    (List.mem_cons_of_mem _ (List.mem_of_head? hq))
  have hzl0 := (hp.adj_drop_iff.1 hzl).1
  have hzq0 := (hp.adj_drop_iff.1 hzq).1
  have hzt : z ≠ t := fun e => hlq ((e ▸ hte).adj_unique hzl0 hzq0)
  have hnsz : ¬ Adj v R C s z := fun hh =>
    (hzl0.eq_or_eq hzq0 hh.symm hlq).elim (fun e => (mem_erase.1 hzl.spec.2.1).1 e.symm)
      fun e => (mem_erase.1 hzq.spec.2.1).1 e.symm
  have e1 := ip_erase (v := v) hp.mem s s
  rw [hs, hp.left_sq] at e1
  have hsm1 : v s m * v s m = 1 := unit_of_le_three hsm (by
    have := single_le_sum (f := fun l => v s l * v s l) (fun l _ => mul_self_nonneg _)
      hA.single_mem
    rw [← ip, e1] at this
    linarith)
  have hcC' : c ∈ (C.erase i).erase m := mem_erase.2 ⟨hA.col_ne, hA.col_mem⟩
  have hdotz : v s m * v z m + v s c * v z c = 0 := by
    have e : ip v (C.erase i) s z = 0 := by
      rw [ip_erase hp.mem, h.ip_eq_zero_of_not_adj hp.left_mem hzR hzs.symm hnsz,
        hp.eq_zero z hzR hzs hzt, mul_zero, sub_zero]
    rw [← e, ip, sum_eq_add m c hA.col_ne.symm
      (fun l hl hne => by rw [hA.centre_zero l hl hne.1 hne.2, mul_zero])
      (fun hh => absurd hA.single_mem hh) (fun hh => absurd hA.col_mem hh)]
  have hsc : v s c ≠ 0 := fun e => by
    rw [e, zero_mul, add_zero] at hdotz
    exact mul_ne_zero hsm (fun e' => by simpa [e'] using hA.single_sq) hdotz
  have e2 := ip_erase (v := v) hA.single_mem s s
  rw [e1, hsm1] at e2
  obtain ⟨hsc1, d, hd, hdc, hsd, h0⟩ := exists_other_of_ip_two hcC' (by rw [e2]; norm_num) hsc
  obtain ⟨hdm, hdC⟩ := mem_erase.1 hd
  have hdot : ∀ y ∈ R.erase s, y ≠ z → y ≠ t →
      ip v C s y = v s c * v y c + v s d * v y d := fun y hy hyz hyt => by
    obtain ⟨hys, hyR⟩ := mem_erase.1 hy
    have e : ip v (C.erase i) s y = ip v C s y := by
      rw [ip_erase hp.mem, hp.eq_zero y hyR hys hyt, mul_zero, sub_zero]
    rw [← e, ip, ← add_sum_erase _ (fun l => v s l * v y l) hA.single_mem,
      hA.single_zero y hy hyz, mul_zero, zero_add,
      sum_eq_add c d hdc.symm (fun l hl hne => by rw [h0 l hl hne.1 hne.2, zero_mul])
      (fun hh => absurd hcC' hh) (fun hh => absurd hd hh)]
  have hdott : (v s c * v t c + v s d * v t d) ^ 2 = 1 ∧ ¬ Adj v R C s t := by
    have htR := hp.right_mem_drop
    have hn : ¬ Adj v R C s t := fun hst => by
      obtain ⟨w, hw⟩ := IsTypeA.exists_adj ⟨m, c, f, z, X, Y, hA⟩ htR
      have := hp.adj_drop_iff.1 hw
      exact this.2.2 (hte.adj_unique this.1 hst.symm)
    refine ⟨?_, hn⟩
    have e : ip v (C.erase i) s t = v s c * v t c + v s d * v t d := by
      rw [ip, ← add_sum_erase _ (fun l => v s l * v t l) hA.single_mem,
        hA.single_zero t htR hzt.symm, mul_zero, zero_add,
        sum_eq_add c d hdc.symm (fun l hl hne => by rw [h0 l hl hne.1 hne.2, zero_mul])
        (fun hh => absurd hcC' hh) (fun hh => absurd hd hh)]
    rw [← e, ip_erase hp.mem, h.ip_eq_zero_of_not_adj hp.left_mem hp.right_mem hp.ne hn]
    rcases mul_self_eq_one_iff.1 hp.left_sq with p | p <;>
      rcases mul_self_eq_one_iff.1 hp.right_sq with p' | p' <;> simp [p, p']
  -- `t` and the neighbour of `s` are the two ends of what is left
  obtain ⟨LX, hLX⟩ : ∃ L, X.reverse = a :: L :=
    List.head?_eq_some_iff.1 (by rwa [List.head?_reverse])
  have haend : IsEnd v (R.erase s) (C.erase i) a :=
    IsStd.isEnd_head (l := LX ++ z :: Y) (by simpa [hLX] using hA.isStd)
  have hbend : IsEnd v (R.erase s) (C.erase i) b := hA.isStd.isEnd_last (by
    obtain ⟨y, Y', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (List.mem_of_head? hq))
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons]
    exact hb)
  obtain ⟨e, he⟩ : ∃ e, Adj v R C s e := by
    have h2 : 2 ≤ Z.length := by
      rw [← List.toFinset_card_of_nodup hZ.nodup, hZ.rows]
      exact (card_pair hp.ne).symm.le.trans
        (card_le_card (by simp [insert_subset_iff, hp.left_mem, hp.right_mem]))
    obtain ⟨e, -, he⟩ := exists_adj_of_isChain hZ.chain h2
      (List.mem_toFinset.1 (hZ.rows.symm ▸ hp.left_mem))
    exact ⟨e, he⟩
  have het : e ≠ t := fun x => hdott.2 (x ▸ he)
  have hends : ∀ x, IsEnd v (R.erase s) (C.erase i) x → x = a ∨ x = b := fun x hx => by
    rcases hA.isStd.eq_head_or_last hx with hh | hh
    · left
      rw [hLX, List.cons_append, List.head?_cons, Option.some.injEq] at hh
      exact hh.symm
    · right
      obtain ⟨y, Y', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (List.mem_of_head? hq))
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons,
        hb, Option.some.injEq] at hh
      exact hh.symm
  have ha_b := hends e (hp.isEnd_drop_of_adj he)
  have ht_ab := hends t (hte.restrict (erase_subset _ _) hp.prod_drop hp.right_mem_drop)
  have hR' : ∀ x ∈ X.reverse ++ z :: Y, x ∈ R.erase s := fun x hx =>
    hA.isStd.rows ▸ List.mem_toFinset.2 hx
  have haR : a ∈ R.erase s := haend.1
  have hbR : b ∈ R.erase s := hbend.1
  have hab : a ≠ b := hndA.2.2 a (List.mem_reverse.2 (List.mem_of_getLast? ha)) b
    (List.mem_cons_of_mem _ (List.mem_of_getLast? hb))
  -- the products with `s`
  have hodd : ∀ x, x = a ∨ x = b → (v s c * v x c + v s d * v x d) ^ 2 = 1 := fun x hx => by
    by_cases hxt : x = t
    · exact hxt ▸ hdott.1
    · have hxe : x = e := by omega
      subst hxe
      have hxz : x ≠ z := fun e' => hlq ((e' ▸ hp.isEnd_drop_of_adj he).adj_unique hzl hzq)
      rw [← hdot x (mem_erase.2 ⟨he.spec.2.2.1.symm, he.spec.2.1⟩) hxz hxt, he.spec.2.2.2.1]
      norm_num
  have hmid : ∀ y ∈ R.erase s, y ≠ z → y ≠ a → y ≠ b → v s c * v y c + v s d * v y d = 0 :=
    fun y hy e1 e2 e3 => by
      have hyt : y ≠ t := fun x => by omega
      rw [← hdot y hy e1 hyt, h.ip_eq_zero_of_not_adj hp.left_mem (mem_erase.1 hy).2
        (mem_erase.1 hy).1.symm fun hh => ?_]
      have := hse.adj_unique hh he
      omega
  have notboth : ∀ x, x = a ∨ x = b → v x c * v x c = 1 → v x d * v x d = 1 → False :=
    fun x hx hxc hxd => by
      obtain ⟨k, hk⟩ := even_of_units hsc1 hxc hsd hxd
      have h2 := hodd x hx
      rw [hk] at h2
      have h4 : (4 : ℤ) ∣ 1 := ⟨k * k, by rw [← h2]; ring⟩
      norm_num at h4
  have hzc1 := (exists_other_of_ip_two hA.col_mem hA.two fun e => by simp [e] at hn1).1
  have hcl : v l c * v l c = 1 := by
    calc v l c * v l c = (v l c * v l c) * (v z c * v z c) := by rw [hzc1, mul_one]
      _ = (v l c * v z c) * (v l c * v z c) := by ring
      _ = 1 := by rw [hn1]; ring
  have hcq : v q c * v q c = 1 := by
    calc v q c * v q c = (v z c * v z c) * (v q c * v q c) := by rw [hzc1, one_mul]
      _ = (v z c * v q c) * (v z c * v q c) := by ring
      _ = 1 := by rw [hn2]; ring
  have hlR := hR' l (by simp [List.mem_of_head? hl])
  have hqR := hR' q (by simp [List.mem_of_head? hq])
  have hlz := hzl.spec.2.2.1.symm
  have hqz := hzq.spec.2.2.1.symm
  have hfar := hA.far a ha b hb
  have hcentre : v z d = 0 := hA.centre_zero d hdC hdm hdc
  -- `d` is not the column of the two ends
  have hdf : d ≠ f := fun e' => by
    subst e'
    by_cases hla : l = a ∨ l = b
    · refine notboth l hla hcl ?_
      rcases hla with x | x <;> rw [x]
      exacts [hfar.left_sq, hfar.right_sq]
    · push Not at hla
      have := hmid l hlR hlz hla.1 hla.2
      rw [hfar.eq_zero l hlR hla.1 hla.2, mul_zero, add_zero] at this
      exact mul_ne_zero hsc (fun x => by simp [x] at hcl) this
  have hcard := hA.other d hdC hdm hdc hdf
  have hmemd : ∀ y ∈ R.erase s, (y = l ∨ y = q) → y ≠ a → y ≠ b →
      y ∈ supp v (R.erase s) d := fun y hy hy' e1 e2 => mem_supp.2 ⟨hy, fun e => by
    have hyz : y ≠ z := by omega
    have := hmid y hy hyz e1 e2
    rw [e, mul_zero, add_zero] at this
    refine mul_ne_zero hsc (fun x => ?_) this
    rcases hy' with rfl | rfl
    · simp [x] at hcl
    · simp [x] at hcq⟩
  have hendd : ∀ y, y = a ∨ y = b → y ≠ l → y ≠ q → y ∈ supp v (R.erase s) d :=
    fun y hy e1 e2 => by
      have hyR : y ∈ R.erase s := by rcases hy with rfl | rfl; exacts [haR, hbR]
      have hyz : y ≠ z := by
        rintro rfl
        rcases hy with x | x
        · exact hlq ((x ▸ haend).adj_unique hzl hzq)
        · exact hlq ((x ▸ hbend).adj_unique hzl hzq)
      refine mem_supp.2 ⟨hyR, fun e => ?_⟩
      have := hodd y hy
      rw [e, hn0 y hyR e1 hyz e2] at this
      norm_num at this
  have hsmall : ∀ y ∈ supp v (R.erase s) d, y = a ∨ y = b ∨ y = l ∨ y = q := fun y hy => by
    obtain ⟨hyR, hne⟩ := mem_supp.1 hy
    by_contra hcon
    push Not at hcon
    have hyz : y ≠ z := fun e => hne (e ▸ hcentre)
    have := hmid y hyR hyz hcon.1 hcon.2.1
    rw [hn0 y hyR hcon.2.2.1 hyz hcon.2.2.2, mul_zero, zero_add] at this
    exact mul_ne_zero (fun x => by simp [x] at hsd) hne this
  -- one of the halves is a single row
  have short : ∀ {X Y : List ℕ} {l q a b : ℕ}, X.head? = some l → X.getLast? = some a →
      Y.head? = some q → Y.getLast? = some b →
      GrowPair (wts v (C.erase i) X) (wts v (C.erase i) Y) →
      X.Nodup → Y.Nodup → l = a → q ≠ b → ip v (C.erase i) b b = 2 :=
    fun {X Y l q a b} hl ha hq hb hg hX hY hla hqb => by
      have hX1 : X = [l] := by
        obtain ⟨X', rfl⟩ := List.head?_eq_some_iff.1 hl
        by_contra hne
        obtain ⟨x, X'', rfl⟩ := List.exists_cons_of_ne_nil (fun e : X' = [] => hne (by rw [e]))
        rw [List.getLast?_cons_cons] at ha
        exact (List.nodup_cons.1 hX).1 (hla ▸ List.mem_of_getLast? ha)
      rw [hX1] at hg
      have hm : ip v (C.erase i) b b ∈ wts v (C.erase i) Y :=
        List.mem_map_of_mem (List.mem_of_getLast? hb)
      rw [hg.eq_replicate] at hm
      exact List.eq_of_mem_replicate hm
  have unit_end : ∀ {x y}, IsPairCol v (R.erase s) (C.erase i) f x y → ip v (C.erase i) y y = 2 →
      v y d ≠ 0 → v x c ≠ 0 → v y c = 0 → ¬ Adj v (R.erase s) (C.erase i) y x →
      v x d * v x d = 1 := fun {x y} hp' h2 hyd hxc hyc hn => by
    obtain ⟨j, hj, -, -, hxj, -, h0', -⟩ := hp'.symm.exists_other h' h2 hn
    obtain rfl : d = j := by_contra fun e => hyd (h0' d hdC hdf e)
    exact hxj
  have hXnd : X.Nodup := List.nodup_reverse.1 hndA.1
  have hYnd : Y.Nodup := (List.nodup_cons.1 hndA.2.1).2
  have hlb : l ≠ b := hndA.2.2 l (List.mem_reverse.2 (List.mem_of_head? hl)) b
    (List.mem_cons_of_mem _ (List.mem_of_getLast? hb))
  have hqa : q ≠ a := (hndA.2.2 a (List.mem_reverse.2 (List.mem_of_getLast? ha)) q
    (List.mem_cons_of_mem _ (List.mem_of_head? hq))).symm
  have hnab : ∀ {x y}, (x = a ∧ y = b) ∨ (x = b ∧ y = a) →
      ¬ Adj v (R.erase s) (C.erase i) x y := fun hxy hh => by
    -- the two ends of a path of three or more rows are not neighbours
    have := hndA.2.2 a (List.mem_reverse.2 (List.mem_of_getLast? ha)) z List.mem_cons_self
    have : z ≠ b := fun e => (List.nodup_cons.1 hndA.2.1).1 (e ▸ List.mem_of_getLast? hb)
    rcases hxy with ⟨ex, ey⟩ | ⟨ex, ey⟩ <;> rw [ex, ey] at hh
    · have := lt_iff_lt_of_isChain hch.1 (s := z) (fun hm => hndA.2.2 z hm z List.mem_cons_self rfl)
        a (List.mem_reverse.2 (List.mem_of_getLast? ha)) l
        (List.mem_reverse.2 (List.mem_of_head? hl))
      have := lt_iff_lt_of_isChain (List.isChain_cons.1 hch.2.1).2 (s := z)
        (List.nodup_cons.1 hndA.2.1).1 b (List.mem_of_getLast? hb) q (List.mem_of_head? hq)
      rcases hh with ⟨e', -⟩ | ⟨e', -⟩ <;> rcases hzl with ⟨e₁, -⟩ | ⟨e₁, -⟩ <;>
        rcases hzq with ⟨e₂, -⟩ | ⟨e₂, -⟩ <;> omega
    · have := lt_iff_lt_of_isChain hch.1 (s := z) (fun hm => hndA.2.2 z hm z List.mem_cons_self rfl)
        a (List.mem_reverse.2 (List.mem_of_getLast? ha)) l
        (List.mem_reverse.2 (List.mem_of_head? hl))
      have := lt_iff_lt_of_isChain (List.isChain_cons.1 hch.2.1).2 (s := z)
        (List.nodup_cons.1 hndA.2.1).1 b (List.mem_of_getLast? hb) q (List.mem_of_head? hq)
      rcases hh with ⟨e', -⟩ | ⟨e', -⟩ <;> rcases hzl with ⟨e₁, -⟩ | ⟨e₁, -⟩ <;>
        rcases hzq with ⟨e₂, -⟩ | ⟨e₂, -⟩ <;> omega
  by_cases hla : l = a
  · by_cases hqb : q = b
    · -- three rows: `d` has no room
      have hsub : supp v (R.erase s) d ⊆ {l, q} := fun y hy => by
        simp only [mem_insert, mem_singleton]
        rcases hsmall y hy with e | e | e | e <;> omega
      have := card_le_card hsub
      have := card_le_two (a := l) (b := q)
      omega
    · have hb2 := short hl ha hq hb hA.grow hXnd hYnd hla hqb
      have hbd := (mem_supp.1 (hendd b (.inr rfl) hlb.symm (Ne.symm hqb))).2
      have hbc : v b c = 0 := hn0 b hbR hlb.symm
        (fun e => hlq ((e ▸ hbend).adj_unique hzl hzq)) (Ne.symm hqb)
      exact notboth a (.inl rfl) (hla ▸ hcl)
        (unit_end hfar hb2 hbd (fun e => by simp [hla, e] at hcl) hbc (hnab (.inr ⟨rfl, rfl⟩)))
  · by_cases hqb : q = b
    · have ha2 := short hq hb hl ha hA.grow.symm hYnd hXnd hqb hla
      have had := (mem_supp.1 (hendd a (.inl rfl) (Ne.symm hla) hqa.symm)).2
      have hac : v a c = 0 := hn0 a haR (Ne.symm hla)
        (fun e => hlq ((e ▸ haend).adj_unique hzl hzq)) hqa.symm
      exact notboth b (.inr rfl) (hqb ▸ hcq)
        (unit_end hfar.symm ha2 had (fun e => by simp [hqb, e] at hcq) hac
          (hnab (.inl ⟨rfl, rfl⟩)))
    · -- both neighbours of the centre are interior
      have hsub : ({l, q, a, b} : Finset ℕ) ⊆ supp v (R.erase s) d := by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨hmemd l hlR (.inl rfl) hla hlb, hmemd q hqR (.inr rfl) hqa hqb,
          hendd a (.inl rfl) (Ne.symm hla) hqa.symm, hendd b (.inr rfl) hlb.symm (Ne.symm hqb)⟩
      have := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hlq, hla, hlb]),
        card_insert_of_notMem (by simp [hqa, hqb]), card_pair hab] at this
      omega

/-- A heavy pair of the two ends, both of square three, is impossible without a row undoing a
growth when every heavy pair joins two ends. -/
private theorem not_heavy_ends (h : IsConfig v R C) (hirr : Irreducible v R C) {Z : List ℕ}
    (hZ : IsStd v R C Z) (hp : IsHeavyPair v R C i s t)
    (hall : ∀ i s t, IsHeavyPair v R C i s t → IsEnd v R C s ∧ IsEnd v R C t)
    (hnb : bridges v R C = ∅) (hs : ip v C s s = 3) (ht : ip v C t t = 3)
    (hF : NoFork v (R.erase s) (C.erase i)) (hgh : GrowOrHeavyEnds v (R.erase s) (C.erase i)) :
    False := by
  obtain ⟨hse, hte⟩ := hall i s t hp
  have hirr' := hp.irreducible h hirr hnb
  have hp := hp.1
  have h' := hp.isConfig_drop h (by omega)
  obtain ⟨Z', hZ'⟩ := hZ.exists_drop hp hse
  have htR := hp.right_mem_drop
  have htend : IsEnd v (R.erase s) (C.erase i) t :=
    hte.restrict (erase_subset _ _) hp.prod_drop htR
  have ht2 : ip v (C.erase i) t t = 2 := by rw [hp.ip_self_drop htR, if_pos rfl, ht]; norm_num
  obtain ⟨h₁, x, T, hg⟩ := hgh.resolve_right fun hh => by linarith [hh t htend]
  obtain ⟨h₂, hh₂, hh₂₁, hxh₂, hTh₂, -, h0x, hnbx, hzx⟩ :=
    hg.toIsPairCol.exists_other h' hg.left_two hg.not_adj
  have hh₁C := hg.mem
  have e1 := ip_erase (v := v) hp.mem s s
  rw [hs, hp.left_sq] at e1
  obtain ⟨c₁, hc₁, hsc⟩ : ∃ c ∈ C.erase i, v s c * v s c ≠ 0 :=
    exists_ne_zero_of_sum_ne_zero (by rw [← ip, e1]; norm_num)
  obtain ⟨hsc₁, c₂, hc₂, hc₂₁, hsc₂, h0s⟩ :=
    exists_other_of_ip_two hc₁ (by rw [e1]; norm_num) fun e => hsc (by simp [e])
  have h2 : 2 ≤ Z.length := by
    rw [← List.toFinset_card_of_nodup hZ.nodup, hZ.rows]
    exact (card_pair hp.ne).symm.le.trans
      (card_le_card (by simp [insert_subset_iff, hp.left_mem, hp.right_mem]))
  obtain ⟨e, -, he⟩ := exists_adj_of_isChain hZ.chain h2
    (List.mem_toFinset.1 (hZ.rows.symm ▸ hp.left_mem))
  have h2' : 2 ≤ Z'.length := by
    rw [← List.toFinset_card_of_nodup hZ'.nodup, hZ'.rows]
    exact (card_pair hg.toIsPairCol.ne).symm.le.trans
      (card_le_card (by simp [insert_subset_iff, hg.left_mem, hg.right_mem]))
  have het : e ≠ t := fun e' => by
    obtain ⟨w, -, hw⟩ := exists_adj_of_isChain hZ'.chain h2'
      (List.mem_toFinset.1 (hZ'.rows.symm ▸ htR))
    have := hp.adj_drop_iff.1 hw
    exact this.2.2 (hte.adj_unique this.1 ((e' ▸ he : Adj v R C s t)).symm)
  have hdot : ∀ y, dot v (C.erase i) (v s) y = ip v C s y - v s i * v y i := fun y => by
    rw [dot, ← ip, ip_erase hp.mem]
  have hzero : ∀ y ∈ R.erase s, y ≠ e → y ≠ t → dot v (C.erase i) (v s) y = 0 :=
    fun y hy e1 e2 => by
      obtain ⟨hys, hyR⟩ := mem_erase.1 hy
      rw [hdot, h.ip_eq_zero_of_not_adj hp.left_mem hyR hys.symm fun hh =>
        e1 (hse.adj_unique hh he), hp.eq_zero y hyR hys e2, mul_zero, sub_zero]
  have hunit : ∀ y, y = e ∨ y = t → (dot v (C.erase i) (v s) y) ^ 2 = 1 := fun y hy => by
    rcases hy with rfl | rfl
    · rw [hdot, he.spec.2.2.2.1, hp.eq_zero y he.spec.2.1 he.spec.2.2.1.symm het]
      ring
    · rw [hdot, h.ip_eq_zero_of_not_adj hp.left_mem hp.right_mem hp.ne fun hh =>
        het (hse.adj_unique he hh)]
      rcases mul_self_eq_one_iff.1 hp.left_sq with p | p <;>
        rcases mul_self_eq_one_iff.1 hp.right_sq with p' | p' <;> simp [p, p']
  have hxet : x = e ∨ x = t := by
    rcases hZ'.eq_head_or_last hg.isEnd with hx | hx <;>
      rcases hZ'.eq_head_or_last htend with ht' | ht' <;>
      rcases hZ'.eq_head_or_last (hp.isEnd_drop_of_adj he) with he' | he'
    all_goals rw [hx] at *
    all_goals
      first
        | exact .inl (Option.some.inj he')
        | exact .inr (Option.some.inj ht')
        | exact absurd (Option.some.inj (he'.symm.trans ht')) het
  have hT3 := hg.right_three
  have hTt : T ≠ t := fun e' => by rw [e'] at hT3; omega
  have hxT := hg.toIsPairCol.ne
  have hTR := hg.right_mem
  have hxR := hg.left_mem
  obtain ⟨hh₁i, hh₁C0⟩ := mem_erase.1 hh₁C
  -- `s` meets the column `h₁`
  have hsh : v s h₁ ≠ 0 := fun hsh => by
    have hpair : IsPairCol v R C h₁ x T := ⟨hh₁C0, mem_of_mem_erase hxR, mem_of_mem_erase hTR,
      hxT, hg.left_sq, hg.right_sq, fun r hr a b => by
        by_cases hrs : r = s
        · exact hrs ▸ hsh
        · exact hg.eq_zero r (mem_erase.2 ⟨hrs, hr⟩) a b⟩
    have hTold : ip v C T T = ip v (C.erase i) T T := by
      rw [hp.ip_self_drop hTR, if_neg hTt, sub_zero]
    rcases hxet with hx | hx
    · -- remove `x` and `h₁`: the entries of `s` meet a single end of square two
      have h'' := hg.isConfig h'
      have hh₂C : h₂ ∈ (C.erase i).erase h₁ := mem_erase.2 ⟨hh₂₁, hh₂⟩
      have hd : ∀ y, dot v ((C.erase i).erase h₁) (v s) y = dot v (C.erase i) (v s) y :=
        fun y => by rw [dot, dot, sum_erase _ (by rw [hsh, zero_mul])]
      have htx : t ≠ x := fun e' => het (hx.symm.trans e'.symm)
      have htR'' : t ∈ (R.erase s).erase x := mem_erase.2 ⟨htx, htR⟩
      have hw := h''.eq_zero_of_single htR''
        (fun y hy hyt => by
          rw [hd]
          exact hzero y (mem_of_mem_erase hy) (hx ▸ (mem_erase.1 hy).1) hyt)
        (.inr ⟨htend.restrict (erase_subset _ _) hg.toIsPairCol.prod_drop htR'', by
          rw [hd, hunit t (.inr rfl), hg.toIsPairCol.ip_self_drop htR'', if_neg hTt.symm, ht2]
          norm_num⟩)
      refine absurd (hunit x (.inl hx)) ?_
      have : dot v (C.erase i) (v s) x = 0 := sum_eq_zero fun l hl => by
        by_cases hl1 : l = h₁
        · rw [hl1, hsh, zero_mul]
        · rw [hw l (mem_erase.2 ⟨hl1, hl⟩), zero_mul]
      rw [this]
      norm_num
    · -- `h₁` would be a heavy pair at an interior row
      subst hx
      have := (hall h₁ x T ⟨hpair, by omega, by omega⟩).2
      have hTs := (mem_erase.1 hTR).1
      rcases hZ.eq_head_or_last this with a | a <;>
        rcases hZ.eq_head_or_last hse with b | b <;> rcases hZ.eq_head_or_last hte with c | c
      all_goals rw [a] at *
      all_goals
        first
          | exact hTs (Option.some.inj b)
          | exact hTt (Option.some.inj c)
          | exact hp.ne (Option.some.inj (b.symm.trans c))
  -- and exactly one of the two columns at `x`
  have hsh₁ : v s h₁ * v s h₁ = 1 := by
    rcases (show h₁ = c₁ ∨ h₁ = c₂ from by_contra fun hh => by
      push Not at hh; exact hsh (h0s h₁ hh₁C hh.1 hh.2)) with rfl | rfl
    exacts [hsc₁, hsc₂]
  have e3 := ip_erase (v := v) hh₁C s s
  rw [e1, hsh₁] at e3
  obtain ⟨d, hd, hsd⟩ : ∃ d ∈ (C.erase i).erase h₁, v s d * v s d ≠ 0 :=
    exists_ne_zero_of_sum_ne_zero (by rw [← ip, e3]; norm_num)
  obtain ⟨hd₁, hdC⟩ := mem_erase.1 hd
  obtain ⟨-, d', -, hd'₁, hsd', h0d⟩ := exists_other_of_ip_two hh₁C (by rw [e1]; norm_num) hsh
  obtain rfl : d = d' := by_contra fun e' => hsd (by rw [h0d d hdC hd₁ e']; ring)
  have hdotd : ∀ y, dot v (C.erase i) (v s) y = v s h₁ * v y h₁ + v s d * v y d := fun y =>
    sum_eq_add h₁ d hd₁.symm (fun l hl hne => by rw [h0d l hl hne.1 hne.2, zero_mul])
      (fun hh => absurd hh₁C hh) (fun hh => absurd hdC hh)
  have hdh₂ : d ≠ h₂ := fun e' => by
    subst e'
    obtain ⟨k, hk⟩ := even_of_units hsh₁ hg.left_sq hsd' hxh₂
    have := hunit x hxet
    rw [hdotd, hk] at this
    have h4 : (4 : ℤ) ∣ 1 := ⟨k * k, by rw [← this]; ring⟩
    norm_num at h4
  have hxd : v x d = 0 := h0x d hdC hd₁ hdh₂
  obtain ⟨y0, hy0, hy0x⟩ : ∃ y0, (y0 = e ∨ y0 = t) ∧ y0 ≠ x := by
    rcases hxet with rfl | rfl
    exacts [⟨t, .inr rfl, het.symm⟩, ⟨e, .inl rfl, het⟩]
  have hy0R : y0 ∈ R.erase s := by
    rcases hy0 with rfl | rfl
    exacts [mem_erase.2 ⟨he.spec.2.2.1.symm, he.spec.2.1⟩, htR]
  have hothers : ∀ y ∈ R.erase s, y ≠ T → y ≠ y0 → v y d = 0 := fun y hy a b => by
    by_cases hyx : y = x
    · exact hyx ▸ hxd
    have := hzero y hy (by omega) (by omega)
    rw [hdotd, hg.eq_zero y hy hyx a, mul_zero, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left fun x' => by simp [x'] at hsd'
  by_cases hTy : T = y0
  · -- `d` would meet the end `T` only, with an entry of size two
    subst hTy
    have hcs := h'.col_single hdC hTR fun r hr hrT => hothers r hr hrT hrT
    have hTd : v T d ≠ 0 := fun e' => by
      obtain ⟨r, hr⟩ := h'.supp_nonempty hdC
      obtain ⟨hrR, hrd⟩ := mem_supp.1 hr
      by_cases hrT : r = T
      · exact hrd (hrT ▸ e')
      · exact hrd (hothers r hrR hrT hrT)
    have hTend : IsEnd v (R.erase s) (C.erase i) T := by
      rcases hy0 with rfl | rfl
      exacts [hp.isEnd_drop_of_adj he, htend]
    have hge : v T h₁ ^ 2 + v T d ^ 2 ≤ ip v (C.erase i) T T := by
      rw [sq, sq, ← sum_pair (f := fun l => v T l * v T l) hd₁.symm]
      exact sum_le_sum_of_subset_of_nonneg (by simp [insert_subset_iff, hh₁C, hdC])
        fun l _ _ => mul_self_nonneg _
    have := hcs.2 hTend
    rw [sq (v T h₁), hg.right_sq] at hge
    omega
  · have hT0 := hzero T hTR (by omega) hTt
    rw [hdotd] at hT0
    have hTd : v T d * v T d = 1 := by
      rcases mul_self_eq_one_iff.1 hsh₁ with a | a <;>
        rcases mul_self_eq_one_iff.1 hg.right_sq with b | b <;>
        rcases mul_self_eq_one_iff.1 hsd' with c | c <;> rw [a, b, c] at hT0 <;>
        rcases (show v T d = 1 ∨ v T d = -1 by omega) with p | p <;> simp [p]
    have hy0d : v y0 d * v y0 d = 1 := by
      have := hunit y0 hy0
      rw [hdotd, hg.eq_zero y0 hy0R hy0x (Ne.symm hTy), mul_zero, zero_add] at this
      calc v y0 d * v y0 d = (v s d * v s d) * (v y0 d * v y0 d) := by rw [hsd', one_mul]
        _ = (v s d * v y0 d) ^ 2 := by ring
        _ = 1 := this
    have hend0 : IsEnd v (R.erase s) (C.erase i) y0 := by
      rcases hy0 with rfl | rfl
      exacts [hp.isEnd_drop_of_adj he, htend]
    exact hy0x (hF h₁ d x T y0 hg.toIsPairCol
      ⟨hdC, hTR, hy0R, hTy, hTd, hy0d, hothers⟩ hg.isEnd hend0).symm

/-- A single path of excess `-1` in which no row undoes a growth. -/
private theorem levelOne_base (h : IsConfig v R C) (hirr : Irreducible v R C) {Z : List ℕ}
    (hZ : IsStd v R C Z) (hnb : bridges v R C = ∅) (hI : configExcess v R C = -1)
    (hG : ¬ ∃ i s t, IsGrow v R C i s t) : IsShapeMinusOne v R C := by
  -- the two possible removals of a heavy pair
  have key : ∀ {i s t}, IsHeavyPair v R C i s t →
      (ip v C s s = 3 ∧ bridges v (R.erase s) (C.erase i) = ∅) ∨
        (ip v C s s = 4 ∧ IsTypeA v (R.erase s) (C.erase i)) := by
    intro i s t hp
    have h' := hp.1.isConfig_drop h hp.2.2
    have hirr' := hp.irreducible h hirr hnb
    have hlb := neg_three_le_level h' hirr'
    have hle := level_drop_le h hnb hp
    have h3 := hp.2.1
    have h5 : ip v C s s ≤ 4 := by
      by_contra hgt
      have := (isTypeA_of_level_le h' hirr' (by omega)).2.configExcess_eq
      rw [hp.1.configExcess_drop] at this
      omega
    have hb0 : bridges v (R.erase s) (C.erase i) = ∅ := by
      refine eq_empty_of_forall_notMem fun b hb => hG ?_
      rcases (show ip v C s s = 3 ∨ ip v C s s = 4 by omega) with e | e
      · exact exists_isGrow_of_bridge_three h hp.1 hp.2.2 e hnb (mem_bridges.1 hb)
      · exact exists_isGrow_of_bridge_four h hirr hZ hp e hnb (mem_bridges.1 hb)
    rcases (show ip v C s s = 3 ∨ ip v C s s = 4 by omega) with e | e
    · exact .inl ⟨e, hb0⟩
    · refine .inr ⟨e, (isTypeA_of_level_le h' hirr' ?_).2⟩
      rw [level, hb0, card_empty, hp.1.configExcess_drop, hI, e]
      norm_num
  have two : ∀ {i s t}, IsHeavyPair v R C i s t → ip v C s s = 3 →
      bridges v (R.erase s) (C.erase i) = ∅ →
      IsTwoPaths v (R.erase s) (C.erase i) ∨ (IsShape v (R.erase s) (C.erase i) ∧
        NoFork v (R.erase s) (C.erase i) ∧ GrowOrHeavyEnds v (R.erase s) (C.erase i)) :=
    fun {i s t} hp e hb0 => levelTwo (hp.1.isConfig_drop h hp.2.2) (hp.irreducible h hirr hnb)
      hb0 (by rw [hp.1.configExcess_drop, hI, e]; norm_num)
  by_cases hsplit : ∃ i s t, IsHeavyPair v R C i s t ∧ ¬ IsEnd v R C s
  · obtain ⟨i, s, t, hp, hse⟩ := hsplit
    rcases key hp with ⟨e3, hb0⟩ | ⟨-, hA⟩
    swap
    · obtain ⟨W, hW⟩ := hA.exists_isStd
      exact absurd (hp.1.isEnd_of_isStd hW) hse
    rcases two hp e3 hb0 with ⟨g, f, X, Y, P, hGr⟩ | ⟨hS, -⟩
    swap
    · obtain ⟨W, hW⟩ := hS.exists_isStd
      exact absurd (hp.1.isEnd_of_isStd hW) hse
    obtain ⟨a, b, hsa, hsb, hab⟩ : ∃ a b, Adj v R C s a ∧ Adj v R C s b ∧ a ≠ b := by
      by_contra hcon
      push Not at hcon
      exact hse (isEnd_of_adj_unique hp.1.left_mem fun a b x y => hcon a b x y)
    have e1 := ip_erase (v := v) hp.1.mem s s
    rw [e3, hp.1.left_sq] at e1
    obtain ⟨c₁, hc₁, hsc⟩ : ∃ c ∈ C.erase i, v s c * v s c ≠ 0 :=
      exists_ne_zero_of_sum_ne_zero (by rw [← ip, e1]; norm_num)
    obtain ⟨hsc₁, c₂, hc₂, hne, hsc₂, h0⟩ :=
      exists_other_of_ip_two hc₁ (by rw [e1]; norm_num) fun e => hsc (by simp [e])
    exact isShapeMinusOne_of_split
      { config := h, irreducible := hp.irreducible h hirr hnb, pair := hp.1, three := e3
        three' := hp.2.2, adj₁ := hsa, adj₂ := hsb, adj_ne := hab
        col₁ := hc₁, col₂ := hc₂, col_ne := hne.symm, sq₁ := hsc₁, sq₂ := hsc₂
        eq_zero := h0, exists_isStd := ⟨Z, hZ⟩, no_grow := hG } hGr
  push Not at hsplit
  have hall : ∀ i s t, IsHeavyPair v R C i s t → IsEnd v R C s ∧ IsEnd v R C t := fun i s t hp =>
    ⟨hsplit i s t hp, hsplit i t s ⟨hp.1.symm, hp.2.2, hp.2.1⟩⟩
  exfalso
  rcases exists_move h hirr hnb (by omega) with hA | ⟨g, f, X, Y, P, hGr⟩ | hg | ⟨i, s, t, hp⟩
  · rw [hA.configExcess_eq] at hI; omega
  · rw [(hGr.eq_of_irreducible h hirr).2.2] at hI; omega
  · exact hG hg
  obtain ⟨hse, hte⟩ := hall i s t hp
  rcases key hp with ⟨es, hb0⟩ | ⟨e4, hA⟩
  swap
  · exact not_heavy_four h hirr hZ hI hp e4 hse hte hA
  have hp' : IsHeavyPair v R C i t s := ⟨hp.1.symm, hp.2.2, hp.2.1⟩
  rcases key hp' with ⟨et, -⟩ | ⟨e4, hA⟩
  swap
  · exact not_heavy_four h hirr hZ hI hp' e4 hte hse hA
  obtain ⟨Z', hZ'⟩ := hZ.exists_drop hp.1 hse
  rcases two hp es hb0 with hP | ⟨-, hF, hgh⟩
  · exact hP.not_isStd hZ'
  · exact not_heavy_ends h hirr hZ hp hall hnb es et hF hgh

/-- **A single path of excess `-1`** without bridges has one of the three shapes. -/
theorem levelOne (h : IsConfig v R C) (hirr : Irreducible v R C) {Z : List ℕ}
    (hZ : IsStd v R C Z) (hnb : bridges v R C = ∅) (hI : configExcess v R C = -1) :
    IsShapeMinusOne v R C := by
  induction hn : R.card using Nat.strong_induction_on generalizing R C Z with
  | _ n ih =>
    by_cases hG : ∃ i s t, IsGrow v R C i s t
    · obtain ⟨i, s, t, hg⟩ := hG
      have hI' := hg.configExcess.trans hI
      obtain ⟨j, u, hb⟩ := hg.exists_growBack h hirr fun hA => by
        rw [hA.configExcess_eq] at hI'; omega
      obtain ⟨Z', hZ'⟩ := hZ.exists_drop hg.toIsPairCol hg.isEnd
      exact (ih _ (hn ▸ card_erase_lt_of_mem hg.left_mem) (hg.isConfig h) (hg.irreducible h hirr)
        hZ' (hg.bridges_eq_empty h hnb) hI' rfl).growBack hb
    · exact levelOne_base h hirr hZ hnb hI hG

end Knot.SliceRibbon.Lisca
