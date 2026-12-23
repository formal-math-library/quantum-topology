/-
Bridges of a configuration.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Pair

/-!
# Bridges

A bridge is a row of square at least three that shares a column with its two neighbours and with
nothing else, the entries alternating in sign.  The two halves of the path of a bridge carry
grown strings and, with the column of the bridge, fill as many columns as they have rows; in
particular a path has at most one bridge.

## Main results

* `Knot.SliceRibbon.Lisca.IsBridge.exists_isBridged`: the path of a bridge.
* `Knot.SliceRibbon.Lisca.IsBridged.eq_of_isBridge`: a path has at most one bridge.
-/

open Finset

namespace Knot.SliceRibbon.Lisca

variable {v : ℕ → ℕ → ℤ} {R C P : Finset ℕ} {X Y : List ℕ} {r k : ℕ}

/-- A row of square at least three with a column meeting it and both its neighbours, with
alternating unit entries, and nothing else. -/
def IsBridge (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (r : ℕ) : Prop :=
  ∃ k ∈ C, ∃ l q, l ≠ q ∧ Adj v R C r l ∧ Adj v R C r q ∧
    (∀ x ∈ R, x ≠ l → x ≠ r → x ≠ q → v x k = 0) ∧
    v l k * v r k = -1 ∧ v r k * v q k = -1 ∧ 3 ≤ ip v C r r

/-- The path of the bridge `r` with column `k`: two halves `X` and `Y`, starting beside `r`, with
grown strings, living in the columns `P`, which the bridge meets in `k` only. -/
structure IsBridged (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (r k : ℕ) (X Y : List ℕ) (P : Finset ℕ) :
    Prop where
  /-- The first half is a chain from the bridge. -/
  chain_left : (r :: X).IsChain (Adj v R C)
  /-- The second half is a chain from the bridge. -/
  chain_right : (r :: Y).IsChain (Adj v R C)
  /-- No row occurs twice. -/
  nodup : (r :: (X ++ Y)).Nodup
  /-- The first half is closed but for the bridge. -/
  closed_left : ∀ x ∈ X, ∀ y, Adj v R C x y → y = r ∨ y ∈ X
  /-- The second half is closed but for the bridge. -/
  closed_right : ∀ x ∈ Y, ∀ y, Adj v R C x y → y = r ∨ y ∈ Y
  /-- The bridge and the halves consist of rows. -/
  mem_rows : ∀ x ∈ r :: (X ++ Y), x ∈ R
  /-- The halves use some of the columns. -/
  subset : P ⊆ C
  /-- As many columns as rows in the halves. -/
  card_eq : P.card = X.length + Y.length
  /-- The column of the bridge is one of them. -/
  col_mem : k ∈ P
  /-- The entry of the bridge there is a unit. -/
  col_sq : v r k * v r k = 1
  /-- The halves vanish outside these columns. -/
  zero_outside : ∀ x ∈ X ++ Y, ∀ j ∈ C, j ∉ P → v x j = 0
  /-- The bridge meets none of the others among them. -/
  zero_bridge : ∀ j ∈ P, j ≠ k → v r j = 0
  /-- The other rows vanish on these columns. -/
  zero_rest : ∀ x ∈ R, x ∉ r :: (X ++ Y) → ∀ j ∈ P, v x j = 0
  /-- The strings of the halves are grown. -/
  grow : GrowPair (wts v C X) (wts v C Y)
  /-- The column of the bridge meets the first rows of the halves, alternating in sign. -/
  near : ∀ a ∈ X.head?, ∀ b ∈ Y.head?, v a k * v r k = -1 ∧ v r k * v b k = -1 ∧
    ∀ x ∈ R, x ≠ a → x ≠ r → x ≠ b → v x k = 0
  /-- The last rows share a column of two entries. -/
  far : ∀ a ∈ X.getLast?, ∀ b ∈ Y.getLast?, ∃ f ∈ P, f ≠ k ∧ IsPairCol v R C f a b
  /-- The other columns meet both halves. -/
  other : ∀ j ∈ P, j ≠ k → (∃ x ∈ X, v x j ≠ 0) ∧ ∃ y ∈ Y, v y j ≠ 0

/-- The halves can be exchanged. -/
theorem IsBridged.symm (hB : IsBridged v R C r k X Y P) : IsBridged v R C r k Y X P where
  chain_left := hB.chain_right
  chain_right := hB.chain_left
  nodup := ((List.perm_append_comm (l₁ := X) (l₂ := Y)).cons r).nodup_iff.1 hB.nodup
  closed_left := hB.closed_right
  closed_right := hB.closed_left
  mem_rows x hx :=
    hB.mem_rows x (((List.perm_append_comm (l₁ := Y) (l₂ := X)).cons r).mem_iff.1 hx)
  subset := hB.subset
  card_eq := by rw [hB.card_eq, Nat.add_comm]
  col_mem := hB.col_mem
  col_sq := hB.col_sq
  zero_outside x hx := hB.zero_outside x (List.perm_append_comm.mem_iff.1 hx)
  zero_bridge := hB.zero_bridge
  zero_rest x hx hx' := hB.zero_rest x hx fun h =>
    hx' (((List.perm_append_comm (l₁ := X) (l₂ := Y)).cons r).mem_iff.1 h)
  grow := hB.grow.symm
  near a ha b hb := by
    obtain ⟨h1, h2, h3⟩ := hB.near b hb a ha
    exact ⟨by rw [mul_comm]; exact h2, by rw [mul_comm]; exact h1,
      fun x hx e1 e2 e3 => h3 x hx e3 e2 e1⟩
  far a ha b hb := by
    obtain ⟨f, hf, hfk, hp⟩ := hB.far b hb a ha
    exact ⟨f, hf, hfk, hp.symm⟩
  other j hj hjk := (hB.other j hj hjk).symm

/-- The three rows of the column of a bridge when the left one has square two. -/
private theorem exists_isBridged_step (h : IsConfig v R C) {l q : ℕ} (hk : k ∈ C) (hlq : l ≠ q)
    (hl : Adj v R C r l) (hq : Adj v R C r q)
    (h0k : ∀ x ∈ R, x ≠ l → x ≠ r → x ≠ q → v x k = 0) (hs1 : v l k * v r k = -1)
    (hs2 : v r k * v q k = -1) (h3 : 3 ≤ ip v C r r) (h2 : ip v C l l = 2) :
    ∃ X Y P, IsBridged v R C r k (l :: X) (q :: Y) P := by
  obtain ⟨hrR, hlR, hrl, hiprl, -⟩ := hl.spec
  obtain ⟨-, hqR, hrq, -, -⟩ := hq.spec
  have hlk : v l k ≠ 0 := fun e => by simp [e] at hs1
  obtain ⟨hlk1, g, hg, hgk, hlg1, h0l⟩ := exists_other_of_ip_two hk h2 hlk
  have hrk1 : v r k * v r k = 1 := by
    calc v r k * v r k = (v l k * v l k) * (v r k * v r k) := by rw [hlk1, one_mul]
      _ = (v l k * v r k) * (v l k * v r k) := by ring
      _ = 1 := by rw [hs1]; ring
  have hqk1 : v q k * v q k = 1 := by
    calc v q k * v q k = (v r k * v r k) * (v q k * v q k) := by rw [hrk1, one_mul]
      _ = (v r k * v q k) * (v r k * v q k) := by ring
      _ = 1 := by rw [hs2]; ring
  have hlg : v l g ≠ 0 := fun e => by simp [e] at hlg1
  have hip : ∀ x, ip v C l x = v l k * v x k + v l g * v x g := fun x => by
    rw [ip, sum_eq_add k g hgk.symm (fun j hj hne => by rw [h0l j hj hne.1 hne.2, zero_mul])
      (fun hh => absurd hk hh) (fun hh => absurd hg hh)]
  have hrg : v r g = 0 := by
    have := hip r
    rw [ip_comm, hiprl, hs1] at this
    exact (mul_eq_zero.1 (by linarith : v l g * v r g = 0)).resolve_left hlg
  have hnlq : ¬ Adj v R C l q := by
    rcases hl with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases hq with ⟨e', -⟩ | ⟨e', -⟩ <;>
      rintro (⟨e'', -⟩ | ⟨e'', -⟩) <;> omega
  have hlqg : v l g * v q g = -(v l k * v q k) := by
    have := hip q
    rw [h.ip_eq_zero_of_not_adj hlR hqR hlq hnlq] at this
    linarith
  have hqg1 : v q g * v q g = 1 := by
    calc v q g * v q g = (v l g * v l g) * (v q g * v q g) := by rw [hlg1, one_mul]
      _ = (v l g * v q g) * (v l g * v q g) := by ring
      _ = (v l k * v l k) * (v q k * v q k) := by rw [hlqg]; ring
      _ = 1 := by rw [hlk1, hqk1, one_mul]
  have hnb : ∀ x, Adj v R C l x → x ≠ r → x ≠ q ∧ v l g * v x g = -1 := fun x hx hxr => by
    obtain ⟨-, hxR, hlx, hm, -⟩ := hx.spec
    have hxq : x ≠ q := fun e => hnlq (e ▸ hx)
    rw [hip, h0k x hxR hlx.symm hxr hxq, mul_zero, zero_add] at hm
    exact ⟨hxq, hm⟩
  have hzero : ∀ x ∈ R, x ≠ l → x ≠ q → (Adj v R C l x → x = r) → v x g = 0 :=
    fun x hx hxl hxq hno => by
      by_cases hxr : x = r
      · exact hxr ▸ hrg
      · have := hip x
        rw [h.ip_eq_zero_of_not_adj hlR hx hxl.symm fun ha => hxr (hno ha),
          h0k x hx hxl hxr hxq, mul_zero, zero_add] at this
        exact (mul_eq_zero.1 this.symm).resolve_left hlg
  rcases eq_or_lt_of_le (h.two_le q hqR) with hq2 | hq3
  · -- both halves are single rows
    obtain ⟨-, g', hg', -, -, h0q⟩ :=
      exists_other_of_ip_two hk hq2.symm fun e => by simp [e] at hqk1
    obtain rfl : g' = g := by
      by_contra hne
      have := h0q g hg hgk (Ne.symm hne)
      simp [this] at hqg1
    have hipq : ∀ x, ip v C q x = v q k * v x k + v q g' * v x g' := fun x => by
      rw [ip, sum_eq_add k g' hgk.symm (fun j hj hne => by rw [h0q j hj hne.1 hne.2, zero_mul])
        (fun hh => absurd hk hh) (fun hh => absurd hg hh)]
    have hisol : ∀ x, Adj v R C l x → x = r := fun x hx => by
      by_contra hxr
      obtain ⟨hxq, hm⟩ := hnb x hx hxr
      have hnq : ¬ Adj v R C q x := by
        rcases hl with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases hq with ⟨e', -⟩ | ⟨e', -⟩ <;>
          rcases hx with ⟨e'', -⟩ | ⟨e'', -⟩ <;> rintro (⟨e₃, -⟩ | ⟨e₃, -⟩) <;> omega
      have := hipq x
      rw [h.ip_eq_zero_of_not_adj hqR hx.spec.2.1 (Ne.symm hxq) hnq,
        h0k x hx.spec.2.1 hx.spec.2.2.1.symm hxr hxq, mul_zero, zero_add] at this
      rcases mul_eq_zero.1 this.symm with e | e
      · simp [e] at hqg1
      · simp [e] at hm
    have hisoq : ∀ x, Adj v R C q x → x = r := fun x hx => by
      by_contra hxr
      obtain ⟨-, hxR, hqx, hm, -⟩ := hx.spec
      have hxl : x ≠ l := fun e => hnlq (e ▸ hx).symm
      rw [hipq, h0k x hxR hxl hxr hqx.symm, hzero x hxR hxl hqx.symm (hisol x)] at hm
      simp at hm
    refine ⟨[], [], {k, g'},
      { chain_left := List.isChain_pair.2 hl
        chain_right := List.isChain_pair.2 hq
        nodup := by simp [hrl, hrq, hlq]
        closed_left := fun x hx y ha => .inl (hisol y (List.mem_singleton.1 hx ▸ ha))
        closed_right := fun x hx y ha => .inl (hisoq y (List.mem_singleton.1 hx ▸ ha))
        mem_rows := by simp [hrR, hlR, hqR]
        subset := by simp [insert_subset_iff, hk, hg]
        card_eq := by rw [card_pair hgk.symm]; rfl
        col_mem := by simp
        col_sq := hrk1
        zero_outside := fun x hx j hj hjP => by
          simp only [mem_insert, mem_singleton, not_or] at hjP
          rcases List.mem_pair.1 hx with rfl | rfl
          · exact h0l j hj hjP.1 hjP.2
          · exact h0q j hj hjP.1 hjP.2
        zero_bridge := fun j hj hjk => by
          rcases (by simpa using hj : j = k ∨ j = g') with rfl | rfl
          exacts [absurd rfl hjk, hrg]
        zero_rest := fun x hx hx' j hj => by
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false, not_or] at hx'
          rcases (by simpa using hj : j = k ∨ j = g') with rfl | rfl
          · exact h0k x hx hx'.2.1 hx'.1 hx'.2.2
          · exact hzero x hx hx'.2.1 hx'.2.2 (hisol x)
        grow := by simpa [h2, hq2.symm] using GrowPair.base
        near := by rintro a ⟨⟩ b ⟨⟩; exact ⟨hs1, hs2, h0k⟩
        far := by
          rintro a ⟨⟩ b ⟨⟩
          exact ⟨g', by simp, hgk, hg, hlR, hqR, hlq, hlg1, hqg1,
            fun x hx e1 e2 => hzero x hx e1 e2 (hisol x)⟩
        other := fun j hj hjk => by
          obtain rfl : j = g' := by
            rcases (by simpa using hj : j = k ∨ j = g') with e | e
            exacts [absurd e hjk, e]
          exact ⟨⟨l, by simp, hlg⟩, q, by simp, fun e => by simp [e] at hqg1⟩ }⟩
  -- the right row has square at least three
  have hk0 : ∀ x ∈ R.erase l, x ≠ r → x ≠ q → v x k = 0 := fun x hx e1 e2 =>
    h0k x (mem_of_mem_erase hx) (mem_erase.1 hx).1 e1 e2
  have hprod : ∀ x ∈ R.erase l, ∀ y ∈ R.erase l, x ≠ y →
      ¬(x = r ∧ y = q) → ¬(x = q ∧ y = r) → ip v (C.erase k) x y = ip v C x y :=
    fun x hx y hy hxy h1 h2 => by
      rw [ip_erase hk]
      by_cases hxz : x = r ∨ x = q
      · rw [hk0 y hy (by omega) (by omega), mul_zero, sub_zero]
      · rw [hk0 x hx (fun e => hxz (.inl e)) (fun e => hxz (.inr e)), zero_mul, sub_zero]
  have hrq0 : ip v (C.erase k) r q = 0 := by
    rw [ip_erase hk, hq.spec.2.2.2.1, hs2]; ring
  have hprod' : ∀ x ∈ R.erase l, ∀ y ∈ R.erase l, x ≠ y →
      ip v (C.erase k) x y = 0 ∨ ip v (C.erase k) x y = ip v C x y := fun x hx y hy hxy => by
    by_cases c : x = r ∧ y = q
    · exact .inl (by rw [c.1, c.2, hrq0])
    by_cases c' : x = q ∧ y = r
    · exact .inl (by rw [c'.1, c'.2, ip_comm, hrq0])
    exact .inr (hprod x hx y hy hxy c c')
  have hwgt : ∀ x ∈ R.erase l, x ≠ r → x ≠ q → ip v (C.erase k) x x = ip v C x x :=
    fun x hx e1 e2 => by rw [ip_erase hk, hk0 x hx e1 e2, zero_mul, sub_zero]
  have hwgtr : ip v (C.erase k) r r = ip v C r r - 1 := by rw [ip_erase hk, hrk1]
  have hwgtq : ip v (C.erase k) q q = ip v C q q - 1 := by rw [ip_erase hk, hqk1]
  have hsub : R.erase l ⊆ R := erase_subset _ _
  have h' : IsConfig v (R.erase l) (C.erase k) := h.restrict hsub
    (by rw [card_erase_of_mem hlR, card_erase_of_mem hk, h.card_eq])
    (fun x hx => by
      by_cases e1 : x = r
      · rw [e1, hwgtr]; omega
      by_cases e2 : x = q
      · rw [e2, hwgtq]; omega
      rw [hwgt x hx e1 e2]; exact h.two_le x (mem_of_mem_erase hx)) hprod'
  have hrR' : r ∈ R.erase l := mem_erase.2 ⟨hrl, hrR⟩
  have hqR' : q ∈ R.erase l := mem_erase.2 ⟨hlq.symm, hqR⟩
  have hnrq : ¬ Adj v (R.erase l) (C.erase k) r q := fun ha => by
    have := ha.spec.2.2.2.1
    rw [hrq0] at this
    norm_num at this
  have hqend : IsEnd v (R.erase l) (C.erase k) q := isEnd_of_adj_unique hqR' fun a b ha hb => by
    have hra : r ≠ a := fun e => hnrq (e ▸ ha.symm)
    have hrb : r ≠ b := fun e => hnrq (e ▸ hb.symm)
    rcases hq.symm.eq_or_eq (ha.of_restrict hsub hprod') (hb.of_restrict hsub hprod') hra with
      e | e
    · exact absurd e.symm hrb
    · exact e.symm
  obtain ⟨x, hlx, hxr⟩ : ∃ x, Adj v R C l x ∧ x ≠ r := by
    by_contra hno
    push Not at hno
    have := (h'.col_single (k := g) (mem_erase.2 ⟨hgk, hg⟩) hqR' fun y hy hyq =>
      hzero y (mem_of_mem_erase hy) (mem_erase.1 hy).1 hyq (hno y)).2 hqend
    rw [hwgtq, sq, hqg1] at this
    omega
  obtain ⟨hxq, hmx⟩ := hnb x hlx hxr
  have hxR' : x ∈ R.erase l := mem_erase.2 ⟨hlx.spec.2.2.1.symm, hlx.spec.2.1⟩
  have hxg1 : v x g * v x g = 1 := by
    calc v x g * v x g = (v l g * v l g) * (v x g * v x g) := by rw [hlg1, one_mul]
      _ = (v l g * v x g) * (v l g * v x g) := by ring
      _ = 1 := by rw [hmx]; ring
  have hg0 : ∀ y ∈ R, y ≠ l → y ≠ x → y ≠ q → v y g = 0 := fun y hy e1 e2 e3 =>
    hzero y hy e1 e3 fun ha =>
      (hl.symm.eq_or_eq hlx ha (Ne.symm hxr)).resolve_right e2
  have hpg : IsPairCol v (R.erase l) (C.erase k) g x q :=
    ⟨mem_erase.2 ⟨hgk, hg⟩, hxR', hqR', hxq, hxg1, hqg1,
      fun y hy e1 e2 => hg0 y (mem_of_mem_erase hy) (mem_erase.1 hy).1 e1 e2⟩
  have hxend : IsEnd v (R.erase l) (C.erase k) x := isEnd_of_adj_unique hxR' fun a b ha hb => by
    have hla : l ≠ a := (mem_erase.1 ha.spec.2.1).1.symm
    have hlb : l ≠ b := (mem_erase.1 hb.spec.2.1).1.symm
    rcases hlx.symm.eq_or_eq (ha.of_restrict hsub hprod') (hb.of_restrict hsub hprod') hla with
      e | e
    · exact absurd e.symm hlb
    · exact e.symm
  have hsep : ¬ SamePath v (R.erase l) (C.erase k) x q := fun hp => by
    rcases hl with ⟨e, -⟩ | ⟨e, -⟩
    · -- `r < l < x`
      have hq' : q + 1 = r := by rcases hq with ⟨e', -⟩ | ⟨e', -⟩ <;> omega
      have hx' : x = l + 1 := by rcases hlx with ⟨e', -⟩ | ⟨e', -⟩ <;> omega
      exact (mem_erase.1 (hp r (by omega) (by omega)).2.1).1 e.symm
    · -- `x < l < r`
      have hq' : q = r + 1 := by rcases hq with ⟨e', -⟩ | ⟨e', -⟩ <;> omega
      have hx' : x + 1 = l := by rcases hlx with ⟨e', -⟩ | ⟨e', -⟩ <;> omega
      exact (mem_erase.1 (hp l (by omega) (by omega)).1).1 rfl
  obtain ⟨X, Y, f, P, hG⟩ := h'.exists_isGrown hpg hxend hqend hsep
  have hmem : ∀ z ∈ x :: X ++ q :: Y, z ∈ R.erase l := hG.mem_rows
  have hiso : Closed v (R.erase l) (C.erase k) [r] := fun z hz y ha => by
    obtain rfl := List.mem_singleton.1 hz
    rcases hl.eq_or_eq hq (ha.of_restrict hsub hprod') hlq with e | e
    · exact absurd e (mem_erase.1 ha.spec.2.1).1
    · exact absurd (e ▸ ha) hnrq
  have hrX : r ∉ x :: X ++ q :: Y := fun hm => by
    rcases List.mem_append.1 hm with hm | hm
    · exact hxr (List.mem_singleton.1
        (hiso.mem_of_isChain hG.chain_left hm (List.mem_singleton_self r) x List.mem_cons_self))
    · exact hrq (List.mem_singleton.1
        (hiso.mem_of_isChain hG.chain_right hm (List.mem_singleton_self r) q
          List.mem_cons_self)).symm
  have hlX : l ∉ x :: X ++ q :: Y := fun hm => (mem_erase.1 (hmem l hm)).1 rfl
  have hnd := List.nodup_append.1 hG.nodup
  have hadj : ∀ z y, Adj v R C z y → z ∈ x :: X ++ q :: Y → y ≠ l → ¬(z = q ∧ y = r) →
      Adj v (R.erase l) (C.erase k) z y := fun z y hzy hz hy hne =>
    have mz := hmem z hz
    have my := mem_erase.2 ⟨hy, hzy.spec.2.1⟩
    hzy.restrict mz my (hprod z mz y my hzy.spec.2.2.1 (fun hh => hrX (hh.1 ▸ hz)) hne)
  refine ⟨x :: X, Y, insert k P,
    { chain_left := List.isChain_cons.2 ⟨by rintro _ ⟨⟩; exact hl, List.isChain_cons.2
        ⟨by rintro _ ⟨⟩; exact hlx, hG.chain_left.imp fun _ _ ha => ha.of_restrict hsub hprod'⟩⟩
      chain_right := List.isChain_cons.2 ⟨by rintro _ ⟨⟩; exact hq,
        hG.chain_right.imp fun _ _ ha => ha.of_restrict hsub hprod'⟩
      nodup := List.nodup_cons.2 ⟨by rw [List.cons_append, List.mem_cons]; rintro (e | e)
                                     exacts [hrl e, hrX e],
        List.nodup_cons.2 ⟨hlX, hG.nodup⟩⟩
      closed_left := ?_
      closed_right := ?_
      mem_rows := ?_
      subset := insert_subset hk (hG.subset.trans (erase_subset _ _))
      card_eq := by
        rw [card_insert_of_notMem fun hm => (mem_erase.1 (hG.subset hm)).1 rfl, hG.card_eq]
        simp only [List.length_cons]
        omega
      col_mem := mem_insert_self _ _
      col_sq := hrk1
      zero_outside := ?_
      zero_bridge := fun j hj hjk =>
        hG.zero_rest r hrR' hrX j ((mem_insert.1 hj).resolve_left hjk)
      zero_rest := ?_
      grow := ?_
      near := by rintro a ⟨⟩ b ⟨⟩; exact ⟨hs1, hs2, h0k⟩
      far := ?_
      other := ?_ }⟩
  · intro z hz y ha
    rcases List.mem_cons.1 hz with rfl | hz
    · rcases hl.symm.eq_or_eq hlx ha (Ne.symm hxr) with e | e
      · exact .inl e
      · exact .inr (by simp [e])
    · by_cases hy : y = l
      · exact .inr (by simp [hy])
      · refine .inr (List.mem_cons_of_mem _ (hG.closed_left z hz y
          (hadj z y ha (List.mem_append_left _ hz) hy fun hh => ?_)))
        exact hnd.2.2 z hz q List.mem_cons_self hh.1
  · intro z hz y ha
    by_cases hyr : y = r
    · exact .inl hyr
    refine .inr (hG.closed_right z hz y
      (hadj z y ha (List.mem_append_right _ hz) ?_ fun hh => hyr hh.2))
    rintro rfl
    rcases hl.symm.eq_or_eq hlx ha.symm (Ne.symm hxr) with e | e
    · exact hrX (List.mem_append_right _ (e ▸ hz))
    · exact hnd.2.2 x List.mem_cons_self z hz e.symm
  · intro z hz
    rw [List.cons_append, List.mem_cons, List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    exacts [hrR, hlR, mem_of_mem_erase (hmem z hz)]
  · intro z hz j hj hjP
    simp only [mem_insert, not_or] at hjP
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h0l j hj hjP.1 fun e => hjP.2 (e ▸ hG.near_mem)
    · exact hG.zero_outside z hz j (mem_erase.2 ⟨hjP.1, hj⟩) hjP.2
  · intro z hz hz' j hj
    rw [List.cons_append, List.mem_cons, List.mem_cons, not_or, not_or] at hz'
    rcases mem_insert.1 hj with rfl | hj
    · exact h0k z hz hz'.2.1 hz'.1 fun e =>
        hz'.2.2 (e ▸ List.mem_append_right _ List.mem_cons_self)
    · exact hG.zero_rest z (mem_erase.2 ⟨hz'.2.1, hz⟩) hz'.2.2 j hj
  · have eX : wts v (C.erase k) (x :: X) = wts v C (x :: X) := List.map_congr_left fun z hz =>
      hwgt z (hmem z (List.mem_append_left _ hz))
        (ne_of_mem_of_not_mem (List.mem_append_left _ hz) hrX)
        fun e => hnd.2.2 z hz q List.mem_cons_self e
    have eY : wts v (C.erase k) Y = wts v C Y := List.map_congr_left fun z hz =>
      hwgt z (hmem z (by simp [hz]))
        (ne_of_mem_of_not_mem (show z ∈ x :: X ++ q :: Y by simp [hz]) hrX)
        (ne_of_mem_of_not_mem hz (List.nodup_cons.1 hnd.2.1).1)
    have := hG.grow
    rw [eX, wts_cons q, eY, hwgtq] at this
    rw [wts_cons l, wts_cons q, h2]
    simpa using this.left
  · intro a ha b hb
    rw [List.getLast?_cons_cons] at ha
    have hpf := hG.far a ha b hb
    have hfk := mem_erase.1 (hG.subset hG.far_mem)
    refine ⟨f, mem_insert_of_mem hG.far_mem, hfk.1, hfk.2, mem_of_mem_erase hpf.left_mem,
      mem_of_mem_erase hpf.right_mem, hpf.ne, hpf.left_sq, hpf.right_sq, fun z hz e1 e2 => ?_⟩
    by_cases hzl : z = l
    · exact hzl ▸ h0l f hfk.2 hfk.1 hG.ne.symm
    · exact hpf.eq_zero z (mem_erase.2 ⟨hzl, hz⟩) e1 e2
  · intro j hj hjk
    have hjP := (mem_insert.1 hj).resolve_left hjk
    by_cases hjg : j = g
    · exact ⟨⟨l, List.mem_cons_self, hjg ▸ hlg⟩,
        q, List.mem_cons_self, fun e => by simp [← hjg, e] at hqg1⟩
    by_cases hjf : j = f
    · subst hjf
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1
        (mt List.getLast?_eq_none_iff.1 hG.left_ne_nil)
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1
        (mt List.getLast?_eq_none_iff.1 hG.right_ne_nil)
      have hpf := hG.far a ha b hb
      exact ⟨⟨a, List.mem_cons_of_mem _ (List.mem_of_getLast? ha),
          fun e => by simpa [e] using hpf.left_sq⟩,
        b, List.mem_of_getLast? hb, fun e => by simpa [e] using hpf.right_sq⟩
    · obtain ⟨-, ⟨a, ha, ha'⟩, hy⟩ := hG.other j hjP hjg hjf
      exact ⟨⟨a, List.mem_cons_of_mem _ ha, ha'⟩, hy⟩

namespace IsBridge

/-- A bridge is a row. -/
theorem mem (hr : IsBridge v R C r) : r ∈ R := by
  obtain ⟨k, -, l, q, -, hl, -⟩ := hr
  exact hl.spec.1

/-- **The bridge lemma.**  The two halves of the path of a bridge carry grown strings. -/
theorem exists_isBridged (h : IsConfig v R C) (hr : IsBridge v R C r) :
    ∃ k X Y P, IsBridged v R C r k X Y P := by
  obtain ⟨k, hk, l, q, hlq, hl, hq, h0, hs1, hs2, h3⟩ := hr
  have key : ip v C l l = 2 ∨ ip v C q q = 2 := by
    rcases hl with ⟨el, hl'⟩ | ⟨el, hl'⟩ <;> rcases hq with ⟨eq', hq'⟩ | ⟨eq', hq'⟩
    · omega
    · subst el eq'
      exact (h.col_triple hk hq' hl' (fun x hx a b c => h0 x hx (by omega) b (by omega))
        (by rw [mul_comm]; exact hs2) (by rw [mul_comm]; exact hs1)).symm
    · subst el eq'
      exact h.col_triple hk hl' hq' (fun x hx a b c => h0 x hx (by omega) b (by omega)) hs1 hs2
    · omega
  rcases key with e | e
  · obtain ⟨X, Y, P, hB⟩ := exists_isBridged_step h hk hlq hl hq h0 hs1 hs2 h3 e
    exact ⟨k, _, _, P, hB⟩
  · obtain ⟨X, Y, P, hB⟩ := exists_isBridged_step h hk hlq.symm hq hl
      (fun x hx a b c => h0 x hx c b a) (by rw [mul_comm]; exact hs2)
      (by rw [mul_comm]; exact hs1) h3 e
    exact ⟨k, _, _, P, hB.symm⟩

end IsBridge

namespace IsBridged

/-- A row of a half other than the first is no bridge. -/
private theorem not_isBridge_left (hB : IsBridged v R C r k X Y P) {b : ℕ}
    (hb : b ∈ X) : ¬ IsBridge v R C b := by
  rintro ⟨j, hj, l, q, hlq, hl, hq, h0, hs1, hs2, -⟩
  have hbj : v b j ≠ 0 := fun e => by simp [e] at hs1
  have hjP : j ∈ P := by
    by_contra hcon
    exact hbj (hB.zero_outside b (List.mem_append_left _ hb) j hj hcon)
  have hnd := List.nodup_cons.1 hB.nodup
  have hnd2 := List.nodup_append.1 hnd.2
  have hnr : b ≠ r := fun e => hnd.1 (e ▸ List.mem_append_left _ hb)
  obtain ⟨x₀, hx₀⟩ := Option.ne_none_iff_exists'.1
    (mt List.head?_eq_none_iff.1 (List.ne_nil_of_mem hb))
  have hY : Y ≠ [] := fun e => hB.grow.ne_nil.2 (by simp [e])
  obtain ⟨y₀, hy₀⟩ := Option.ne_none_iff_exists'.1 (mt List.head?_eq_none_iff.1 hY)
  by_cases hjk : j = k
  · -- the column of the bridge at `r`: it meets the first row of the other half
    subst hjk
    obtain ⟨-, hs, hzero⟩ := hB.near x₀ hx₀ y₀ hy₀
    have hy : y₀ ∈ Y := List.mem_of_head? hy₀
    have hby : b ≠ y₀ := hnd2.2.2 b hb y₀ hy
    have hyl : y₀ = l ∨ y₀ = q := by
      by_contra hcon
      push Not at hcon
      have := h0 y₀ (hB.mem_rows y₀ (by simp [hy])) hcon.1 hby.symm hcon.2
      simp [this] at hs
    have hyb : Adj v R C b y₀ := hyl.elim (· ▸ hl) (· ▸ hq)
    rcases hB.closed_left b hb y₀ hyb with e | e
    · exact hnd.1 (e ▸ List.mem_append_right _ hy)
    · exact hnd2.2.2 y₀ e y₀ hy rfl
  · obtain ⟨-, y, hy, hyj⟩ := hB.other j hjP hjk
    have hby : b ≠ y := hnd2.2.2 b hb y hy
    have hyl : y = l ∨ y = q := by
      by_contra hcon
      push Not at hcon
      exact hyj (h0 y (hB.mem_rows y (by simp [hy])) hcon.1 hby.symm hcon.2)
    have hyb : Adj v R C b y := hyl.elim (· ▸ hl) (· ▸ hq)
    rcases hB.closed_left b hb y hyb with e | e
    · exact hnd.1 (e ▸ List.mem_append_right _ hy)
    · exact hnd2.2.2 y e y hy rfl

/-- The bridge of a path is its only bridge. -/
theorem eq_of_isBridge (hB : IsBridged v R C r k X Y P) {b : ℕ}
    (hb : b ∈ r :: (X ++ Y)) (hbb : IsBridge v R C b) : b = r := by
  rcases List.mem_cons.1 hb with e | hb
  · exact e
  rcases List.mem_append.1 hb with hb | hb
  · exact absurd hbb (hB.not_isBridge_left hb)
  · exact absurd hbb (hB.symm.not_isBridge_left hb)

/-- The path of a bridge is closed. -/
theorem closed (hB : IsBridged v R C r k X Y P) :
    Closed v R C (r :: (X ++ Y)) := fun x hx y ha => by
  rcases List.mem_cons.1 hx with rfl | hx
  · by_contra hy
    obtain ⟨a, ha'⟩ := Option.ne_none_iff_exists'.1
      (mt List.head?_eq_none_iff.1 fun e : X = [] => hB.grow.ne_nil.1 (by simp [e]))
    obtain ⟨b, hb'⟩ := Option.ne_none_iff_exists'.1
      (mt List.head?_eq_none_iff.1 fun e : Y = [] => hB.grow.ne_nil.2 (by simp [e]))
    have hr1 := (List.isChain_cons.1 hB.chain_left).1 a ha'
    have hr2 := (List.isChain_cons.1 hB.chain_right).1 b hb'
    have hab : a ≠ b := (List.nodup_append.1 (List.nodup_cons.1 hB.nodup).2).2.2 a
      (List.mem_of_head? ha') b (List.mem_of_head? hb')
    rcases hr1.eq_or_eq hr2 ha hab with rfl | rfl
    · exact absurd (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_of_head? ha'))) hy
    · exact absurd (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_of_head? hb'))) hy
  · rcases List.mem_append.1 hx with hx | hx
    · rcases hB.closed_left x hx y ha with e | e <;> simp [e]
    · rcases hB.closed_right x hx y ha with e | e <;> simp [e]

end IsBridged

end Knot.SliceRibbon.Lisca
