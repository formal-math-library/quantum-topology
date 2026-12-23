/-
Irreducible configurations and their excess.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Bridge

/-!
# Irreducible configurations

A configuration is irreducible when no smaller set of rows is closed under sharing columns.  In
one, a grown pair of paths or a column with a single unit entry determines everything.  The
excess, the sum over the rows of square minus three, equals the sum over the columns of square
minus three; so a negative excess makes some column light.

## Main results

* `Knot.SliceRibbon.Lisca.configExcess_eq_sum_colSq`: the excess counted by columns.
* `Knot.SliceRibbon.Lisca.Irreducible.isTypeA`: a column with a single unit entry.
-/

open Finset

namespace Knot.SliceRibbon.Lisca

variable {v : ℕ → ℕ → ℤ} {R C P : Finset ℕ}

/-- The sum over the rows of square minus three. -/
def configExcess (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) : ℤ :=
  ∑ r ∈ R, (ip v C r r - 3)

/-- The square of a column. -/
def colSq (v : ℕ → ℕ → ℤ) (R : Finset ℕ) (k : ℕ) : ℤ :=
  ∑ r ∈ R, v r k * v r k

/-- The excess counted by columns. -/
theorem configExcess_eq_sum_colSq (h : IsConfig v R C) :
    configExcess v R C = ∑ k ∈ C, (colSq v R k - 3) := by
  simp only [configExcess, colSq, ip, sum_sub_distrib, sum_const, h.card_eq]
  rw [sum_comm]

/-- No smaller nonempty set of rows is closed under sharing columns. -/
def Irreducible (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) : Prop :=
  ∀ T ⊆ R, T.Nonempty →
    (∀ r ∈ T, ∀ s ∈ R, ∀ k ∈ C, v r k ≠ 0 → v s k ≠ 0 → s ∈ T) → T = R

/-- The list `Z` runs along the only path. -/
structure IsStd (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (Z : List ℕ) : Prop where
  /-- The list is a chain. -/
  chain : Z.IsChain (Adj v R C)
  /-- No row occurs twice. -/
  nodup : Z.Nodup
  /-- Every row occurs. -/
  rows : Z.toFinset = R

/-- The excess along a list of all rows. -/
theorem configExcess_eq_excess {Z : List ℕ} (hn : Z.Nodup) (hR : Z.toFinset = R) :
    configExcess v R C = excess (wts v C Z) := by
  rw [configExcess, ← hR, List.sum_toFinset _ hn, excess, wts, List.map_map]
  rfl

/-- The two ways round of the only path. -/
theorem IsStd.reverse {Z : List ℕ} (hZ : IsStd v R C Z) : IsStd v R C Z.reverse :=
  ⟨List.isChain_reverse.2 (hZ.chain.imp fun _ _ h => h.symm), List.nodup_reverse.2 hZ.nodup,
    by rw [List.toFinset_reverse, hZ.rows]⟩

/-- Rows that share no column outside a set of columns, with the others vanishing on it, are all
rows, and the columns all columns. -/
theorem Irreducible.eq_of_supported (h : IsConfig v R C) (hirr : Irreducible v R C) {L : List ℕ}
    (hL : L ≠ []) (hnd : L.Nodup) (hmem : ∀ x ∈ L, x ∈ R) (hP : P ⊆ C)
    (hcard : P.card = L.length) (hout : ∀ x ∈ L, ∀ k ∈ C, k ∉ P → v x k = 0)
    (hrest : ∀ r ∈ R, r ∉ L → ∀ k ∈ P, v r k = 0) : L.toFinset = R ∧ P = C := by
  have hT : L.toFinset = R := by
    refine hirr _ (fun x hx => hmem x (List.mem_toFinset.1 hx))
      ((List.toFinset_nonempty_iff L).2 hL) fun r hr s hs k hk hrk hsk => List.mem_toFinset.2 ?_
    by_contra hcon
    by_cases hkP : k ∈ P
    · exact hsk (hrest s hs hcon k hkP)
    · exact hrk (hout r (List.mem_toFinset.1 hr) k hk hkP)
  refine ⟨hT, eq_of_subset_of_card_le hP ?_⟩
  rw [hcard, ← h.card_eq, ← hT, List.toFinset_card_of_nodup hnd]

/-- A grown pair in an irreducible configuration is all of it, and its excess is `-2`. -/
theorem IsGrown.eq_of_irreducible {g f : ℕ} {X Y : List ℕ} (hG : IsGrown v R C g f X Y P)
    (h : IsConfig v R C) (hirr : Irreducible v R C) :
    (X ++ Y).toFinset = R ∧ P = C ∧ configExcess v R C = -2 := by
  obtain ⟨hR, hC⟩ := hirr.eq_of_supported h (by simp [hG.left_ne_nil]) hG.nodup hG.mem_rows
    hG.subset (by rw [hG.card_eq, List.length_append]) hG.zero_outside hG.zero_rest
  refine ⟨hR, hC, ?_⟩
  rw [configExcess_eq_excess hG.nodup hR, wts_append, excess_append, hG.excess_add]

/-- One path through a row `u` of square two, with a column `m` meeting only `u`, whose halves
carry grown strings; the second column `c` of `u` meets its two neighbours, `f` joins the far
ends, and every other column has three entries. -/
structure IsTypeAData (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (m c f u : ℕ) (X Y : List ℕ) : Prop where
  /-- The rows along the path. -/
  isStd : IsStd v R C (X.reverse ++ u :: Y)
  /-- The single column. -/
  single_mem : m ∈ C
  /-- Its entry is a unit. -/
  single_sq : v u m * v u m = 1
  /-- It has no other entry. -/
  single_zero : ∀ r ∈ R, r ≠ u → v r m = 0
  /-- The centre has square two. -/
  two : ip v C u u = 2
  /-- The strings of the halves are grown. -/
  grow : GrowPair (wts v C X) (wts v C Y)
  /-- The second column of the centre. -/
  col_mem : c ∈ C
  /-- It differs from the first. -/
  col_ne : c ≠ m
  /-- The centre vanishes on all other columns. -/
  centre_zero : ∀ l ∈ C, l ≠ m → l ≠ c → v u l = 0
  /-- The second column meets the neighbours of the centre, alternating in sign. -/
  near : ∀ a ∈ X.head?, ∀ b ∈ Y.head?, v a c * v u c = -1 ∧ v u c * v b c = -1 ∧
    ∀ x ∈ R, x ≠ a → x ≠ u → x ≠ b → v x c = 0
  /-- The far ends share a column of two entries. -/
  far : ∀ a ∈ X.getLast?, ∀ b ∈ Y.getLast?, IsPairCol v R C f a b
  /-- The other columns have three entries. -/
  other : ∀ k ∈ C, k ≠ m → k ≠ c → k ≠ f → (supp v R k).card = 3

/-- A configuration of type A: one with the data above. -/
def IsTypeA (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) : Prop :=
  ∃ m c f u X Y, IsTypeAData v R C m c f u X Y

/-- The excess of the configuration of a single column is `-3`. -/
theorem IsTypeA.configExcess_eq (hA : IsTypeA v R C) : configExcess v R C = -3 := by
  obtain ⟨m, c, f, u, X, Y, hA⟩ := hA
  have h2 := hA.two
  have hg := hA.grow
  have hZ := hA.isStd
  rw [configExcess_eq_excess hZ.nodup hZ.rows, wts_append, wts_cons, wts_reverse,
    excess_append, excess_cons, excess_reverse, h2]
  linarith [hg.excess_add]

/-- The configuration of a single column is one path. -/
theorem IsTypeA.exists_isStd (hA : IsTypeA v R C) : ∃ Z, IsStd v R C Z := by
  obtain ⟨m, c, f, u, X, Y, hA⟩ := hA
  exact ⟨_, hA.isStd⟩

/-- In a list of two or more rows along a path every row has a neighbour. -/
theorem exists_adj_of_isChain {Z : List ℕ} (hZ : Z.IsChain (Adj v R C)) (h2 : 2 ≤ Z.length)
    {x : ℕ} (hx : x ∈ Z) : ∃ y ∈ Z, Adj v R C x y := by
  induction Z with
  | nil => simp at hx
  | cons a l ih =>
    cases l with
    | nil => simp at h2
    | cons b l =>
      rw [List.isChain_cons] at hZ
      have hab := hZ.1 b rfl
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨b, by simp, hab⟩
      · cases l with
        | nil => exact ⟨a, by simp, (List.mem_singleton.1 hx ▸ hab).symm⟩
        | cons c l =>
          obtain ⟨y, hy, hxy⟩ := ih hZ.2 (by simp) hx
          exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

/-- No row of the configuration of a single column is isolated. -/
theorem IsTypeA.exists_adj (hA : IsTypeA v R C) {x : ℕ} (hx : x ∈ R) :
    ∃ y, Adj v R C x y := by
  obtain ⟨m, c, f, u, X, Y, hA⟩ := hA
  have hg := hA.grow
  have hZ := hA.isStd
  have hX : X ≠ [] := fun e => hg.ne_nil.1 (by simp [e])
  obtain ⟨y, -, hy⟩ := exists_adj_of_isChain hZ.chain
    (by have := List.length_pos_of_ne_nil hX; simp; omega)
    (List.mem_toFinset.1 (hZ.rows.symm ▸ hx))
  exact ⟨y, hy⟩

/-- A column with a single unit entry, in an irreducible configuration without bridges, makes
the configuration of type A. -/
theorem Irreducible.isTypeA (hirr : Irreducible v R C) (h : IsConfig v R C) {m u : ℕ}
    (hm : m ∈ C) (hu : u ∈ R) (hum : v u m * v u m = 1)
    (h0 : ∀ r ∈ R, r ≠ u → v r m = 0) : IsTypeA v R C := by
  obtain ⟨hb, he⟩ := h.col_single hm hu h0
  rw [sq, hum] at hb he
  have h2 : ip v C u u = 2 := le_antisymm hb (h.two_le u hu)
  have hne : v u m ≠ 0 := fun e => by simp [e] at hum
  obtain ⟨-, j, hj, hjm, huj, h0u⟩ := exists_other_of_ip_two hm h2 hne
  have huj0 : v u j ≠ 0 := fun e => by simp [e] at huj
  have hip : ∀ r, r ≠ u → r ∈ R → ip v C u r = v u j * v r j := fun r hru hr => by
    rw [ip, sum_eq_single j (fun l hl hlj => ?_) fun hh => absurd hj hh]
    by_cases hlm : l = m
    · rw [hlm, h0 r hr hru, mul_zero]
    · rw [h0u l hl hlm hlj, zero_mul]
  obtain ⟨l, q, hlq, hl, hq⟩ : ∃ l q, l ≠ q ∧ Adj v R C u l ∧ Adj v R C u q := by
    by_contra hcon
    push Not at hcon
    have := he (isEnd_of_adj_unique hu fun a b ha hb => by
      by_contra hab
      exact hcon a b hab ha hb)
    rw [h2] at this
    norm_num at this
  have hunit : ∀ r, Adj v R C u r → v u j * v r j = -1 ∧ v r j * v r j = 1 := fun r hr => by
    obtain ⟨-, hrR, hru, hm, -⟩ := hr.spec
    rw [hip r hru.symm hrR] at hm
    refine ⟨hm, ?_⟩
    calc v r j * v r j = (v u j * v u j) * (v r j * v r j) := by rw [huj, one_mul]
      _ = (v u j * v r j) * (v u j * v r j) := by ring
      _ = 1 := by rw [hm]; ring
  obtain ⟨-, hlR, hul, -, -⟩ := hl.spec
  obtain ⟨-, hqR, huq, -, -⟩ := hq.spec
  have hsub : R.erase u ⊆ R := erase_subset _ _
  have hprod : ∀ r ∈ R.erase u, ∀ s, ip v (C.erase m) r s = ip v C r s := fun r hr s => by
    rw [ip_erase hm, h0 r (mem_of_mem_erase hr) (mem_erase.1 hr).1, zero_mul, sub_zero]
  have hprod' : ∀ r ∈ R.erase u, ∀ s ∈ R.erase u, r ≠ s →
      ip v (C.erase m) r s = 0 ∨ ip v (C.erase m) r s = ip v C r s :=
    fun r hr s _ _ => .inr (hprod r hr s)
  have h' : IsConfig v (R.erase u) (C.erase m) := h.restrict hsub
    (by rw [card_erase_of_mem hu, card_erase_of_mem hm, h.card_eq])
    (fun r hr => by rw [hprod r hr]; exact h.two_le r (mem_of_mem_erase hr)) hprod'
  have hlR' : l ∈ R.erase u := mem_erase.2 ⟨hul.symm, hlR⟩
  have hqR' : q ∈ R.erase u := mem_erase.2 ⟨huq.symm, hqR⟩
  have hend : ∀ x, Adj v R C u x → x ∈ R.erase u → IsEnd v (R.erase u) (C.erase m) x :=
    fun x hx hxR => isEnd_of_adj_unique hxR fun a b ha hb => by
      have hua : u ≠ a := (mem_erase.1 ha.spec.2.1).1.symm
      have hub : u ≠ b := (mem_erase.1 hb.spec.2.1).1.symm
      rcases hx.symm.eq_or_eq (ha.of_restrict hsub hprod') (hb.of_restrict hsub hprod') hua with
        e | e
      · exact absurd e.symm hub
      · exact e.symm
  have hp : IsPairCol v (R.erase u) (C.erase m) j l q := by
    refine ⟨mem_erase.2 ⟨hjm, hj⟩, hlR', hqR', hlq, (hunit l hl).2, (hunit q hq).2,
      fun r hr e1 e2 => ?_⟩
    obtain ⟨hru, hrR⟩ := mem_erase.1 hr
    have hn : ¬ Adj v R C u r := fun ha =>
      (hl.eq_or_eq hq ha hlq).elim e1 e2
    have := hip r hru hrR
    rw [h.ip_eq_zero_of_not_adj hu hrR hru.symm hn] at this
    exact (mul_eq_zero.1 this.symm).resolve_left huj0
  have hsep : ¬ SamePath v (R.erase u) (C.erase m) l q := fun hs => by
    have hlink := hs u
      (by rcases hl with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases hq with ⟨e', -⟩ | ⟨e', -⟩ <;> omega)
      (by rcases hl with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases hq with ⟨e', -⟩ | ⟨e', -⟩ <;> omega)
    exact (mem_erase.1 hlink.1).1 rfl
  obtain ⟨X, Y, f, P, hG⟩ := h'.exists_isGrown hp (hend l hl hlR') (hend q hq hqR') hsep
  have hnd : (u :: (l :: X ++ q :: Y)).Nodup :=
    List.nodup_cons.2 ⟨fun hm' => (mem_erase.1 (hG.mem_rows u hm')).1 rfl, hG.nodup⟩
  have hu' : ∀ x ∈ l :: X ++ q :: Y, x ∈ R.erase u := hG.mem_rows
  obtain ⟨hR, hPC⟩ := hirr.eq_of_supported h (P := insert m P) (L := u :: (l :: X ++ q :: Y))
    (List.cons_ne_nil _ _) hnd
    (fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ hu) fun hx =>
      mem_of_mem_erase (hu' x hx))
    (insert_subset hm (hG.subset.trans (erase_subset _ _)))
    (by
      rw [card_insert_of_notMem fun hh => (mem_erase.1 (hG.subset hh)).1 rfl, hG.card_eq]
      simp only [List.length_cons, List.length_append])
    (fun x hx k hk hkP => by
      simp only [mem_insert, not_or] at hkP
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h0u k hk hkP.1 fun e => hkP.2 (e ▸ hG.near_mem)
      · exact hG.zero_outside x hx k (mem_erase.2 ⟨hkP.1, hk⟩) hkP.2)
    (fun r hr hrL k hk => by
      rw [List.mem_cons, not_or] at hrL
      rcases mem_insert.1 hk with rfl | hk
      · exact h0 r hr hrL.1
      · exact hG.zero_rest r (mem_erase.2 ⟨hrL.1, hr⟩) hrL.2 k hk)
  have hw : ∀ Z : List ℕ, (∀ z ∈ Z, z ∈ R.erase u) → wts v (C.erase m) Z = wts v C Z :=
    fun Z hZ => List.map_congr_left fun z hz => hprod z (hZ z hz) z
  have lift : ∀ Z : List ℕ, Z.IsChain (Adj v (R.erase u) (C.erase m)) → Z.IsChain (Adj v R C) :=
    fun Z hZ => hZ.imp fun _ _ ha => ha.of_restrict hsub hprod'
  have hperm : ((l :: X).reverse ++ u :: q :: Y).Perm (u :: (l :: X ++ q :: Y)) :=
    List.perm_middle.trans (((List.reverse_perm _).append_right _).cons u)
  have hfC := mem_erase.1 (hG.subset hG.far_mem)
  refine ⟨m, j, f, u, l :: X, q :: Y,
    { isStd := ⟨?_, hperm.nodup_iff.2 hnd, ?_⟩
      single_mem := hm
      single_sq := hum
      single_zero := h0
      two := h2
      grow := ?_
      col_mem := hj
      col_ne := hjm
      centre_zero := h0u
      near := ?_
      far := ?_
      other := ?_ }⟩
  · refine List.isChain_append.2 ⟨List.isChain_reverse.2 ((lift _ hG.chain_left).imp
      fun _ _ ha => ha.symm), List.isChain_cons.2 ⟨by rintro _ ⟨⟩; exact hq,
        lift _ hG.chain_right⟩, fun x hx y hy => ?_⟩
    rw [List.getLast?_reverse, List.head?_cons, Option.mem_some_iff] at hx
    rw [List.head?_cons, Option.mem_some_iff] at hy
    exact hx ▸ hy ▸ hl.symm
  · rw [← hR]
    exact List.toFinset_eq_of_perm _ _ hperm
  · rw [← hw _ fun z hz => hu' z (List.mem_append_left _ hz),
      ← hw _ fun z hz => hu' z (List.mem_append_right _ hz)]
    exact hG.grow
  · rintro a ⟨⟩ b ⟨⟩
    exact ⟨by rw [mul_comm]; exact (hunit l hl).1, (hunit q hq).1,
      fun x hx e1 e2 e3 => hp.eq_zero x (mem_erase.2 ⟨e2, hx⟩) e1 e3⟩
  · intro a ha b hb
    have hpf := hG.far a ha b hb
    refine ⟨hfC.2, mem_of_mem_erase hpf.left_mem, mem_of_mem_erase hpf.right_mem, hpf.ne,
      hpf.left_sq, hpf.right_sq, fun x hx e1 e2 => ?_⟩
    by_cases hxu : x = u
    · exact hxu ▸ h0u f hfC.2 hfC.1 hG.ne.symm
    · exact hpf.eq_zero x (mem_erase.2 ⟨hxu, hx⟩) e1 e2
  · intro k hk hkm hkj hkf
    have hkP : k ∈ P := (mem_insert.1 (hPC.symm ▸ hk)).resolve_left hkm
    rw [← (hG.other k hkP hkj hkf).1]
    congr 1
    ext x
    simp only [mem_supp, mem_erase]
    constructor
    · rintro ⟨hx, hne⟩
      exact ⟨⟨fun e => hne (e ▸ h0u k hk hkm hkj), hx⟩, hne⟩
    · rintro ⟨⟨-, hx⟩, hne⟩
      exact ⟨hx, hne⟩

end Knot.SliceRibbon.Lisca
