/-
The centraliser of a product of letters from distinct factors of a free product.
-/
import Canon.Lemmas.GroupTheory.FreeProductConjugate
import Canon.Lemmas.GroupTheory.FreeProductSyllables

/-!
# Centralisers of products of distinct letters in a free product

Let a reduced word have at least two letters, all in different factors. An element that commutes
with a power of its product changes only a bounded head and a bounded tail of the higher powers,
and the two periodic words only fit in phase, so it is itself a power of the product.

## Main results

* `Monoid.CoprodI.Word.not_isOfFinOrder_prod`
* `Monoid.CoprodI.Word.mem_zpowers_of_commute_pow`
* `Monoid.CoprodI.not_isOfFinOrder_and_mem_zpowers_of_commute`
-/

namespace Monoid.CoprodI.Word

/-- A letter of a repeated list is the letter of the list at the index modulo its length. -/
theorem getElem?_flatten_replicate {α : Type*} (l : List α) {k j : ℕ} (hj : j < k * l.length) :
    (List.replicate k l).flatten[j]? = l[j % l.length]? := by
  induction k generalizing j with
  | zero => simp at hj
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.getElem?_append]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]
    · rw [ih (by rw [Nat.succ_mul] at hj; omega), ← Nat.mod_eq_sub_mod (not_lt.1 h)]

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [DecidableEq ι]
  [∀ i, DecidableEq (G i)]

omit [DecidableEq ι] [∀ i, DecidableEq (G i)] in
/-- The first and the last of at least two letters from distinct factors differ. -/
theorem fst_getLast_ne_fst_head {w : Word G} (hw : (w.toList.map Sigma.fst).Nodup)
    (hlen : 2 ≤ w.toList.length) :
    ∀ a ∈ w.toList.getLast?, ∀ b ∈ w.toList.head?, a.1 ≠ b.1 := by
  intro a ha b hb e
  rw [Option.mem_def, List.getLast?_eq_getElem?] at ha
  rw [Option.mem_def, List.head?_eq_getElem?] at hb
  obtain ⟨hi, hia⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨hj, hjb⟩ := List.getElem?_eq_some_iff.1 hb
  have : w.toList.length - 1 = 0 :=
    (hw.getElem_inj_iff (hi := by simpa using hi) (hj := by simpa using hj)).1
      (by simp only [List.getElem_map, hia, hjb, e])
  omega

/-- A product of at least two letters from distinct factors has infinite order. -/
theorem not_isOfFinOrder_prod {w : Word G} (hw : (w.toList.map Sigma.fst).Nodup)
    (hlen : 2 ≤ w.toList.length) : ¬IsOfFinOrder w.prod := by
  intro h
  obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  obtain ⟨v, hv, hvp⟩ := exists_toList_eq_flatten_replicate (fst_getLast_ne_fst_head hw hlen) k
  have h0 : v = empty := by rw [← prod_smul_empty v, hvp, hk1, one_smul]
  have h1 := congrArg List.length hv
  rw [h0, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul] at h1
  have h2 : 0 < k * w.toList.length := Nat.mul_pos hk (by omega)
  rw [← h1] at h2
  exact lt_irrefl 0 h2

/-- **What commutes with a power of a product of letters from distinct factors is a power of the
product.** -/
theorem mem_zpowers_of_commute_pow {w : Word G} (hw : (w.toList.map Sigma.fst).Nodup)
    (hlen : 2 ≤ w.toList.length) {y : CoprodI G} {n : ℕ} (hn : 0 < n)
    (h : Commute y (w.prod ^ n)) : y ∈ Subgroup.zpowers w.prod := by
  have hcyc := fst_getLast_ne_fst_head hw hlen
  set l := w.toList with hl
  set m := l.length with hm
  have hphase : ∀ {i j : ℕ}, l[i % m]? = l[j % m]? → i % m = j % m := fun {i j} e => by
    have hi : i % m < m := Nat.mod_lt _ (by omega)
    have hj : j % m < m := Nat.mod_lt _ (by omega)
    refine (hw.getElem_inj_iff (hi := by simpa using hi) (hj := by simpa using hj)).1 ?_
    simp only [List.getElem_map]
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.some_inj] at e
    exact congrArg Sigma.fst e
  have hpow := exists_toList_eq_flatten_replicate hcyc
  obtain ⟨d₁, h₁⟩ := exists_drop_suffix_smul y
  obtain ⟨d₂, h₂⟩ := exists_drop_suffix_smul y⁻¹
  set K := d₁ + d₂ + syllableLength y + 1
  set N := n * K
  have hN : d₁ + d₂ + syllableLength y + 1 ≤ N := Nat.le_mul_of_pos_left K hn
  have hNm : 2 * N ≤ N * m := by rw [mul_comm]; exact Nat.mul_le_mul_left N hlen
  have hc : Commute y (w.prod ^ N) := by rw [pow_mul]; exact h.pow_right K
  obtain ⟨v, hv, hvp⟩ := hpow N
  have hvl : v.toList.length = N * m := by simp [hv, hm, hl, List.sum_replicate]
  set L := (y • v).toList with hL
  have hyv : y • v = (y * w.prod ^ N) • (empty : Word G) := by
    rw [mul_smul, ← hvp, prod_smul_empty]
  have hLle : L.length ≤ syllableLength y + N * m := hvl ▸ length_smul_le y v
  -- the tail
  obtain ⟨t, ht⟩ := h₁ v
  rw [← hL] at ht
  -- the head
  have hpre : v.toList.take (N * m - d₂) <+: L := by
    have e := h₂ (v.prod⁻¹ • (empty : Word G))
    rw [← mul_smul, show y⁻¹ * v.prod⁻¹ = (y * w.prod ^ N)⁻¹ by rw [hvp, ← mul_inv_rev, hc.eq],
      toList_inv_smul_empty, toList_inv_smul_empty, prod_smul_empty, ← hyv, ← hL,
      List.drop_reverse, List.length_map, hvl, ← List.map_take, List.reverse_suffix] at e
    simpa [List.map_map, Function.comp_def] using e.map fun a => (⟨a.1, a.2⁻¹⟩ : Σ i, G i)
  have hhead : ∀ j, j < N * m - d₂ → L[j]? = l[j % m]? := fun j hj => by
    rw [← getElem?_flatten_replicate l (k := N) (hj.trans_le (Nat.sub_le _ _)), ← hv]
    obtain ⟨r, hr⟩ := hpre
    rw [← hr, List.getElem?_append_left (by simp [hvl]; omega),
      List.getElem?_take_of_lt hj]
  have htail : ∀ j, j < N * m - d₁ → L[t.length + j]? = l[(d₁ + j) % m]? := fun j hj => by
    rw [← getElem?_flatten_replicate l (k := N) (show d₁ + j < N * m by omega), ← hv, ← ht,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_drop]
  have hLlen : L.length = t.length + (N * m - d₁) := by
    rw [← ht, List.length_append, List.length_drop, hvl]
  -- the phases agree
  have hT : t.length % m = d₁ % m := hphase (by
    rw [← hhead t.length (by omega)]
    simpa using htail 0 (by omega))
  have hdvd : m ∣ L.length := by
    rw [hLlen, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hT, ← Nat.add_mod,
      Nat.add_sub_cancel' (by omega), Nat.mul_mod_left]
  obtain ⟨q, hq⟩ := hdvd
  obtain ⟨u, hu, hup⟩ := hpow q
  have hLu : L = u.toList := List.ext_getElem? fun j => by
    rw [hu]
    by_cases hj : j < L.length
    · rw [getElem?_flatten_replicate l (show j < q * m by rw [hq] at hj; rwa [mul_comm])]
      by_cases hjT : j < t.length
      · exact hhead j (by omega)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hjT)
        rw [htail i (by omega), Nat.add_mod d₁, ← hT, ← Nat.add_mod]
    · rw [List.getElem?_eq_none (not_lt.1 hj), List.getElem?_eq_none]
      rw [hq, mul_comm] at hj
      simpa [hm, List.sum_replicate] using not_lt.1 hj
  have hyu : y * w.prod ^ N = w.prod ^ q := by
    rw [← hup, ← equiv.symm_apply_apply (y * w.prod ^ N)]
    exact congrArg prod (hyv.symm.trans (Word.ext hLu))
  refine Subgroup.mem_zpowers_iff.2 ⟨(q : ℤ) - N, ?_⟩
  rw [zpow_sub, zpow_natCast, zpow_natCast, ← hyu, mul_inv_cancel_right]

end Monoid.CoprodI.Word

namespace Monoid.CoprodI

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- A list of factors, each letter placed at its own position, multiplies to a word in these
letters, one from each factor. -/
theorem exists_word_prod_extend [Finite ι] {I : Type*} {k : ι → I} (hk : Function.Injective k)
    (a : ∀ j, G j) (ha : ∀ j, a j ≠ 1) {l : List I} (hl : l.Nodup) (hkl : ∀ j, k j ∈ l) :
    ∃ w : Word G, (w.toList.map Sigma.fst).Nodup ∧ w.toList.length = Nat.card ι ∧
      w.prod = (l.map (Function.extend k (fun j => of (a j)) 1)).prod := by
  classical
  have := Fintype.ofFinite ι
  let js := l.filterMap (Function.partialInv k)
  have hpi : ∀ i j, Function.partialInv k i = some j ↔ k j = i := fun i j =>
    hk.isPartialInv j i
  have hnd : js.Nodup := hl.filterMap fun i i' j hj hj' =>
    ((hpi i j).1 hj).symm.trans ((hpi i' j).1 hj')
  refine ⟨⟨js.map fun j => ⟨j, a j⟩, fun x hx => ?_, List.isChain_map _ |>.2 hnd.isChain⟩, ?_,
    ?_, ?_⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact ha j
  · simpa [Function.comp_def] using hnd
  · rw [List.length_map, Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup hnd]
    refine congrArg Finset.card (Finset.eq_univ_of_forall fun j => ?_)
    exact List.mem_toFinset.2 (List.mem_filterMap.2 ⟨k j, hkl j, (hpi _ j).2 rfl⟩)
  · simp only [Word.prod, List.map_map, js, Function.comp_def]
    clear hnd hkl hl
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.filterMap_cons, List.map_cons, List.prod_cons]
      cases h : Function.partialInv k i with
      | none =>
        have hi : ¬∃ j, k j = i := fun ⟨j, hj⟩ => by
          rw [(hpi i j).2 hj] at h
          cases h
        simpa [Function.extend_apply' _ _ _ hi] using ih
      | some j => simp [← (hpi i j).1 h, hk.extend_apply, ih]

/-- **Letters from distinct factors, in any order, turned and conjugated.** The product has
infinite order and generates the centraliser of each of its positive powers. -/
theorem not_isOfFinOrder_and_mem_zpowers_of_commute [Finite ι] {I : Type*} {k : ι → I}
    (hk : Function.Injective k) (hι : 2 ≤ Nat.card ι) (a : ∀ j, G j) (ha : ∀ j, a j ≠ 1)
    {l : List I} (hl : l.Nodup) (hkl : ∀ j, k j ∈ l) (d : ℤˣ) (u : CoprodI G)
    {g : CoprodI G}
    (hg : g = u * (l.map (Function.extend k (fun j => of (a j)) 1)).prod ^ (d : ℤ) * u⁻¹) :
    ¬IsOfFinOrder g ∧ ∀ y (n : ℕ), 0 < n → Commute y (g ^ n) → y ∈ Subgroup.zpowers g := by
  classical
  obtain ⟨w, hnd, hlen, hw⟩ := exists_word_prod_extend hk a ha hl hkl
  rw [← hw, show u * w.prod ^ (d : ℤ) * u⁻¹ = MulAut.conj u (w.prod ^ (d : ℤ)) from rfl] at hg
  subst hg
  refine ⟨fun h => Word.not_isOfFinOrder_prod hnd (hlen ▸ hι) ?_, fun y n hn hy => ?_⟩
  · have h1 := (MulAut.conj u).symm.toMonoidHom.isOfFinOrder h
    rw [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h1
    rcases Int.units_eq_one_or d with rfl | rfl <;> simpa using h1
  · rw [← map_pow] at hy
    have h1 := hy.map (MulAut.conj u).symm.toMonoidHom
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h1
    have h2 : (MulAut.conj u).symm y ∈ Subgroup.zpowers w.prod :=
      Word.mem_zpowers_of_commute_pow hnd (hlen ▸ hι) hn (by
        rcases Int.units_eq_one_or d with rfl | rfl <;> simpa using h1)
    rw [show Subgroup.zpowers w.prod = Subgroup.zpowers (w.prod ^ (d : ℤ)) by
      rcases Int.units_eq_one_or d with rfl | rfl <;> simp] at h2
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 h2
    exact ⟨m, ((map_zpow (MulAut.conj u) _ m).symm.trans (congrArg _ hm)).trans
      ((MulAut.conj u).apply_symm_apply y)⟩

end Monoid.CoprodI
