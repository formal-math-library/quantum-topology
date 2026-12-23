/-
Commensurators of elements of infinite order in free products.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.CyclicWord
import Canon.Lemmas.GroupTheory.FreeProductConjugate
import Canon.Lemmas.GroupTheory.FreeProductSyllables

/-!
# Commensurators in free products of commutative groups

An element that commutes with a cyclically reduced word of at least two letters changes only a
bounded head of its powers, and a bounded tail.  Two such elements change the length of a high
power by amounts that add up, so their products in both orders have words of the same length with
a common head and a common tail: they commute.  If all factors are commutative, it follows that
the elements that conjugate a non-trivial power of an element of infinite order to a power of it
have commuting squares.

## Main results

* `UniversalPairing.commute_of_commute_cyclicWord`
* `UniversalPairing.commute_sq_of_conj_zpow_coprodI`
-/

open Monoid Monoid.CoprodI

namespace UniversalPairing

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- A reduced word is the product of its first letters and of the others. -/
theorem exists_take_drop (v : Word G) (n : ℕ) : ∃ a r : Word G, a.toList = v.toList.take n ∧
    r.toList = v.toList.drop n ∧ v.prod = a.prod * r.prod := by
  refine ⟨⟨v.toList.take n, fun l hl => v.ne_one l (List.mem_of_mem_take hl), v.chain_ne.take n⟩,
    ⟨v.toList.drop n, fun l hl => v.ne_one l (List.mem_of_mem_drop hl), v.chain_ne.drop n⟩, rfl,
    rfl, ?_⟩
  simp only [Word.prod]
  rw [← List.prod_append, ← List.map_append, List.take_append_drop]

variable [DecidableEq ι] [∀ i, DecidableEq (G i)]

/-- Multiplication by an element changes words with the same head in the same way. -/
theorem exists_smul_eq_append (x : CoprodI G) : ∃ n : ℕ, ∀ v : Word G, ∀ a : Word G,
    a.toList = v.toList.take n → (x • v).toList = (x • a).toList ++ v.toList.drop n := by
  obtain ⟨n, hn⟩ := Word.exists_drop_suffix_smul x
  refine ⟨n, fun v a ha => ?_⟩
  obtain ⟨b, r, hb, hr, hv⟩ := exists_take_drop v n
  obtain rfl : a = b := Word.ext (ha.trans hb.symm)
  obtain ⟨t, ht⟩ := hn v
  let T : Word G := ⟨t, fun l hl => (x • v).ne_one l (ht ▸ List.mem_append_left _ hl),
    (List.isChain_append.1 (ht ▸ (x • v).chain_ne)).1⟩
  have hT : (x • v).prod = T.prod * r.prod := by
    simp only [Word.prod, ← ht, hr, List.map_append, List.prod_append, T]
  rw [Word.prod_smul, hv, ← mul_assoc, mul_left_inj, ← Word.prod_smul] at hT
  rw [← ht, Word.equiv.symm.injective hT]

/-- An element that commutes with the product of a reduced word changes a bounded tail of it. -/
theorem exists_take_prefix_smul (z : CoprodI G) : ∃ d : ℕ, ∀ v : Word G, Commute z v.prod →
    v.toList.take (v.toList.length - d) <+: (z • v).toList := by
  obtain ⟨d, hd⟩ := Word.exists_drop_suffix_smul z⁻¹
  refine ⟨d, fun v hv => ?_⟩
  have hzv : z • v = (z * v.prod) • (Word.empty : Word G) := by rw [mul_smul, Word.prod_smul_empty]
  have e := hd (v.prod⁻¹ • (Word.empty : Word G))
  rw [← mul_smul, ← mul_inv_rev, ← hv.eq, Word.toList_inv_smul_empty, Word.toList_inv_smul_empty,
    Word.prod_smul_empty, ← hzv, List.drop_reverse, List.length_map, ← List.map_take,
    List.reverse_suffix] at e
  simpa [List.map_map, Function.comp_def] using e.map fun a => (⟨a.1, a.2⁻¹⟩ : Σ i, G i)

/-- Two lists of one length with a common head and a common tail that cover them are equal. -/
theorem eq_of_prefix_of_suffix {α : Type*} {l l' p q : List α} (hlen : l.length = l'.length)
    (hp : p <+: l) (hp' : p <+: l') (hq : q <:+ l) (hq' : q <:+ l')
    (h : l.length ≤ p.length + q.length) : l = l' := by
  obtain ⟨t, rfl⟩ := hq
  obtain ⟨t', rfl⟩ := hq'
  simp only [List.length_append] at hlen h
  have h1 : t.length = t'.length := by omega
  have h2 : t <+: p := List.prefix_of_prefix_length_le (List.prefix_append t q) hp (by omega)
  have h3 : t' <+: p := List.prefix_of_prefix_length_le (List.prefix_append t' q) hp' (by omega)
  rw [(List.prefix_of_prefix_length_le h2 h3 h1.le).eq_of_length h1]

/-- **Elements that commute with one cyclically reduced word commute with each other.** -/
theorem commute_of_commute_cyclicWord {w : Word G} (hw : w.toList ≠ [])
    (hcyc : ∀ a ∈ w.toList.getLast?, ∀ b ∈ w.toList.head?, a.1 ≠ b.1) {x y : CoprodI G}
    (hx : Commute x w.prod) (hy : Commute y w.prod) : Commute x y := by
  obtain ⟨nx, hnx⟩ := exists_smul_eq_append x
  obtain ⟨ny, hny⟩ := exists_smul_eq_append y
  obtain ⟨dx, hdx⟩ := exists_take_prefix_smul x
  obtain ⟨dy, hdy⟩ := exists_take_prefix_smul y
  obtain ⟨d, hd⟩ := exists_take_prefix_smul (x * y)
  obtain ⟨d', hd'⟩ := exists_take_prefix_smul (y * x)
  obtain ⟨e, he⟩ := Word.exists_drop_suffix_smul (x * y)
  obtain ⟨e', he'⟩ := Word.exists_drop_suffix_smul (y * x)
  set N := nx + ny + dx + dy + d + d' + e + e' + syllableLength (x * y)
  obtain ⟨v, hv, hvp⟩ := Word.exists_toList_eq_flatten_replicate hcyc N
  have hlen : N ≤ v.toList.length := by
    rw [hv, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    exact Nat.le_mul_of_pos_right N (List.length_pos_iff.2 hw)
  have hxv : Commute x v.prod := hvp ▸ hx.pow_right N
  have hyv : Commute y v.prod := hvp ▸ hy.pow_right N
  obtain ⟨a, -, ha, -⟩ := exists_take_drop v nx
  obtain ⟨b, -, hb, -⟩ := exists_take_drop v ny
  have key : ∀ {z : CoprodI G} {k c : ℕ} {f : Word G}, f.toList = v.toList.take k → k + c ≤ N →
      v.toList.take (v.toList.length - c) <+: (z • v).toList →
        f.toList = (z • v).toList.take k := by
    rintro z k c f hf hk ⟨t, ht⟩
    rw [hf, ← ht, List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
      min_eq_left (by omega)]
  have hxy := congrArg List.length (hnx (y • v) a (key ha (by omega) (hdy v hyv)))
  have hyx := congrArg List.length (hny (x • v) b (key hb (by omega) (hdx v hxv)))
  have hx1 := congrArg List.length (hnx v a ha)
  have hy1 := congrArg List.length (hny v b hb)
  have hx2 := (hdx v hxv).length_le
  have hy2 := (hdy v hyv).length_le
  rw [List.length_append, List.length_drop] at hxy hyx hx1 hy1
  rw [List.length_take] at hx2 hy2
  rw [← mul_smul] at hxy hyx
  have hle := length_smul_le (x * y) v
  have h : (x * y) • v = (y * x) • v := by
    refine Word.ext (eq_of_prefix_of_suffix (p := v.toList.take (v.toList.length - (d + d')))
      (q := v.toList.drop (e + e')) (by omega) ?_ ?_ ?_ ?_ ?_)
    · exact (List.take_prefix_take_left (by omega)).trans (hd v (hxv.mul_left hyv))
    · exact (List.take_prefix_take_left (by omega)).trans (hd' v (hyv.mul_left hxv))
    · exact (List.drop_suffix_drop_left _ (by omega)).trans (he v)
    · exact (List.drop_suffix_drop_left _ (by omega)).trans (he' v)
    · rw [List.length_take, List.length_drop]
      omega
  have := congrArg Word.prod h
  rwa [Word.prod_smul, Word.prod_smul, mul_left_inj] at this

/-- Powers of a cyclically reduced word are shortest among their conjugates. -/
theorem natAbs_le_of_conj_zpow {i j : ι} (w : NeWord G i j) (hij : i ≠ j) {a : CoprodI G} {m n : ℤ}
    (h : a * w.prod ^ m * a⁻¹ = w.prod ^ n) : n.natAbs ≤ m.natAbs := by
  rcases Nat.eq_zero_or_pos n.natAbs with h0 | h0
  · omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  obtain ⟨v, hv, hl⟩ := w.exists_pow hij k
  have hzpow : ∀ m : ℤ, syllableLength (w.prod ^ m) ≤ m.natAbs * w.toList.length := fun m => by
    rw [← w.syllableLength_prod]
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · simpa using syllableLength_pow_le w.prod m
    · simpa [syllableLength_inv] using syllableLength_pow_le w.prod m
  have key : ∀ m' : ℤ, m'.natAbs = m.natAbs → a * w.prod ^ m' * a⁻¹ = v.prod →
      n.natAbs ≤ m.natAbs := fun m' hm' he => by
    have h1 := (v.length_le_of_conj hij he).trans (hzpow m')
    rw [hl, hm'] at h1
    exact hk ▸ Nat.le_of_mul_le_mul_right h1 w.length_pos
  rcases Int.natAbs_eq n with hn | hn
  · exact key m rfl (by rw [h, hn, hk, zpow_natCast, hv])
  · exact key (-m) (by simp) (by
      rw [zpow_neg, ← conj_inv, h, hn, hk, zpow_neg, inv_inv, zpow_natCast, hv])

/-- If an element conjugates a power of a cyclically reduced word to a power of it, its square
commutes with that power. -/
theorem commute_sq_zpow {i j : ι} (w : NeWord G i j) (hij : i ≠ j) {a : CoprodI G} {m n : ℤ}
    (h : a * w.prod ^ m * a⁻¹ = w.prod ^ n) : Commute (a * a) (w.prod ^ m) := by
  have h' : a⁻¹ * w.prod ^ n * a⁻¹⁻¹ = w.prod ^ m := by rw [← h]; group
  have hmn := (natAbs_le_of_conj_zpow w hij h).antisymm (natAbs_le_of_conj_zpow w hij h')
  have h2 : a * w.prod ^ n * a⁻¹ = w.prod ^ m := by
    rcases Int.natAbs_eq_natAbs_iff.1 hmn with e | e
    · rw [e, h, e]
    · rw [e, zpow_neg, ← conj_inv, h, e, zpow_neg, inv_inv]
  rw [← h] at h2
  exact mul_inv_eq_iff_eq_mul.1 (Eq.trans (by group) h2)

/-- **Commensurators in free products.**  In a free product of commutative groups, elements that
conjugate non-trivial powers of one element of infinite order to powers of it have commuting
squares. -/
theorem commute_sq_of_conj_zpow_coprodI (hG : ∀ i (a b : G i), Commute a b) {u a b : CoprodI G}
    (hu : ∀ n : ℤ, n ≠ 0 → u ^ n ≠ 1) {m n k l : ℤ} (hm : m ≠ 0) (hk : k ≠ 0)
    (ha : a * u ^ m * a⁻¹ = u ^ n) (hb : b * u ^ k * b⁻¹ = u ^ l) : Commute (a * a) (b * b) := by
  have conj : ∀ {p v c : CoprodI G} {m n : ℤ}, u = p * v * p⁻¹ → c * u ^ m * c⁻¹ = u ^ n →
      (p⁻¹ * c * p) * v ^ m * (p⁻¹ * c * p)⁻¹ = v ^ n := fun {p v c m n} hp h => by
    rw [hp, conj_zpow, conj_zpow] at h
    calc _ = p⁻¹ * (c * (p * v ^ m * p⁻¹) * c⁻¹) * p := by group
      _ = v ^ n := by rw [h]; group
  have back : ∀ p : CoprodI G, Commute (p⁻¹ * a * p * (p⁻¹ * a * p)) (p⁻¹ * b * p * (p⁻¹ * b * p)) →
      Commute (a * a) (b * b) := fun p h => by
    have := h.map (MulAut.conj p).toMonoidHom
    simpa [mul_assoc] using this
  rcases exists_conj_of_or_neWord u with rfl | ⟨i, c, p, hp⟩ | ⟨i, j, w, p, hij, hp⟩
  · exact absurd (one_zpow 1) (hu 1 one_ne_zero)
  · have hc : ∀ {m : ℤ}, m ≠ 0 → c ^ m ≠ 1 := fun {m} hm h => hu m hm (by
      rw [hp, conj_zpow, ← map_zpow, h, map_one, mul_one, mul_inv_cancel])
    have ha' := conj hp ha
    have hb' := conj hp hb
    rw [← map_zpow, ← map_zpow] at ha' hb'
    obtain ⟨a', ha'⟩ := (LowDimensionalTopology.FreeProduct.eq_and_mem_range_of_conj (hc hm) ha').2
    obtain ⟨b', hb'⟩ := (LowDimensionalTopology.FreeProduct.eq_and_mem_range_of_conj (hc hk) hb').2
    refine back p ?_
    rw [← ha', ← hb']
    have := (hG i a' b').map (of (M := G) (i := i))
    exact (this.mul_left this).mul_right (this.mul_left this)
  · obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_pos.2 (mul_ne_zero hm hk)).ne'
    obtain ⟨v, hv, -⟩ := w.exists_pow hij N
    have hN' : ∀ {c}, Commute c (w.prod ^ (m * k)) → Commute c v.prod := fun {c} hc => by
      rw [hv, ← Nat.succ_eq_add_one, ← hN]
      rcases Int.natAbs_eq (m * k) with h | h
      · rwa [h, zpow_natCast] at hc
      · rw [h, zpow_neg, zpow_natCast] at hc
        simpa using hc.inv_right
    refine back p (commute_of_commute_cyclicWord (w := v.toWord) v.toList_ne_nil ?_ ?_ ?_)
    · intro a ha b hb
      obtain rfl := Option.some.inj (v.toList_getLast?.symm.trans ha)
      obtain rfl := Option.some.inj (v.toList_head?.symm.trans hb)
      exact hij.symm
    · exact hN' (by rw [zpow_mul]; exact (commute_sq_zpow w hij (conj hp ha)).zpow_right k)
    · refine hN' ?_
      rw [mul_comm, zpow_mul]
      exact (commute_sq_zpow w hij (conj hp hb)).zpow_right m

end UniversalPairing
