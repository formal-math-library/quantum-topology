import Canon.Lemmas.Links3.Proofs.Lisca.Subset
import Canon.Published3.Lisca.StandardTypes

/-!
# Columns with two entries

Lisca's proof follows the basis vectors that occur in exactly two of the vectors of a standard
subset.  In the tables of the library's proof these are the columns with two entries, and it asks in
addition that the entries be units.  Along a single path with Lisca's invariant `-2` or `-1` this
follows by counting the squares of the columns.

## Main definitions

* `Published3.Links.LiscaSubset.pairs`: the places of the basis vectors that occur in exactly two of
  the vectors.

## Main results

* `Published3.Links.LiscaSubset.isPairCol_iff`: columns with two unit entries and the places of a
  basis vector.
* `Published3.Links.LiscaSubset.pairs_eq_iff_isPairCol`: all columns with two entries.
-/

namespace Published3.Links.LiscaSubset

open Finset Matrix Knot.SliceRibbon

variable {n m : ℕ} {v : ℕ → ℕ → ℤ} {R C : Finset ℕ}

/-- The sets `E_l` with two elements, each as often as it occurs. -/
def pairs (w : Fin n → Fin n → ℤ) : Multiset (Finset ℕ) :=
  (univ.val.map (Published3.Lisca.support w)).filter fun E => E.card = 2

/-- A column with unit entries in two rows and no other entry has square two. -/
theorem colSq_of_isPairCol {k a b : ℕ} (hp : Lisca.IsPairCol v R C k a b) :
    Lisca.colSq v R k = 2 := by
  rw [Lisca.colSq, ← sum_subset (s₁ := {a, b}) (by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hp.left_mem
    · rw [mem_singleton.1 hx]
      exact hp.right_mem) (fun x hx hx' => by
    simp only [mem_insert, mem_singleton, not_or] at hx'
    rw [hp.eq_zero x hx hx'.1 hx'.2, mul_zero]), sum_pair hp.ne, hp.left_sq, hp.right_sq]
  norm_num

/-- A column of square two has unit entries in two rows and no other entry. -/
theorem exists_isPairCol {k : ℕ} (hk : k ∈ C) (h2 : Lisca.colSq v R k = 2) :
    ∃ a b, Lisca.IsPairCol v R C k a b := by
  obtain ⟨a, ha, hne⟩ : ∃ a ∈ R, v a k * v a k ≠ 0 :=
    exists_ne_zero_of_sum_ne_zero (by rw [← Lisca.colSq, h2]; norm_num)
  obtain ⟨h1, b, hb, hba, h1', h0⟩ := Lisca.exists_other_of_ip_two (v := fun k r => v r k) ha h2
    (left_ne_zero_of_mul hne)
  exact ⟨a, b, hk, ha, hb, hba.symm, h1, h1', h0⟩

/-- A column with unit entries in two rows and no other entry meets two rows. -/
theorem card_supp_of_isPairCol {k a b : ℕ} (hp : Lisca.IsPairCol v R C k a b) :
    #(Lisca.supp v R k) = 2 := by
  rw [← card_pair hp.ne]
  congr 1
  ext x
  rw [Lisca.mem_supp, mem_insert, mem_singleton]
  constructor
  · exact fun hx => hp.eq_or_eq hx.1 hx.2
  · rintro (rfl | rfl)
    exacts [⟨hp.left_mem, hp.ne_zero.1⟩, ⟨hp.right_mem, hp.ne_zero.2⟩]

/-- Along a single path with Lisca's invariant above `-3` every column has square at least two. -/
theorem two_le_colSq (h : Lisca.IsConfig v R C) {Z : List ℕ} (hZ : Lisca.IsStd v R C Z)
    (hI : -3 < Lisca.configExcess v R C) {k : ℕ} (hk : k ∈ C) : 2 ≤ Lisca.colSq v R k := by
  obtain ⟨r, hr⟩ := h.supp_nonempty hk
  rw [Lisca.mem_supp] at hr
  have hnn : ∀ s ∈ R.erase r, 0 ≤ v s k * v s k := fun s _ => mul_self_nonneg _
  have hs : v r k * v r k + ∑ s ∈ R.erase r, v s k * v s k = Lisca.colSq v R k :=
    add_sum_erase R (fun s => v s k * v s k) hr.1
  have h1 : 0 < v r k * v r k := mul_self_pos.2 hr.2
  by_contra hlt
  have h0 := sum_nonneg hnn
  have h2 : ∑ s ∈ R.erase r, v s k * v s k = 0 := by omega
  have h3 := (sum_eq_zero_iff_of_nonneg hnn).1 h2
  have hA := hZ.irreducible.isTypeA h hk hr.1 (by omega) fun s hs hsr =>
    mul_self_eq_zero.1 (h3 s (mem_erase.2 ⟨hsr, hs⟩))
  exact absurd hA.configExcess_eq (by omega)

/-- **Columns with two entries have unit entries**, along a single path with Lisca's invariant `-2`
or `-1`, when there are at most three or at most two columns of square two. -/
theorem colSq_eq_two (h : Lisca.IsConfig v R C) {Z : List ℕ} (hZ : Lisca.IsStd v R C Z)
    (hI : -3 < Lisca.configExcess v R C)
    (hU : (#{k ∈ C | Lisca.colSq v R k = 2} : ℤ) ≤ 1 - Lisca.configExcess v R C) {k : ℕ}
    (hk : k ∈ C) (h2 : #(Lisca.supp v R k) = 2) : Lisca.colSq v R k = 2 := by
  by_contra hne
  -- the column has an entry that is no unit, so that its square is at least five
  have h5 : 5 ≤ Lisca.colSq v R k := by
    obtain ⟨a, b, hab, hs⟩ := card_eq_two.1 h2
    have hsq : Lisca.colSq v R k = v a k * v a k + v b k * v b k := by
      rw [Lisca.colSq, ← sum_pair (f := fun r => v r k * v r k) hab, ← hs]
      refine (sum_subset (filter_subset _ _) fun x hx hx' => ?_).symm
      rw [Lisca.eq_zero_of_notMem_supp hx hx', mul_zero]
    have ha : v a k ≠ 0 := (Lisca.mem_supp.1 (hs ▸ mem_insert_self a {b})).2
    have hb : v b k ≠ 0 := (Lisca.mem_supp.1 (hs ▸ mem_insert_of_mem (mem_singleton_self b))).2
    have key : ∀ x : ℤ, x ≠ 0 → x * x = 1 ∨ 4 ≤ x * x := fun x hx => by
      rcases le_or_gt 2 x with e | e
      · right; nlinarith
      rcases le_or_gt x (-2) with e' | e'
      · right; nlinarith
      · rcases (show x = -1 ∨ x = 1 by omega) with rfl | rfl <;> simp
    rcases key _ ha with ha | ha <;> rcases key _ hb with hb | hb <;> omega
  have hsum := Lisca.configExcess_eq_sum_colSq h
  rw [← add_sum_erase C _ hk] at hsum
  have hle : ∑ l ∈ C.erase k, (if Lisca.colSq v R l = 2 then (-1 : ℤ) else 0) ≤
      ∑ l ∈ C.erase k, (Lisca.colSq v R l - 3) := by
    refine sum_le_sum fun l hl => ?_
    have := two_le_colSq h hZ hI (mem_of_mem_erase hl)
    split_ifs <;> omega
  have hcount : ∑ l ∈ C.erase k, (if Lisca.colSq v R l = 2 then (-1 : ℤ) else 0) =
      -(#{l ∈ C | Lisca.colSq v R l = 2} : ℤ) := by
    have h0 := add_sum_erase C (fun l => if Lisca.colSq v R l = 2 then (-1 : ℤ) else 0) hk
    simp only [if_neg hne, zero_add] at h0
    rw [h0, ← sum_filter, sum_const, nsmul_eq_mul, mul_neg_one]
  omega

/-- The sets `E_l` with two elements are the different sets `S a` exactly when they belong to some
basis vectors `e a` and no other basis vector occurs in exactly two vectors. -/
theorem pairs_eq_iff (w : Fin n → Fin n → ℤ) {S : Fin m → Finset ℕ} (hS : Function.Injective S)
    (h2 : ∀ a, #(S a) = 2) :
    pairs w = univ.val.map S ↔
      ∃ e : Fin m → Fin n, (∀ a, Published3.Lisca.support w (e a) = S a) ∧
        ∀ l, #(Published3.Lisca.support w l) = 2 → ∃ a, e a = l := by
  have hpairs : pairs w =
      (univ.filter fun l => #(Published3.Lisca.support w l) = 2).val.map
        (Published3.Lisca.support w) := Multiset.filter_map _ _ _
  constructor
  · intro h
    have hmem : ∀ a, ∃ l, Published3.Lisca.support w l = S a := fun a => by
      have ha : S a ∈ pairs w := h ▸ Multiset.mem_map_of_mem S (mem_univ_val a)
      rw [hpairs] at ha
      obtain ⟨l, -, hl⟩ := Multiset.mem_map.1 ha
      exact ⟨l, hl⟩
    choose e he using hmem
    have hinj : Function.Injective e := fun a b hab => hS (by rw [← he, ← he, hab])
    have hcard : #(univ.filter fun l => #(Published3.Lisca.support w l) = 2) = m := by
      have := congrArg Multiset.card (hpairs.symm.trans h)
      rw [Multiset.card_map, Multiset.card_map] at this
      exact this.trans (card_fin m)
    have himg : univ.image e = univ.filter fun l => #(Published3.Lisca.support w l) = 2 := by
      refine eq_of_subset_of_card_le (fun l hl => ?_) ?_
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hl
        exact mem_filter.2 ⟨mem_univ _, by rw [he, h2]⟩
      · rw [hcard, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    refine ⟨e, he, fun l hl => ?_⟩
    obtain ⟨a, -, ha⟩ := mem_image.1 (himg ▸ mem_filter.2 ⟨mem_univ l, hl⟩ : l ∈ univ.image e)
    exact ⟨a, ha⟩
  · rintro ⟨e, he, hall⟩
    have hinj : Function.Injective e := fun a b hab => hS (by rw [← he, ← he, hab])
    have himg : (univ.filter fun l => #(Published3.Lisca.support w l) = 2) =
        univ.map ⟨e, hinj⟩ := by
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
      exact ⟨hall l, by rintro ⟨a, rfl⟩; rw [he, h2]⟩
    rw [hpairs, himg, map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun a _ => he a

variable (ρ : Fin n ≃ R) (γ : Fin n ≃ C)

/-- The places of a basis vector are those of the rows that meet the column. -/
theorem mem_support_iff (l i : Fin n) :
    (i : ℕ) + 1 ∈ Published3.Lisca.support (vectors v ρ γ) l ↔ v (ρ i) (γ l) ≠ 0 := by
  simp only [Published3.Lisca.support, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨j, hj, hji⟩ => Fin.ext (Nat.succ_injective hji) ▸ hj, fun h => ⟨i, h, rfl⟩⟩

/-- As many vectors contain a basis vector as rows meet the column. -/
theorem card_support (l : Fin n) :
    #(Published3.Lisca.support (vectors v ρ γ) l) = #(Lisca.supp v R (γ l)) := by
  rw [Published3.Lisca.support, card_image_of_injective _ fun i j h => Fin.ext (by simpa using h)]
  refine card_bij (fun i _ => (ρ i : ℕ)) (fun i hi => ?_) (fun i _ j _ h => ?_) fun r hr => ?_
  · exact Lisca.mem_supp.2 ⟨(ρ i).2, (mem_filter.1 hi).2⟩
  · exact ρ.injective (Subtype.ext h)
  · rw [Lisca.mem_supp] at hr
    exact ⟨ρ.symm ⟨r, hr.1⟩, mem_filter.2 ⟨mem_univ _, by simpa [vectors] using hr.2⟩, by simp⟩

/-- A basis vector occurs in the `i`-th and the `j`-th vector only when the column has entries in
these two rows only. -/
theorem support_eq_pair_iff (l i j : Fin n) :
    Published3.Lisca.support (vectors v ρ γ) l = {(i : ℕ) + 1, (j : ℕ) + 1} ↔
      ∀ k, v (ρ k) (γ l) ≠ 0 ↔ k = i ∨ k = j := by
  have hp : ∀ k : Fin n, (k : ℕ) + 1 ∈ ({(i : ℕ) + 1, (j : ℕ) + 1} : Finset ℕ) ↔
      k = i ∨ k = j := fun k => by
    simp [Fin.ext_iff]
  constructor
  · intro h k
    rw [← mem_support_iff ρ γ l k, h, hp]
  · intro h
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
      exact (hp k).2 ((h k).1 (mem_filter.1 hk).2)
    · intro hx
      rcases mem_insert.1 hx with rfl | hx
      · exact (mem_support_iff ρ γ l i).2 ((h i).2 (Or.inl rfl))
      · rw [mem_singleton.1 hx]
        exact (mem_support_iff ρ γ l j).2 ((h j).2 (Or.inr rfl))

/-- **Columns with two entries**: a column has unit entries in two rows and no other entry exactly
when the basis vector occurs in these two vectors only and the column has square two. -/
theorem isPairCol_iff {l i j : Fin n} (hij : i ≠ j) :
    Lisca.IsPairCol v R C (γ l) (ρ i) (ρ j) ↔
      Published3.Lisca.support (vectors v ρ γ) l = {(i : ℕ) + 1, (j : ℕ) + 1} ∧
        Lisca.colSq v R (γ l) = 2 := by
  have hne : (ρ i : ℕ) ≠ ρ j := fun h => hij (ρ.injective (Subtype.ext h))
  rw [support_eq_pair_iff]
  constructor
  · intro hp
    refine ⟨fun k => ⟨fun hk => ?_, ?_⟩, colSq_of_isPairCol hp⟩
    · exact (hp.eq_or_eq (ρ k).2 hk).imp (fun h => ρ.injective (Subtype.ext h))
        fun h => ρ.injective (Subtype.ext h)
    · rintro (rfl | rfl)
      exacts [hp.ne_zero.1, hp.ne_zero.2]
  · rintro ⟨hs, h2⟩
    have h0 : ∀ r ∈ R, r ≠ ρ i → r ≠ ρ j → v r (γ l) = 0 := fun r hr hi hj => by
      by_contra hr0
      have := (hs (ρ.symm ⟨r, hr⟩)).1 (by simpa using hr0)
      rcases this with h | h
      · exact hi (by rw [← h, Equiv.apply_symm_apply])
      · exact hj (by rw [← h, Equiv.apply_symm_apply])
    have hsq : v (ρ i) (γ l) * v (ρ i) (γ l) + v (ρ j) (γ l) * v (ρ j) (γ l) = 2 := by
      rw [← h2, Lisca.colSq, ← sum_pair (f := fun r => v r (γ l) * v r (γ l)) hne]
      refine sum_subset (fun x hx => ?_) fun x hx hx' => ?_
      · rcases mem_insert.1 hx with rfl | hx
        · exact (ρ i).2
        · rw [mem_singleton.1 hx]
          exact (ρ j).2
      · simp only [mem_insert, mem_singleton, not_or] at hx'
        rw [h0 x hx hx'.1 hx'.2, mul_zero]
    have h1 := mul_self_pos.2 ((hs i).2 (Or.inl rfl))
    have h1' := mul_self_pos.2 ((hs j).2 (Or.inr rfl))
    exact ⟨(γ l).2, (ρ i).2, (ρ j).2, hne, by omega, by omega, h0⟩

/-- **The columns with two entries of a single path** with Lisca's invariant `1 - m`, where `m` is
`2` or `3`: the basis vectors that occur in exactly two vectors are `m` in number and have given
places exactly when the columns with two unit entries are `m` in number and have these entries in
the given rows. -/
theorem pairs_eq_iff_isPairCol (h : Lisca.IsConfig v R C)
    (hZ : Lisca.IsStd v R C (List.ofFn fun i => (ρ i : ℕ)))
    (hI : Lisca.configExcess v R C = 1 - m) (hm : m < 4) {i j : Fin m → Fin n}
    (hij : ∀ a, i a ≠ j a)
    (hS : Function.Injective fun a => ({(i a : ℕ) + 1, (j a : ℕ) + 1} : Finset ℕ)) :
    pairs (vectors v ρ γ) =
        univ.val.map (fun a => ({(i a : ℕ) + 1, (j a : ℕ) + 1} : Finset ℕ)) ↔
      ∃ c : Fin m → ℕ, (∀ a, Lisca.IsPairCol v R C (c a) (ρ (i a)) (ρ (j a))) ∧
        ∀ k x y, Lisca.IsPairCol v R C k x y → ∃ a, c a = k := by
  have hI' : -3 < Lisca.configExcess v R C := by omega
  -- at most `m` columns have square two as soon as `m` columns contain them
  have hU : ∀ c : Fin m → ℕ, (∀ k x y, Lisca.IsPairCol v R C k x y → ∃ a, c a = k) →
      (#{k ∈ C | Lisca.colSq v R k = 2} : ℤ) ≤ 1 - Lisca.configExcess v R C := fun c hc => by
    have hsub : {k ∈ C | Lisca.colSq v R k = 2} ⊆ univ.image c := fun k hk => by
      obtain ⟨hkC, hk2⟩ := mem_filter.1 hk
      obtain ⟨x, y, hp⟩ := exists_isPairCol hkC hk2
      obtain ⟨a, rfl⟩ := hc k x y hp
      exact mem_image_of_mem c (mem_univ a)
    have h1 := (card_le_card hsub).trans card_image_le
    rw [card_univ, Fintype.card_fin] at h1
    omega
  rw [pairs_eq_iff _ hS fun a => card_pair fun h => hij a (Fin.ext (Nat.succ_injective h))]
  constructor
  · rintro ⟨e, he, hall⟩
    have hc : ∀ k x y, Lisca.IsPairCol v R C k x y → ∃ a, (γ (e a) : ℕ) = k := fun k x y hp => by
      obtain ⟨a, ha⟩ := hall (γ.symm ⟨k, hp.mem⟩) (by
        rw [card_support, Equiv.apply_symm_apply]
        exact card_supp_of_isPairCol hp)
      exact ⟨a, by rw [ha, Equiv.apply_symm_apply]⟩
    refine ⟨fun a => γ (e a), fun a => (isPairCol_iff ρ γ (hij a)).2 ⟨he a, ?_⟩, hc⟩
    refine colSq_eq_two h hZ hI' (hU _ hc) (γ (e a)).2 ?_
    rw [← card_support, he]
    exact card_pair fun h => hij a (Fin.ext (Nat.succ_injective h))
  · rintro ⟨c, hc, hall⟩
    refine ⟨fun a => γ.symm ⟨c a, (hc a).mem⟩, fun a => ((isPairCol_iff ρ γ (hij a)).1 ?_).1,
      fun l hl => ?_⟩
    · rw [Equiv.apply_symm_apply]
      exact hc a
    · rw [card_support] at hl
      obtain ⟨x, y, hp⟩ := exists_isPairCol (γ l).2
        (colSq_eq_two h hZ hI' (hU c hall) (γ l).2 hl)
      obtain ⟨a, ha⟩ := hall _ x y hp
      exact ⟨a, γ.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext ha)⟩

end Published3.Links.LiscaSubset
