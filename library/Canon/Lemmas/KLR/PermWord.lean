import Canon.Lemmas.KLR.Independence

/-!
# Reduced words of permutations and the basis of `R(ν)`

The spanning set of `Canon.Lemmas.KLR.Spanning` consists of the products of crossings along the
words `(n-r) (n-r+1) ⋯ (n-1) w`, with `w` such a word for `n` strands (`KLRAlgebra.codeWords`).
These words are reduced, and their permutations are exactly the permutations of the first `n`
positions, each once (`KLRAlgebra.invCount_wordPerm_of_mem_codeWords`,
`KLRAlgebra.injOn_wordPerm_codeWords`, `KLRAlgebra.exists_mem_codeWords_wordPerm_eq`). So every
permutation `v` of the `m` strands has one word among them, `KLRAlgebra.permWord v`, and the
products `τ_v x^e 1_i` span `R(ν)` (`KLRAlgebra.span_tauWord_permWord`). With a polynomial
representation as in `Canon.Lemmas.KLR.Independence` they form a basis
(`KLRAlgebra.basisOfPolyRep`).
-/

universe u v

open MvPolynomial

open Garside.Perm (invCount inversions mem_inversions invCount_one)

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k]

section Perm

variable {m : ℕ}

/-- If the value `a` stands to the left of the value `a + 1` in `v`, the pair of their positions
is not an inversion. -/
theorem notMem_inversions_of_lt {a b : Fin m} (hab : b.1 = a.1 + 1) (v : Equiv.Perm (Fin m)) :
    (v.symm a, v.symm b) ∉ inversions v := by
  rw [mem_inversions]
  rintro ⟨-, h1⟩
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Fin.lt_def] at h1
  omega

/-- If the value `a` stands to the left of the value `a + 1` in `v`, exchanging the two values
makes the pair of their positions an inversion and changes no other pair. -/
theorem inversions_swap_mul_of_lt {a b : Fin m} (hab : b.1 = a.1 + 1) (v : Equiv.Perm (Fin m))
    (h : v.symm a < v.symm b) :
    inversions (Equiv.swap a b * v) = insert (v.symm a, v.symm b) (inversions v) := by
  refine Finset.Subset.antisymm (inversions_swap_mul_subset hab v) ?_
  rintro ⟨p, q⟩ hp
  rw [Finset.mem_insert, mem_inversions] at hp
  rw [mem_inversions]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
  rcases hp with hp | ⟨hpq, hlt⟩
  · rw [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    refine ⟨h, ?_⟩
    simp only [Equiv.apply_symm_apply, Fin.lt_def, Fin.ext_iff]
    split_ifs <;> omega
  · refine ⟨hpq, ?_⟩
    have hne : ¬ (v q = a ∧ v p = b) := by
      rintro ⟨h1, h2⟩
      rw [← h1, ← h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
      exact lt_asymm h hpq
    have h1 : (v q).1 < (v p).1 := hlt
    split_ifs with h3 h4 h5 h6 h7 h8 <;>
      simp only [Fin.lt_def, Fin.ext_iff, not_and] at * <;> omega

/-- If the value `a` stands to the left of the value `a + 1` in `v`, exchanging the two values
creates exactly one inversion. -/
theorem invCount_swap_mul_of_lt {a b : Fin m} (hab : b.1 = a.1 + 1) (v : Equiv.Perm (Fin m))
    (h : v.symm a < v.symm b) : invCount (Equiv.swap a b * v) = invCount v + 1 := by
  rw [invCount, inversions_swap_mul_of_lt hab v h,
    Finset.card_insert_of_notMem (notMem_inversions_of_lt hab v), invCount]

/-- The permutation of a concatenation of two words is the product of the permutations of the words.
-/
theorem wordPerm_append (m : ℕ) (l l' : List ℕ) :
    wordPerm m (l ++ l') = wordPerm m l * wordPerm m l' := by
  rw [wordPerm, List.map_append, List.prod_append, wordPerm, wordPerm]

/-- The permutation of a word in the crossings of the first `n` strands fixes the positions from
`n` on. -/
theorem wordPerm_apply_of_le {n : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, a + 1 < n) (p : Fin m)
    (hp : n ≤ p.1) : wordPerm m l p = p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [wordPerm_cons, Equiv.Perm.mul_apply, ih fun b hb => hl b (List.mem_cons_of_mem a hb)]
    have ha := hl a List.mem_cons_self
    unfold adjSwap
    split_ifs with h
    · exact Equiv.swap_apply_of_ne_of_ne (fun h1 => by rw [Fin.ext_iff] at h1; simp at h1; omega)
        (fun h1 => by rw [Fin.ext_iff] at h1; simp at h1; omega)
    · rfl

/-- The permutation of the word `j (j+1) ⋯ (j+r-1)` takes the position `j + r` to `j`. -/
theorem wordPerm_range'_apply {j r : ℕ} (h : j + r < m) :
    wordPerm m (List.range' j r) ⟨j + r, h⟩ = ⟨j, by omega⟩ := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    rw [List.range'_succ, wordPerm_cons, Equiv.Perm.mul_apply]
    have h1 := ih (j := j + 1) (by omega)
    have h2 : (⟨j + (r + 1), h⟩ : Fin m) = ⟨j + 1 + r, by omega⟩ := Fin.ext (by simp; omega)
    rw [h2, h1, adjSwap_of_lt (by omega)]
    exact Equiv.swap_apply_right _ _

/-- Multiplying a permutation of the first `n` positions by the permutation of the word
`j (j+1) ⋯ (n-1)` creates exactly `n - j` inversions. -/
theorem invCount_wordPerm_range'_mul {j r : ℕ} (h : j + r < m) (v : Equiv.Perm (Fin m))
    (hv : ∀ p : Fin m, j + r ≤ p.1 → v p = p) :
    invCount (wordPerm m (List.range' j r) * v) = invCount v + r := by
  have hv' : ∀ p : Fin m, p.1 < j + r → (v.symm p).1 < j + r := by
    intro p hp
    by_contra hcon
    have h1 := hv (v.symm p) (by omega)
    rw [Equiv.apply_symm_apply] at h1
    rw [← h1] at hcon
    exact hcon hp
  have key : ∀ (r j : ℕ) (hjr : j + r < m), (∀ p : Fin m, j + r ≤ p.1 → v p = p) →
      (∀ p : Fin m, p.1 < j + r → (v.symm p).1 < j + r) →
      invCount (wordPerm m (List.range' j r) * v) = invCount v + r ∧
      (wordPerm m (List.range' j r) * v).symm ⟨j, by omega⟩ = ⟨j + r, hjr⟩ ∧
      ∀ a : Fin m, a.1 < j → (wordPerm m (List.range' j r) * v).symm a = v.symm a := by
    intro r
    induction r with
    | zero =>
      intro j hjr hv _
      refine ⟨rfl, ?_, fun a _ => rfl⟩
      change v.symm ⟨j, _⟩ = ⟨j + 0, hjr⟩
      rw [Equiv.symm_apply_eq]
      exact (hv _ (by simp)).symm
    | succ r ih =>
      intro j hjr hv hv'
      obtain ⟨h1, h2, h3⟩ := ih (j + 1) (by omega) (fun p hp => hv p (by omega))
        (fun p hp => by have := hv' p (by omega); omega)
      have hword : wordPerm m (List.range' j (r + 1)) * v =
          Equiv.swap (⟨j, by omega⟩ : Fin m) ⟨j + 1, by omega⟩ *
            (wordPerm m (List.range' (j + 1) r) * v) := by
        rw [List.range'_succ, wordPerm_cons, adjSwap_of_lt (by omega), mul_assoc]
      have h4 : (wordPerm m (List.range' (j + 1) r) * v).symm ⟨j, by omega⟩ <
          (wordPerm m (List.range' (j + 1) r) * v).symm ⟨j + 1, by omega⟩ := by
        rw [h2, h3 ⟨j, by omega⟩ (by simp), Fin.lt_def]
        have h5 : ((Equiv.symm v) (⟨j, by omega⟩ : Fin m)).1 < j + (r + 1) :=
          hv' ⟨j, by omega⟩ (Nat.lt_add_of_pos_right (Nat.succ_pos r))
        change ((Equiv.symm v) (⟨j, by omega⟩ : Fin m)).1 < j + 1 + r
        omega
      refine ⟨?_, ?_, fun a ha => ?_⟩
      · rw [hword, invCount_swap_mul_of_lt rfl _ h4, h1]
        omega
      · rw [hword]
        change (wordPerm m (List.range' (j + 1) r) * v).symm
          ((Equiv.swap (⟨j, by omega⟩ : Fin m) ⟨j + 1, by omega⟩).symm ⟨j, by omega⟩) = _
        rw [Equiv.symm_swap, Equiv.swap_apply_left, h2]
        exact Fin.ext (Nat.add_right_comm j 1 r)
      · rw [hword]
        change (wordPerm m (List.range' (j + 1) r) * v).symm
          ((Equiv.swap (⟨j, by omega⟩ : Fin m) ⟨j + 1, by omega⟩).symm a) = _
        rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne
          (fun h5 => by rw [Fin.ext_iff] at h5; simp at h5; omega)
          (fun h5 => by rw [Fin.ext_iff] at h5; simp at h5; omega)]
        exact h3 a (by omega)
  exact (key r j h hv hv').1

end Perm

section Code

/-- The words of the spanning set for `n` strands: the empty word for `n = 0`, and the words
`(n-r) (n-r+1) ⋯ (n-1) w` with `r ≤ n` and `w` a word for `n` strands, for `n + 1` strands. -/
def codeWords : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (Finset.range (n + 1) ×ˢ codeWords n).image fun p =>
      List.range' (n - p.1) p.1 ++ p.2

/-- The words of the spanning set for `n + 1` strands are exactly the words `(n-r) (n-r+1) ⋯ (n-1)`
with `r ≤ n` followed by a word of the spanning set for `n` strands. -/
theorem mem_codeWords_succ {n : ℕ} {w : List ℕ} :
    w ∈ codeWords (n + 1) ↔
      ∃ r ≤ n, ∃ w' ∈ codeWords n, w = List.range' (n - r) r ++ w' := by
  rw [codeWords, Finset.mem_image]
  constructor
  · rintro ⟨⟨r, w'⟩, hp, rfl⟩
    rw [Finset.mem_product, Finset.mem_range] at hp
    exact ⟨r, Nat.lt_succ_iff.1 hp.1, w', hp.2, rfl⟩
  · rintro ⟨r, hr, w', hw', rfl⟩
    exact ⟨(r, w'), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hr), hw'⟩, rfl⟩

/-- A word for `n` strands uses the crossings of the first `n` strands only. -/
theorem lt_of_mem_codeWords {n : ℕ} {w : List ℕ} (hw : w ∈ codeWords n) :
    ∀ a ∈ w, a + 1 < n := by
  induction n generalizing w with
  | zero =>
    rw [codeWords, Finset.mem_singleton] at hw
    subst hw
    exact fun a ha => absurd ha List.not_mem_nil
  | succ n ih =>
    obtain ⟨r, hr, w', hw', rfl⟩ := mem_codeWords_succ.1 hw
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · have := List.mem_range'_1.1 h
      omega
    · have := ih hw' a h
      omega

variable {m : ℕ}

/-- The words of the spanning set are reduced. -/
theorem invCount_wordPerm_of_mem_codeWords {n : ℕ} (hn : n ≤ m) {w : List ℕ}
    (hw : w ∈ codeWords n) : invCount (wordPerm m w) = w.length := by
  induction n generalizing w with
  | zero =>
    rw [codeWords, Finset.mem_singleton] at hw
    subst hw
    exact invCount_one
  | succ n ih =>
    obtain ⟨r, hr, w', hw', rfl⟩ := mem_codeWords_succ.1 hw
    rw [wordPerm_append, invCount_wordPerm_range'_mul (by omega) _
      fun p hp => wordPerm_apply_of_le (lt_of_mem_codeWords hw') p (by omega),
      ih (by omega) hw', List.length_append, List.length_range', add_comm]

/-- Distinct words of the spanning set have distinct permutations. -/
theorem injOn_wordPerm_codeWords {n : ℕ} (hn : n ≤ m) :
    Set.InjOn (wordPerm m) (codeWords n : Set (List ℕ)) := by
  induction n with
  | zero =>
    intro w₁ h₁ w₂ h₂ _
    rw [Finset.mem_coe, codeWords, Finset.mem_singleton] at h₁ h₂
    rw [h₁, h₂]
  | succ n ih =>
    intro w₁ h₁ w₂ h₂ h
    obtain ⟨r₁, hr₁, w₁', hw₁', rfl⟩ := mem_codeWords_succ.1 (Finset.mem_coe.1 h₁)
    obtain ⟨r₂, hr₂, w₂', hw₂', rfl⟩ := mem_codeWords_succ.1 (Finset.mem_coe.1 h₂)
    have key : ∀ (r : ℕ) (hr : r ≤ n) (w' : List ℕ), w' ∈ codeWords n →
        (wordPerm m (List.range' (n - r) r ++ w') ⟨n, by omega⟩).1 = n - r := by
      intro r hr w' hw'
      rw [wordPerm_append, Equiv.Perm.mul_apply,
        wordPerm_apply_of_le (lt_of_mem_codeWords hw') _ le_rfl]
      have h1 := wordPerm_range'_apply (m := m) (j := n - r) (r := r) (by omega)
      have h2 : (⟨n - r + r, by omega⟩ : Fin m) = ⟨n, by omega⟩ := Fin.ext (by simp; omega)
      rw [h2] at h1
      rw [h1]
    have h3 : r₁ = r₂ := by
      have h4 := key r₁ hr₁ w₁' hw₁'
      have h5 := key r₂ hr₂ w₂' hw₂'
      rw [h] at h4
      omega
    subst h3
    rw [wordPerm_append, wordPerm_append] at h
    rw [ih (by omega) (Finset.mem_coe.2 hw₁') (Finset.mem_coe.2 hw₂') (mul_left_cancel h)]

/-- Every permutation of the first `n` positions is the permutation of a word of the spanning
set for `n` strands. -/
theorem exists_mem_codeWords_wordPerm_eq_of_fix {n : ℕ} (hn : n ≤ m) (u : Equiv.Perm (Fin m))
    (hu : ∀ p : Fin m, n ≤ p.1 → u p = p) : ∃ w ∈ codeWords n, wordPerm m w = u := by
  induction n generalizing u with
  | zero =>
    refine ⟨[], Finset.mem_singleton_self _, ?_⟩
    rw [wordPerm_nil]
    exact Equiv.ext fun p => (hu p (Nat.zero_le _)).symm
  | succ n ih =>
    have ht : (u ⟨n, by omega⟩).1 ≤ n := by
      by_contra hcon
      have h1 := hu (u ⟨n, by omega⟩) (by omega)
      have h2 := congrArg Fin.val (u.injective h1)
      simp only at h2
      omega
    set t := (u ⟨n, by omega⟩).1 with htdef
    have hc := wordPerm_range'_apply (m := m) (j := t) (r := n - t) (by omega)
    have h2 : (⟨t + (n - t), by omega⟩ : Fin m) = ⟨n, by omega⟩ := Fin.ext (by simp; omega)
    rw [h2] at hc
    have hv : ∀ p : Fin m, n ≤ p.1 →
        ((wordPerm m (List.range' t (n - t)))⁻¹ * u) p = p := by
      intro p hp
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
      by_cases hpn : p.1 = n
      · have h3 : p = ⟨n, by omega⟩ := Fin.ext hpn
        rw [h3, hc]
      · rw [hu p (by omega), wordPerm_apply_of_le (n := n + 1) (fun a ha => by
          have := List.mem_range'_1.1 ha
          omega) p (by omega)]
    obtain ⟨w', hw', hw'eq⟩ := ih (by omega) _ hv
    refine ⟨List.range' t (n - t) ++ w', mem_codeWords_succ.2
      ⟨n - t, Nat.sub_le _ _, w', hw', by rw [Nat.sub_sub_self ht]⟩, ?_⟩
    rw [wordPerm_append, hw'eq, mul_inv_cancel_left]

/-- Every permutation of `m` positions is the permutation of a word of the spanning set for `m`
strands. -/
theorem exists_mem_codeWords_wordPerm_eq (u : Equiv.Perm (Fin m)) :
    ∃ w ∈ codeWords m, wordPerm m w = u :=
  exists_mem_codeWords_wordPerm_eq_of_fix le_rfl u fun p hp => absurd p.2 (not_lt.2 hp)

/-- The reduced word of a permutation `v` of `m` positions among the words of the spanning set:
`τ_v` is the product of the crossings along it. -/
noncomputable def permWord (v : Equiv.Perm (Fin m)) : List ℕ :=
  Classical.choose (exists_mem_codeWords_wordPerm_eq v)

/-- The word of a permutation of `m` positions is a word of the spanning set for `m` strands. -/
theorem permWord_mem_codeWords (v : Equiv.Perm (Fin m)) : permWord v ∈ codeWords m :=
  (Classical.choose_spec (exists_mem_codeWords_wordPerm_eq v)).1

/-- The permutation of the word of a permutation `v` is `v`. -/
@[simp]
theorem wordPerm_permWord (v : Equiv.Perm (Fin m)) : wordPerm m (permWord v) = v :=
  (Classical.choose_spec (exists_mem_codeWords_wordPerm_eq v)).2

/-- The word of a permutation has as many letters as the permutation has inversions. -/
theorem length_permWord (v : Equiv.Perm (Fin m)) : (permWord v).length = invCount v := by
  rw [← invCount_wordPerm_of_mem_codeWords le_rfl (permWord_mem_codeWords v), wordPerm_permWord]

/-- Every letter `a` of the word of a permutation of `m` positions satisfies `a + 1 < m`. -/
theorem lt_of_mem_permWord (v : Equiv.Perm (Fin m)) : ∀ a ∈ permWord v, a + 1 < m :=
  lt_of_mem_codeWords (permWord_mem_codeWords v)

/-- The word of the permutation of a word of the spanning set is that word. -/
theorem permWord_wordPerm {w : List ℕ} (hw : w ∈ codeWords m) : permWord (wordPerm m w) = w :=
  injOn_wordPerm_codeWords le_rfl (Finset.mem_coe.2 (permWord_mem_codeWords _))
    (Finset.mem_coe.2 hw) (wordPerm_permWord _)

end Code

section Basis

variable (Q : I → I → MvPolynomial (Fin 2) k) {ν : Multiset I}

/-- The product of crossings along a concatenation of two words is the product of the products along
the words. -/
theorem tauWord_append (l l' : List ℕ) :
    tauWord Q (ν := ν) (l ++ l') = tauWord Q l * tauWord Q l' := by
  rw [tauWord, List.map_append, List.prod_append, tauWord, tauWord]

/-- The product `τ_j τ_{j+1} ⋯ τ_{j+r-1}` is the product along the word `j (j+1) ⋯ (j+r-1)`. -/
theorem chain_eq_tauWord (j r : ℕ) : chain Q ν j r = tauWord Q (List.range' j r) := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih => rw [chain_succ, ih, List.range'_succ, tauWord_cons]

/-- The finite set of products of crossings of `Canon.Lemmas.KLR.Spanning` consists of the
products along the words `codeWords n`. -/
theorem crossWords_eq_image_codeWords (n : ℕ) :
    crossWords Q ν n = (fun w => tauWord Q w) '' (codeWords n : Set (List ℕ)) := by
  induction n with
  | zero =>
    rw [crossWords, codeWords, Finset.coe_singleton, Set.image_singleton, tauWord_nil]
  | succ n ih =>
    rw [crossWords, ih]
    ext x
    constructor
    · rintro ⟨⟨r, y⟩, ⟨hr, w', hw', rfl⟩, rfl⟩
      exact ⟨List.range' (n - r) r ++ w', Finset.mem_coe.2 (mem_codeWords_succ.2
        ⟨r, hr, w', Finset.mem_coe.1 hw', rfl⟩), by
        change tauWord Q (List.range' (n - r) r ++ w') = chain Q ν (n - r) r * tauWord Q w'
        rw [tauWord_append, chain_eq_tauWord]⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨r, hr, w', hw', rfl⟩ := mem_codeWords_succ.1 (Finset.mem_coe.1 hw)
      exact ⟨(r, tauWord Q w'), ⟨hr, w', Finset.mem_coe.2 hw', rfl⟩, by
        change chain Q ν (n - r) r * tauWord Q w' = tauWord Q (List.range' (n - r) r ++ w')
        rw [tauWord_append, chain_eq_tauWord]⟩

/-- Multiplying a monomial in the dots by `x_b` raises the exponent of `x_b` by one. -/
theorem dotSum_mul_dotMonomial (b : Fin (Multiset.card ν)) (e : Fin (Multiset.card ν) →₀ ℕ) :
    dotSum Q b * dotMonomial Q e = dotMonomial Q (e + Finsupp.single b 1) := by
  have key : ∀ L : List (Fin (Multiset.card ν)), L.Nodup → b ∈ L →
      dotSum Q b * (L.map fun c => dotSum Q c ^ e c).prod =
        (L.map fun c => dotSum Q c ^
          (e + Finsupp.single b 1 : Fin (Multiset.card ν) →₀ ℕ) c).prod := by
    intro L
    induction L with
    | nil => exact fun _ h => absurd h List.not_mem_nil
    | cons c L ih =>
      intro hnd hb
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      by_cases hcb : c = b
      · subst hcb
        rw [← mul_assoc, ← pow_succ', Finsupp.add_apply, Finsupp.single_eq_same]
        congr 2
        refine List.map_congr_left fun d hd => ?_
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (fun h : d = c => hnd.1 (h ▸ hd)),
          add_zero]
      · rw [← mul_assoc, ((Commute.pow_right (show Commute (dotSum Q b) (dotSum Q c) from
          dotSum_comm Q b c) _).eq), mul_assoc,
          ih hnd.2 ((List.mem_cons.1 hb).resolve_left fun h => hcb h.symm), Finsupp.add_apply,
          Finsupp.single_eq_of_ne hcb, add_zero]
  exact key _ (List.nodup_finRange _) (List.mem_finRange b)

/-- A product of dots is a monomial in the dots. -/
theorem exists_dotMonomial_eq (l : List (Fin (Multiset.card ν))) :
    ∃ e : Fin (Multiset.card ν) →₀ ℕ, (l.map (dotSum Q)).prod = dotMonomial Q e := by
  induction l with
  | nil =>
    refine ⟨0, ?_⟩
    rw [List.map_nil, List.prod_nil, dotMonomial]
    exact (List.prod_eq_one fun x hx => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      rw [Finsupp.zero_apply, pow_zero]).symm
  | cons b l ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨e + Finsupp.single b 1, by
      rw [List.map_cons, List.prod_cons, he, dotSum_mul_dotMonomial]⟩

/-- The products `τ_v x^e 1_i`, for the permutations `v` of the strands, the exponents `e` and
the sequences `i`, span `R(ν)`. -/
theorem span_tauWord_permWord :
    Submodule.span k (Set.range fun p :
        Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν =>
      tauWord Q (permWord p.1) * dotMonomial Q p.2.1 * idem Q p.2.2) = ⊤ := by
  rw [eq_top_iff, ← span_crossWords_mul_dotWord Q]
  refine Submodule.span_mono ?_
  rintro _ ⟨w, hw, l, i, rfl⟩
  rw [crossWords_eq_image_codeWords] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  obtain ⟨e, he⟩ := exists_dotMonomial_eq Q l
  refine ⟨(wordPerm _ w', e, i), ?_⟩
  change tauWord Q (permWord (wordPerm _ w')) * dotMonomial Q e * idem Q i = _
  rw [permWord_wordPerm (Finset.mem_coe.1 hw'), he, mul_assoc]

variable (ρ : KLRAlgebra Q ν →ₐ[k]
  Module.End k (Seq ν → MvPolynomial (Fin (Multiset.card ν)) k))

/-- **The basis theorem**, from a polynomial representation: if `R(ν)` has a representation
`ρ` on `⨁_i k[x_0, …, x_{m-1}]` in which `1_i` is the projection to the summand `i`, `x_b` is
the multiplication by `x_b`, and `τ_{a,i}` takes `f` in the summand `i` to
`(α s_a(f) + β f) / (x_a - x_{a+1})` in the summand `s_a i`, with `α ≠ 0` and with `β = 0`
unless `s_a i = i`, then the products `τ_v x^e 1_i`, for the permutations `v` of the strands,
the exponents `e` and the sequences `i`, form a basis of `R(ν)`. -/
noncomputable def basisOfPolyRep [IsDomain k]
    (hidem : ∀ (i : Seq ν) F, ρ (idem Q i) F i = F i)
    (hidem' : ∀ (i : Seq ν) F j, j ≠ i → ρ (idem Q i) F j = 0)
    (hdot : ∀ (b : Fin (Multiset.card ν)) F j, ρ (dotSum Q b) F j = X b * F j)
    (hcross : ∀ (a : Fin (Multiset.card ν - 1)) (i : Seq ν),
      ∃ α β : MvPolynomial (Fin (Multiset.card ν)) k, α ≠ 0 ∧ (i.swap a ≠ i → β = 0) ∧ ∀ F,
        (X (lo a) - X (hi a)) * ρ (cross Q a i) F (i.swap a) =
          α * rename (Equiv.swap (lo a) (hi a)) (F i) + β * F i) :
    Module.Basis (Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν) k
      (KLRAlgebra Q ν) :=
  Module.Basis.mk (linearIndependent_tauWord_mul_dotMonomial_mul_idem Q ρ hidem hidem' hdot hcross
    permWord lt_of_mem_permWord (fun v => by rw [wordPerm_permWord, length_permWord])
    fun v w h => by simpa only [wordPerm_permWord] using h) (span_tauWord_permWord Q).ge

/-- The basis of `R(ν)` from a polynomial representation takes `(v, e, i)` to the product of `τ_v`,
along the word of `v`, with `x^e` and `1_i`. -/
@[simp]
theorem basisOfPolyRep_apply [IsDomain k]
    (hidem : ∀ (i : Seq ν) F, ρ (idem Q i) F i = F i)
    (hidem' : ∀ (i : Seq ν) F j, j ≠ i → ρ (idem Q i) F j = 0)
    (hdot : ∀ (b : Fin (Multiset.card ν)) F j, ρ (dotSum Q b) F j = X b * F j)
    (hcross : ∀ (a : Fin (Multiset.card ν - 1)) (i : Seq ν),
      ∃ α β : MvPolynomial (Fin (Multiset.card ν)) k, α ≠ 0 ∧ (i.swap a ≠ i → β = 0) ∧ ∀ F,
        (X (lo a) - X (hi a)) * ρ (cross Q a i) F (i.swap a) =
          α * rename (Equiv.swap (lo a) (hi a)) (F i) + β * F i)
    (p : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν) :
    basisOfPolyRep Q ρ hidem hidem' hdot hcross p =
      tauWord Q (permWord p.1) * dotMonomial Q p.2.1 * idem Q p.2.2 :=
  Module.Basis.mk_apply _ _ p

end Basis

end KLRAlgebra
