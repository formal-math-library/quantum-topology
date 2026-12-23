/-
Unitriangular families with the same Gram matrices.
-/
import Mathlib.RingTheory.LaurentSeries

/-!
# Unitriangular families with the same Gram matrices

Two finite almost orthonormal families over the Laurent series, whose members are numbered by
elements of an ordered set, and for every `s` in that set a combination of each family in which only
members with numbers `≥ s` occur. If the combinations of the first family are symmetric under
`q ↦ q⁻¹` and all pairings of the combinations agree, the families are the same.

The two families are written over the ordered set itself, with zero rows and columns at the elements
that number no member, and compared from the largest element downwards.

* `FurtherTheorems.CanonicalBasis.exists_equiv_of_gram`.
-/

namespace FurtherTheorems.CanonicalBasis

/-- A product of series that begin at `m` and `n` begins at `m + n`. -/
theorem coeff_mul_eq_zero_of_lt {f g : LaurentSeries ℝ} {m n k : ℤ} (hf : ∀ i < m, f.coeff i = 0)
    (hg : ∀ i < n, g.coeff i = 0) (hk : k < m + n) : (f * g).coeff k = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij h => ?_
  have h2 := (Finset.mem_antidiagonal.1 h).2.2
  rcases lt_or_ge ij.1 m with h1 | h1
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

/-- If a matrix is `1` modulo `q`, a row whose product with it has only positive exponents has only
positive exponents. -/
theorem coeff_eq_zero_of_sum {S : Type*} [Fintype S] [DecidableEq S] {p : S → Prop}
    {D : S → LaurentSeries ℝ} {M : S → S → LaurentSeries ℝ} (hD : ∀ r, ¬p r → D r = 0)
    (hM : ∀ r r', p r → p r' → ∀ n < 1, (M r r').coeff n =
      (if r = r' then 1 else 0 : LaurentSeries ℝ).coeff n)
    (h : ∀ r', p r' → ∀ n < 1, (∑ r, D r * M r r').coeff n = 0) (r : S) :
    ∀ n < 1, (D r).coeff n = 0 := by
  obtain ⟨m, hm⟩ := (Set.finite_range fun r => (D r).order).bddBelow
  have key : ∀ k : ℕ, ∀ r, ∀ n < m + k, n < 1 → (D r).coeff n = 0 := by
    intro k
    induction k with
    | zero =>
      exact fun r n hn _ => HahnSeries.coeff_eq_zero_of_lt_order
        (hn.trans_le (by simpa using hm (Set.mem_range_self r)))
    | succ k ih =>
      intro r' n hn hn1
      by_cases hp : p r'
      · rcases lt_or_ge n (m + k) with h1 | h1
        · exact ih r' n h1 hn1
        · have e : ∑ r, D r * M r r' = D r' + ∑ r, D r * (M r r' - if r = r' then 1 else 0) := by
            simp [mul_sub, Finset.sum_sub_distrib]
          have h2 := h r' hp n hn1
          rw [e, HahnSeries.coeff_add, HahnSeries.coeff_sum] at h2
          rw [← h2, left_eq_add]
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hr : p r
          · exact coeff_mul_eq_zero_of_lt (m := m + k) (n := 1)
              (fun i hi => ih r i hi (by omega))
              (fun i hi => by rw [HahnSeries.coeff_sub, hM r r' hr hp i hi, sub_self])
              (by push_cast at hn; omega)
          · rw [hD r hr, zero_mul, HahnSeries.coeff_zero]
      · rw [hD r' hp, HahnSeries.coeff_zero]
  exact fun n hn => key (n - m + 1).toNat r n (by omega) hn

section Step

variable {S : Type*} [Fintype S] [LinearOrder S] {s : S} {p q : S → Prop}
  {x y : S → LaurentSeries ℝ} {C M N : S → S → LaurentSeries ℝ}

/-- If two rows have the same pairings with the combinations numbered by the elements above `s`,
they have the same pairings with the members numbered by these. -/
theorem sum_eq_of_pairing (hpq : ∀ r > s, p r ↔ q r) (hC : ∀ s' r, C s' r ≠ 0 → p r ∧ s' ≤ r)
    (hC1 : ∀ r, p r → C r r = 1) (hM : ∀ r r', M r r' ≠ 0 → p r ∧ p r')
    (hN : ∀ r r', N r r' ≠ 0 → q r ∧ q r')
    (h : ∀ s' > s, ∑ r, ∑ r', x r * M r r' * C s' r' = ∑ r, ∑ r', y r * N r r' * C s' r') :
    ∀ r' > s, ∑ r, x r * M r r' = ∑ r, y r * N r r' := by
  intro r'
  induction r' using WellFoundedGT.induction with
  | ind r' ih =>
    intro hr'
    by_cases hp : p r'
    · have h1 := h r' hr'
      rw [Finset.sum_comm, Finset.sum_comm (f := fun r r'' => y r * N r r'' * C r' r''),
        ← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single r'] at h1
      · simpa [← Finset.sum_mul, hC1 r' hp, sub_eq_zero] using h1
      · intro r _ hr
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← sub_mul]
        by_cases h2 : C r' r = 0
        · rw [h2, mul_zero]
        · have h3 := lt_of_le_of_ne (hC r' r h2).2 hr.symm
          rw [ih r h3 (hr'.trans h3), sub_self, zero_mul]
      · exact fun h2 => absurd (Finset.mem_univ r') h2
    · have h1 : ∀ r, M r r' = 0 := fun r => by_contra fun h2 => hp (hM r r' h2).2
      have h2 : ∀ r, N r r' = 0 := fun r =>
        by_contra fun h3 => hp ((hpq r' hr').2 (hN r r' h3).2)
      simp [h1, h2]

/-- Two rows that begin at `s` and have the same pairings with the members numbered by the elements
above `s` differ there by the pairings of their difference. -/
theorem sub_eq_sum_of_sum_eq (hMN : ∀ r > s, ∀ r' > s, M r r' = N r r')
    (hM : ∀ r r', M r r' ≠ 0 → p r ∧ p r') (hN : ∀ r r', N r r' ≠ 0 → q r ∧ q r')
    (hx : ∀ r, x r ≠ 0 → p r ∧ s ≤ r) (hy : ∀ r, y r ≠ 0 → q r ∧ s ≤ r) (hx1 : p s → x s = 1)
    (hy1 : q s → y s = 1) {r' : S} (hr' : s < r')
    (h : ∑ r, x r * M r r' = ∑ r, y r * N r r') :
    N s r' - M s r' = ∑ r, (if s < r then x r - y r else 0) * M r r' := by
  have hxs : x s * M s r' = M s r' := by
    by_cases h1 : M s r' = 0
    · rw [h1, mul_zero]
    · rw [hx1 (hM _ _ h1).1, one_mul]
  have hys : y s * N s r' = N s r' := by
    by_cases h1 : N s r' = 0
    · rw [h1, mul_zero]
    · rw [hy1 (hN _ _ h1).1, one_mul]
  have h2 : ∀ r, (if s < r then x r - y r else 0) * M r r' =
      x r * M r r' - y r * N r r' + if r = s then N s r' - M s r' else 0 := by
    intro r
    rcases lt_trichotomy s r with hr | rfl | hr
    · rw [if_pos hr, if_neg hr.ne', hMN r hr r' hr', sub_mul, add_zero]
    · rw [if_neg (lt_irrefl _), if_pos rfl, hxs, hys]
      ring
    · have h3 : x r = 0 := by_contra fun h4 => absurd (hx r h4).2 hr.not_ge
      have h5 : y r = 0 := by_contra fun h4 => absurd (hy r h4).2 hr.not_ge
      rw [if_neg hr.not_gt, if_neg hr.ne, h3, h5]
      ring
  rw [Finset.sum_congr rfl fun r _ => h2 r, Finset.sum_add_distrib, Finset.sum_sub_distrib, h,
    sub_self, zero_add, Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ s)]

/-- Such rows agree in the exponents up to zero. -/
theorem coeff_eq_of_sum_eq (hpq : ∀ r > s, p r ↔ q r) (hMN : ∀ r > s, ∀ r' > s, M r r' = N r r')
    (hM : ∀ r r', M r r' ≠ 0 → p r ∧ p r') (hN : ∀ r r', N r r' ≠ 0 → q r ∧ q r')
    (hM0 : ∀ r r', p r → p r' → ∀ n < 1, (M r r').coeff n =
      (if r = r' then 1 else 0 : LaurentSeries ℝ).coeff n)
    (hN0 : ∀ r r', q r → q r' → ∀ n < 1, (N r r').coeff n =
      (if r = r' then 1 else 0 : LaurentSeries ℝ).coeff n)
    (hx : ∀ r, x r ≠ 0 → p r ∧ s ≤ r) (hy : ∀ r, y r ≠ 0 → q r ∧ s ≤ r) (hx1 : p s → x s = 1)
    (hy1 : q s → y s = 1) (h : ∀ r' > s, ∑ r, x r * M r r' = ∑ r, y r * N r r') {r : S}
    (hr : s < r) {n : ℤ} (hn : n < 1) : (x r).coeff n = (y r).coeff n := by
  have hoff : ∀ r' > s, ∀ n < 1, (N s r' - M s r').coeff n = 0 := by
    intro r' hr' n hn
    have h1 : (M s r').coeff n = 0 := by
      by_cases h1 : M s r' = 0
      · rw [h1, HahnSeries.coeff_zero]
      · rw [hM0 _ _ (hM _ _ h1).1 (hM _ _ h1).2 n hn, if_neg hr'.ne, HahnSeries.coeff_zero]
    have h2 : (N s r').coeff n = 0 := by
      by_cases h1 : N s r' = 0
      · rw [h1, HahnSeries.coeff_zero]
      · rw [hN0 _ _ (hN _ _ h1).1 (hN _ _ h1).2 n hn, if_neg hr'.ne, HahnSeries.coeff_zero]
    rw [HahnSeries.coeff_sub, h1, h2, sub_zero]
  have h1 := coeff_eq_zero_of_sum (p := fun r => p r ∧ s < r)
    (D := fun r => if s < r then x r - y r else 0) (M := M)
    (fun r hr => by
      by_cases h2 : s < r
      · have h3 : ¬p r := fun h4 => hr ⟨h4, h2⟩
        have h4 : x r = 0 := by_contra fun h5 => h3 (hx r h5).1
        have h6 : y r = 0 := by_contra fun h5 => h3 ((hpq r h2).2 (hy r h5).1)
        rw [if_pos h2, h4, h6, sub_zero]
      · exact if_neg h2)
    (fun r r' hr hr' => hM0 r r' hr.1 hr'.1)
    (fun r' hr' n hn => by
      rw [← sub_eq_sum_of_sum_eq hMN hM hN hx hy hx1 hy1 hr'.2 (h r' hr'.2)]
      exact hoff r' hr'.2 n hn) r n hn
  rwa [if_pos hr, HahnSeries.coeff_sub, sub_eq_zero] at h1

end Step

/-- **The case of two families written over one ordered set**, with zero rows and columns at the
elements that number no member. -/
theorem eq_of_gram {S : Type*} [Fintype S] [LinearOrder S] {p q : S → Prop}
    {C T T' M N : S → S → LaurentSeries ℝ} (hC : ∀ s r, C s r ≠ 0 → p r ∧ s ≤ r)
    (hT : ∀ s r, T s r ≠ 0 → q r ∧ s ≤ r) (hC1 : ∀ r, p r → C r r = 1)
    (hT1 : ∀ r, q r → T r r = 1) (hbar : ∀ s r n, (C s r).coeff (-n) = (C s r).coeff n)
    (hT' : ∀ s r n, (T' s r).coeff n = (T s r).coeff (-n))
    (hM : ∀ r r', M r r' ≠ 0 → p r ∧ p r') (hN : ∀ r r', N r r' ≠ 0 → q r ∧ q r')
    (hM0 : ∀ r r', p r → p r' → ∀ n < 1, (M r r').coeff n =
      (if r = r' then 1 else 0 : LaurentSeries ℝ).coeff n)
    (hN0 : ∀ r r', q r → q r' → ∀ n < 1, (N r r').coeff n =
      (if r = r' then 1 else 0 : LaurentSeries ℝ).coeff n)
    (h : ∀ s s', ∑ r, ∑ r', C s r * M r r' * C s' r' = ∑ r, ∑ r', T' s r * N r r' * T s' r')
    (s : S) : (∀ r, C s r = T s r) ∧ (p s ↔ q s) ∧ ∀ r, s ≤ r → M s r = N s r ∧ M r s = N r s := by
  induction s using WellFoundedGT.induction with
  | ind s ih =>
    have hpq : ∀ r > s, p r ↔ q r := fun r hr => (ih r hr).2.1
    have hMN : ∀ r > s, ∀ r' > s, M r r' = N r r' := fun r hr r' hr' => by
      rcases le_total r r' with h1 | h1
      exacts [((ih r hr).2.2 r' h1).1, ((ih r' hr').2.2 r h1).2]
    have hTC : ∀ s' > s, ∀ r, T' s' r = C s' r := fun s' hs' r => by
      ext n
      rw [hT', ← (ih s' hs').1, hbar]
    have hT'0 : ∀ r, T' s r ≠ 0 → q r ∧ s ≤ r := fun r h1 => hT s r fun h2 => h1 <| by
      ext n
      rw [hT', h2, HahnSeries.coeff_zero, HahnSeries.coeff_zero]
    have hT'1 : q s → T' s s = 1 := fun h1 => by
      ext n
      rw [hT', hT1 s h1]
      simp [HahnSeries.coeff_one]
    -- the pairings with the members numbered by the elements above `s`, from both sides
    have h1 : ∀ r' > s, ∑ r, C s r * M r r' = ∑ r, T' s r * N r r' :=
      sum_eq_of_pairing hpq hC hC1 hM hN fun s' hs' => by
        have h3 := h s s'
        simp only [← (ih s' hs').1] at h3
        exact h3
    have h2 : ∀ r' > s, ∑ r, C s r * M r' r = ∑ r, T s r * N r' r :=
      sum_eq_of_pairing (M := fun r r' => M r' r) (N := fun r r' => N r' r) hpq hC hC1
        (fun r r' h3 => (hM _ _ h3).symm) (fun r r' h3 => (hN _ _ h3).symm) fun s' hs' => by
        have h3 := h s' s
        simp only [hTC s' hs'] at h3
        rw [Finset.sum_comm, Finset.sum_comm (f := fun r r' => T s r * N r' r * C s' r')]
        simpa only [mul_comm, mul_left_comm] using h3
    have h3 : ∀ r > s, C s r = T s r := fun r hr => by
      ext n
      rcases lt_or_ge n 1 with hn | hn
      · exact coeff_eq_of_sum_eq (M := fun r r' => M r' r) (N := fun r r' => N r' r) hpq
          (fun r hr r' hr' => hMN r' hr' r hr) (fun r r' h3 => (hM _ _ h3).symm)
          (fun r r' h3 => (hN _ _ h3).symm)
          (fun r r' h3 h4 n hn => by rw [hM0 r' r h4 h3 n hn]; simp only [eq_comm])
          (fun r r' h3 h4 n hn => by rw [hN0 r' r h4 h3 n hn]; simp only [eq_comm])
          (hC s) (hT s) (hC1 s) (hT1 s) h2 hr hn
      · rw [← hbar, coeff_eq_of_sum_eq hpq hMN hM hN hM0 hN0 (hC s) hT'0 (hC1 s) hT'1 h1 hr
          (n := -n) (by omega), hT', neg_neg]
    have h4 : ∀ r > s, C s r = T' s r := fun r hr => by
      ext n
      rw [hT', ← h3 r hr, hbar]
    have h5 : ∀ r > s, M s r = N s r := fun r hr => by
      have h6 := sub_eq_sum_of_sum_eq hMN hM hN (hC s) hT'0 (hC1 s) hT'1 hr (h1 r hr)
      rw [Finset.sum_eq_zero fun r _ => by
        split_ifs with h7
        · rw [h4 r h7, sub_self, zero_mul]
        · exact zero_mul _, sub_eq_zero] at h6
      exact h6.symm
    have h6 : ∀ r > s, M r s = N r s := fun r hr => by
      have h6 := sub_eq_sum_of_sum_eq (M := fun r r' => M r' r) (N := fun r r' => N r' r)
        (fun r hr r' hr' => hMN r' hr' r hr) (fun r r' h3 => (hM _ _ h3).symm)
        (fun r r' h3 => (hN _ _ h3).symm) (hC s) (hT s) (hC1 s) (hT1 s) hr (h2 r hr)
      rw [Finset.sum_eq_zero fun r _ => by
        split_ifs with h7
        · rw [h3 r h7, sub_self, zero_mul]
        · exact zero_mul _, sub_eq_zero] at h6
      exact h6.symm
    -- the new entry, from the pairing of `C s` with itself
    have h7 : M s s = N s s := by
      have h8 : ∀ x : S × S, x ≠ (s, s) →
          C s x.1 * M x.1 x.2 * C s x.2 - T' s x.1 * N x.1 x.2 * T s x.2 = 0 := by
        rintro ⟨r, r'⟩ hr
        rw [sub_eq_zero]
        dsimp only
        rcases lt_or_ge r s with h8 | h8
        · rw [by_contra fun h9 => h8.not_ge (hC s r h9).2,
            by_contra fun h9 => h8.not_ge (hT'0 r h9).2, zero_mul, zero_mul, zero_mul, zero_mul]
        rcases lt_or_ge r' s with h9 | h9
        · rw [by_contra fun h10 => h9.not_ge (hC s r' h10).2,
            by_contra fun h10 => h9.not_ge (hT s r' h10).2, mul_zero, mul_zero]
        have h10 : M r r' = N r r' := by
          rcases h8.eq_or_lt with rfl | h8
          · exact h5 r' (h9.lt_of_ne fun h10 => hr (by rw [h10]))
          · rcases h9.eq_or_lt with rfl | h9
            exacts [h6 r h8, hMN r h8 r' h9]
        by_cases h11 : M r r' = 0
        · rw [← h10, h11, mul_zero, mul_zero, zero_mul, zero_mul]
        have h12 := hM r r' h11
        have h13 := hN r r' (h10 ▸ h11)
        have h14 : C s r = T' s r := by
          rcases h8.eq_or_lt with rfl | h8
          exacts [(hC1 _ h12.1).trans (hT'1 h13.1).symm, h4 r h8]
        have h15 : C s r' = T s r' := by
          rcases h9.eq_or_lt with rfl | h9
          exacts [(hC1 _ h12.2).trans (hT1 _ h13.2).symm, h3 r' h9]
        rw [h10, h14, h15]
      have h9 := h s s
      rw [← Fintype.sum_prod_type' (f := fun r r' => C s r * M r r' * C s r'),
        ← Fintype.sum_prod_type' (f := fun r r' => T' s r * N r r' * T s r'), ← sub_eq_zero,
        ← Finset.sum_sub_distrib, Fintype.sum_eq_single (s, s) h8, sub_eq_zero] at h9
      have h10 : C s s * M s s * C s s = M s s := by
        by_cases h11 : M s s = 0
        · rw [h11, mul_zero, zero_mul]
        · rw [hC1 s (hM s s h11).1, one_mul, mul_one]
      have h11 : T' s s * N s s * T s s = N s s := by
        by_cases h11 : N s s = 0
        · rw [h11, mul_zero, zero_mul]
        · rw [hT1 s (hN s s h11).1, hT'1 (hN s s h11).1, one_mul, mul_one]
      rw [← h10, ← h11, h9]
    have h8 : p s ↔ q s := by
      constructor <;> intro h8 <;> by_contra h9
      · have h10 : N s s = 0 := by_contra fun h11 => h9 (hN s s h11).1
        simpa [h7, h10] using hM0 s s h8 h8 0 one_pos
      · have h10 : M s s = 0 := by_contra fun h11 => h9 (hM s s h11).1
        simpa [← h7, h10] using hN0 s s h8 h8 0 one_pos
    refine ⟨fun r => ?_, h8, fun r hr => ?_⟩
    · rcases lt_trichotomy s r with hr | rfl | hr
      · exact h3 r hr
      · by_cases h9 : p s
        · rw [hC1 s h9, hT1 s (h8.1 h9)]
        · rw [by_contra fun h10 => h9 (hC s s h10).1, by_contra fun h10 => h9 (h8.2 (hT s s h10).1)]
      · rw [by_contra fun h9 => hr.not_ge (hC s r h9).2,
          by_contra fun h9 => hr.not_ge (hT s r h9).2]
    · rcases hr.eq_or_lt with rfl | hr
      exacts [⟨h7, h7⟩, ⟨h5 r hr, h6 r hr⟩]

section Extend

variable {A S : Type*} {a : A → S} (ha : Function.Injective a)

include ha

/-- A matrix written over the ordered set. -/
theorem extend_extend_apply (M : A → A → LaurentSeries ℝ) (i i' : A) :
    Function.extend a (fun i => Function.extend a (M i) 0 (a i')) 0 (a i) = M i i' := by
  rw [ha.extend_apply, ha.extend_apply]

/-- Its zero rows and columns. -/
theorem mem_range_of_extend_extend_ne_zero (M : A → A → LaurentSeries ℝ) {r r' : S}
    (h : Function.extend a (fun i => Function.extend a (M i) 0 r') 0 r ≠ 0) :
    r ∈ Set.range a ∧ r' ∈ Set.range a := by
  have h1 : r ∈ Set.range a := by_contra fun h1 => h (Function.extend_apply' _ _ _ h1)
  obtain ⟨i, rfl⟩ := h1
  refine ⟨Set.mem_range_self i, by_contra fun h2 => h ?_⟩
  rw [ha.extend_apply]
  exact Function.extend_apply' _ _ _ h2

/-- A combination written over the ordered set. -/
theorem mem_range_and_le_of_extend_ne_zero [LE S] {x : S → A → LaurentSeries ℝ}
    (hx : ∀ s i, x s i ≠ 0 → s ≤ a i) (s r : S) (h : Function.extend a (x s) 0 r ≠ 0) :
    r ∈ Set.range a ∧ s ≤ r := by
  have h1 : r ∈ Set.range a := by_contra fun h1 => h (Function.extend_apply' _ _ _ h1)
  obtain ⟨i, rfl⟩ := h1
  exact ⟨Set.mem_range_self i, hx s i (by rwa [ha.extend_apply] at h)⟩

/-- A matrix that is `1` modulo `q`, written over the ordered set. -/
theorem coeff_extend_extend [DecidableEq A] [DecidableEq S] {M : A → A → LaurentSeries ℝ}
    (hM : ∀ i i', (∀ n < 0, (M i i').coeff n = 0) ∧ (M i i').coeff 0 = if i = i' then 1 else 0)
    (r r' : S) (hr : r ∈ Set.range a) (hr' : r' ∈ Set.range a) (n : ℤ) (hn : n < 1) :
    (Function.extend a (fun i => Function.extend a (M i) 0 r') 0 r).coeff n =
      (if r = r' then 1 else 0 : LaurentSeries ℝ).coeff n := by
  obtain ⟨i, rfl⟩ := hr
  obtain ⟨i', rfl⟩ := hr'
  rw [extend_extend_apply ha]
  rcases (show n ≤ 0 by omega).lt_or_eq with h | rfl
  · rw [(hM i i').1 n h]
    split_ifs <;> simp [HahnSeries.coeff_one, h.ne]
  · rw [(hM i i').2]
    by_cases h : i = i' <;> simp [h, ha.eq_iff]

/-- Pairings written over the ordered set. -/
theorem sum_extend [Fintype A] [Fintype S] (x y : A → LaurentSeries ℝ)
    (M : A → A → LaurentSeries ℝ) :
    ∑ r, ∑ r', Function.extend a x 0 r *
        Function.extend a (fun i => Function.extend a (M i) 0 r') 0 r * Function.extend a y 0 r' =
      ∑ i, ∑ i', x i * M i i' * y i' := by
  symm
  refine Fintype.sum_of_injective a ha _ _ (fun r hr => Finset.sum_eq_zero fun r' _ => ?_)
    fun i => Fintype.sum_of_injective a ha _ _ (fun r' hr' => ?_) fun i' => ?_
  · rw [Function.extend_apply' x _ _ hr, Pi.zero_apply, zero_mul, zero_mul]
  · rw [Function.extend_apply' y _ _ hr', Pi.zero_apply, mul_zero]
  · rw [ha.extend_apply, extend_extend_apply ha, ha.extend_apply]

end Extend

/-- **Almost orthonormal families are determined by the pairings of unitriangular combinations.**
For `s` in a finite ordered set let `c s` and `t s` be combinations of the finite families `A` and
`B` in which only members with numbers `≥ s` occur, and the member with number `s` with coefficient
`1`. Let `c` be symmetric under `q ↦ q⁻¹` and `t'` be `t` with `q` and `q⁻¹` exchanged. If the Gram
matrices `M` and `N` are `1` modulo `q` and give the same pairings of the combinations, there is a
bijection of `A` and `B` that takes `M` to `N` and `c` to `t`. -/
theorem exists_equiv_of_gram {A B S : Type*} [Fintype A] [Fintype B] [LinearOrder S] [Finite S]
    [DecidableEq A] [DecidableEq B] {a : A → S} {b : B → S} (ha : Function.Injective a)
    (hb : Function.Injective b) {c : S → A → LaurentSeries ℝ} {t t' : S → B → LaurentSeries ℝ}
    (hc : ∀ s i, c s i ≠ 0 → s ≤ a i) (ht : ∀ s j, t s j ≠ 0 → s ≤ b j)
    (hc1 : ∀ i, c (a i) i = 1) (ht1 : ∀ j, t (b j) j = 1)
    (hbar : ∀ s i n, (c s i).coeff (-n) = (c s i).coeff n)
    (ht' : ∀ s j n, (t' s j).coeff n = (t s j).coeff (-n))
    {M : A → A → LaurentSeries ℝ} {N : B → B → LaurentSeries ℝ}
    (hM : ∀ i i', (∀ n < 0, (M i i').coeff n = 0) ∧ (M i i').coeff 0 = if i = i' then 1 else 0)
    (hN : ∀ j j', (∀ n < 0, (N j j').coeff n = 0) ∧ (N j j').coeff 0 = if j = j' then 1 else 0)
    (h : ∀ s s', ∑ i, ∑ i', c s i * M i i' * c s' i' = ∑ j, ∑ j', t' s j * N j j' * t s' j') :
    ∃ e : A ≃ B, (∀ i, b (e i) = a i) ∧ (∀ s i, t s (e i) = c s i) ∧
      ∀ i i', N (e i) (e i') = M i i' := by
  have := Fintype.ofFinite S
  have h0 := eq_of_gram (p := (· ∈ Set.range a)) (q := (· ∈ Set.range b))
    (C := fun s => Function.extend a (c s) 0) (T := fun s => Function.extend b (t s) 0)
    (T' := fun s => Function.extend b (t' s) 0)
    (M := fun r r' => Function.extend a (fun i => Function.extend a (M i) 0 r') 0 r)
    (N := fun r r' => Function.extend b (fun j => Function.extend b (N j) 0 r') 0 r)
    (mem_range_and_le_of_extend_ne_zero ha hc) (mem_range_and_le_of_extend_ne_zero hb ht)
    (by rintro _ ⟨i, rfl⟩; exact (ha.extend_apply _ _ i).trans (hc1 i))
    (by rintro _ ⟨j, rfl⟩; exact (hb.extend_apply _ _ j).trans (ht1 j))
    (fun s r n => by
      by_cases hr : r ∈ Set.range a
      · obtain ⟨i, rfl⟩ := hr
        simp only [ha.extend_apply, hbar]
      · rw [Function.extend_apply' _ _ _ hr, Pi.zero_apply, HahnSeries.coeff_zero,
          HahnSeries.coeff_zero])
    (fun s r n => by
      by_cases hr : r ∈ Set.range b
      · obtain ⟨j, rfl⟩ := hr
        simp only [hb.extend_apply, ht']
      · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr, Pi.zero_apply,
          HahnSeries.coeff_zero, HahnSeries.coeff_zero])
    (fun _ _ => mem_range_of_extend_extend_ne_zero ha M)
    (fun _ _ => mem_range_of_extend_extend_ne_zero hb N) (coeff_extend_extend ha hM)
    (coeff_extend_extend hb hN)
    (fun s s' => (sum_extend ha (c s) (c s') M).trans
      ((h s s').trans (sum_extend hb (t' s) (t s') N).symm))
  have hr : Set.range a = Set.range b := Set.ext fun s => (h0 s).2.1
  let e : A ≃ B := (Equiv.ofInjective a ha).trans
    ((Equiv.setCongr hr).trans (Equiv.ofInjective b hb).symm)
  have he : ∀ i, b (e i) = a i := fun i => Equiv.apply_ofInjective_symm hb _
  refine ⟨e, he, fun s i => ?_, fun i i' => ?_⟩
  · have h1 := (h0 s).1 (a i)
    rw [ha.extend_apply, ← he i, hb.extend_apply] at h1
    exact h1.symm
  · have h1 : Function.extend a (fun i => Function.extend a (M i) 0 (a i')) 0 (a i) =
        Function.extend b (fun j => Function.extend b (N j) 0 (a i')) 0 (a i) := by
      rcases le_total (a i) (a i') with h1 | h1
      exacts [((h0 _).2.2 _ h1).1, ((h0 _).2.2 _ h1).2]
    rw [extend_extend_apply ha, ← he i, ← he i', extend_extend_apply hb] at h1
    exact h1.symm

end FurtherTheorems.CanonicalBasis
