/-
The Killing identity on the root data of `sl(n | n)` and `D(2, 1; α)`.
-/
import Canon.Lemmas.LieSuper.Kac.RootDatum

/-!
# The Killing form of the root data of `sl(a + 1 | b + 1)` and `D(2, 1; α)`

The Killing identity says that `s` times the pairing is the sum over the even roots `b` of
`(x, b) (b, y)` minus the same sum over the odd roots.  For the roots of `sl(a + 1 | b + 1)` the
factor `s` is `2 c (a - b)`, and for the roots of `D(2, 1; α)` it is `0`.  So the identity with a
non-zero factor excludes `sl(n | n)` and `D(2, 1; α)`.

## Main results

* `LieSuperalgebraB.SuperRootDatum.IsTypeA.killingScalar_eq`: the factor for `sl(a + 1 | b + 1)`,
  `b ≥ 1`.
* `LieSuperalgebraB.SuperRootDatum.IsTypeA.ne`: the roots of `sl(a + 1 | b + 1)` have a non-zero
  factor only for `a ≠ b`.
* `LieSuperalgebraB.SuperRootDatum.IsTypeDTwoOne.killingScalar_eq_zero`: the factor for
  `D(2, 1; α)` is zero.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {D : SuperRootDatum K V}

/-- A double sum of products of differences, in terms of single sums. -/
private theorem sum_sum_sub_mul_sub {ι κ : Type*} [Fintype ι] [Fintype κ] (A A' : ι → K)
    (B B' : κ → K) :
    ∑ i, ∑ j, (A i - B j) * (A' i - B' j) =
      Fintype.card κ * ∑ i, A i * A' i - (∑ i, A i) * ∑ j, B' j - (∑ j, B j) * ∑ i, A' i +
        Fintype.card ι * ∑ j, B j * B' j := by
  have h1 : ∀ i, ∑ j, (A i - B j) * (A' i - B' j) =
      Fintype.card κ * (A i * A' i) - A i * ∑ j, B' j - (∑ j, B j) * A' i +
        ∑ j, B j * B' j := fun i => by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]

namespace IsTypeA

variable {a b : ℕ} {ε : Fin (a + 1) → V} {δ : Fin (b + 1) → V} {c : K}

/-- The pairing of `ε p - δ q` with an even root `ε i - ε k` of `sl(a + 1 | b + 1)`. -/
theorem form_sub_sub_left (h : D.IsTypeA a b ε δ c) (p : Fin (a + 1)) (q : Fin (b + 1))
    (i k : Fin (a + 1)) :
    D.form (ε p - δ q) (ε i - ε k) =
      c * ((if p = i then 1 else 0) - (if p = k then 1 else 0)) := by
  have e : ε i - ε k = (ε i - δ q) - (ε k - δ q) := by abel
  rw [e, map_sub, h.form_sub, h.form_sub]
  ring

/-- The pairing of `ε p - δ q` with an even root `δ j - δ l` of `sl(a + 1 | b + 1)`. -/
theorem form_sub_sub_right (h : D.IsTypeA a b ε δ c) (p : Fin (a + 1)) (q : Fin (b + 1))
    (j l : Fin (b + 1)) :
    D.form (ε p - δ q) (δ j - δ l) =
      c * ((if q = j then 1 else 0) - (if q = l then 1 else 0)) := by
  have e : δ j - δ l = (ε p - δ l) - (ε p - δ j) := by abel
  rw [e, map_sub, h.form_sub, h.form_sub]
  simp only [if_true]
  ring

/-- In characteristic zero, `c (1 - 0) = c ([P] - [Q])` for a non-zero `c` forces `P`. -/
private theorem left_of_mul_eq [CharZero K] {c : K} (hc : c ≠ 0) {P Q : Prop} [Decidable P]
    [Decidable Q]
    (h : c * (1 - 0) = c * ((if P then 1 else 0) - (if Q then 1 else 0))) : P := by
  by_contra hP
  rw [if_neg hP] at h
  have := mul_left_cancel₀ hc h
  split_ifs at this <;> norm_num at this

/-- In characteristic zero, `c (0 - 1) = c ([P] - [Q])` for a non-zero `c` forces `Q`. -/
private theorem right_of_mul_eq [CharZero K] {c : K} (hc : c ≠ 0) {P Q : Prop} [Decidable P]
    [Decidable Q]
    (h : c * (0 - 1) = c * ((if P then 1 else 0) - (if Q then 1 else 0))) : Q := by
  by_contra hQ
  rw [if_neg hQ] at h
  have := mul_left_cancel₀ hc h
  split_ifs at this <;> norm_num at this

/-- A sum over the even roots of `sl(a + 1 | b + 1)` of a function that vanishes at zero is a
sum over the pairs of indices. -/
theorem sum_even [CharZero K] (h : D.IsTypeA a b ε δ c) (g : V → K) (hg : g 0 = 0) :
    ∑ v ∈ D.finite_even.toFinset, g v =
      ∑ i, ∑ k, g (ε i - ε k) + ∑ j, ∑ l, g (δ j - δ l) := by
  classical
  let e : (Fin (a + 1) × Fin (a + 1)) ⊕ (Fin (b + 1) × Fin (b + 1)) → V :=
    Sum.elim (fun p => ε p.1 - ε p.2) (fun p => δ p.1 - δ p.2)
  have hne : ∀ {i k : Fin (a + 1)}, g (ε i - ε k) ≠ 0 → i ≠ k := by
    rintro i k hik rfl
    exact hik (by rw [sub_self, hg])
  have hne' : ∀ {j l : Fin (b + 1)}, g (δ j - δ l) ≠ 0 → j ≠ l := by
    rintro j l hjl rfl
    exact hjl (by rw [sub_self, hg])
  have hsum : ∑ t, g (e t) = ∑ v ∈ D.finite_even.toFinset, g v := by
    refine Finset.sum_bij_ne_zero (fun t _ _ => e t) ?_ ?_ ?_ (fun _ _ _ => rfl)
    · rintro (⟨i, k⟩ | ⟨j, l⟩) - ht
      · exact D.finite_even.mem_toFinset.mpr
          ((h.mem_even_iff _).mpr (Or.inl ⟨i, k, hne ht, rfl⟩))
      · exact D.finite_even.mem_toFinset.mpr
          ((h.mem_even_iff _).mpr (Or.inr ⟨j, l, hne' ht, rfl⟩))
    · rintro (⟨i, k⟩ | ⟨j, l⟩) - ht (⟨i', k'⟩ | ⟨j', l'⟩) - ht' heq
      · have hik := hne ht
        have h1 := congrArg (D.form (ε i - δ 0)) heq
        have h2 := congrArg (D.form (ε k - δ 0)) heq
        simp only [e, Sum.elim_inl, h.form_sub_sub_left, if_true, if_neg hik,
          if_neg (Ne.symm hik)] at h1 h2
        rw [left_of_mul_eq h.ne_zero h1, right_of_mul_eq h.ne_zero h2]
      · have hik := hne ht
        have h1 := congrArg (D.form (ε i - δ 0)) heq
        have h2 := congrArg (D.form (ε k - δ 0)) heq
        simp only [e, Sum.elim_inl, Sum.elim_inr, h.form_sub_sub_left, h.form_sub_sub_right,
          if_true, if_neg hik, if_neg (Ne.symm hik)] at h1 h2
        have h3 := mul_left_cancel₀ h.ne_zero (h1.trans h2.symm)
        norm_num at h3
      · have hik := hne ht'
        have h1 := congrArg (D.form (ε i' - δ 0)) heq
        have h2 := congrArg (D.form (ε k' - δ 0)) heq
        simp only [e, Sum.elim_inl, Sum.elim_inr, h.form_sub_sub_left, h.form_sub_sub_right,
          if_true, if_neg hik, if_neg (Ne.symm hik)] at h1 h2
        have h3 := mul_left_cancel₀ h.ne_zero (h1.symm.trans h2)
        norm_num at h3
      · have hjl := hne' ht
        have h1 := congrArg (D.form (ε 0 - δ j)) heq
        have h2 := congrArg (D.form (ε 0 - δ l)) heq
        simp only [e, Sum.elim_inr, h.form_sub_sub_right, if_true, if_neg hjl,
          if_neg (Ne.symm hjl)] at h1 h2
        rw [left_of_mul_eq h.ne_zero h1, right_of_mul_eq h.ne_zero h2]
    · intro v hv hgv
      rcases (h.mem_even_iff v).mp (D.finite_even.mem_toFinset.mp hv) with
        ⟨i, k, -, rfl⟩ | ⟨j, l, -, rfl⟩
      · exact ⟨Sum.inl (i, k), Finset.mem_univ _, hgv, rfl⟩
      · exact ⟨Sum.inr (j, l), Finset.mem_univ _, hgv, rfl⟩
  rw [← hsum, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

/-- The sum over the odd roots `v` of `sl(a + 1 | b + 1)` of the products
`(ε 0 - δ 0, v) (ε 0 - δ j₁, v)`, for `j₁ ≠ 0`, is twice the sum over the pairs of indices: the
odd roots with a non-zero product are the `±(ε 0 - δ j)` with `j ≠ 0`, `j ≠ j₁`, and they are
distinct. -/
theorem sum_odd [CharZero K] (h : D.IsTypeA a b ε δ c) {j₁ : Fin (b + 1)} (hj : j₁ ≠ 0) :
    ∑ v ∈ D.finite_odd.toFinset, D.form (ε 0 - δ 0) v * D.form (ε 0 - δ j₁) v =
      2 * ∑ i, ∑ j, D.form (ε 0 - δ 0) (ε i - δ j) * D.form (ε 0 - δ j₁) (ε i - δ j) := by
  classical
  set g : V → K := fun v => D.form (ε 0 - δ 0) v * D.form (ε 0 - δ j₁) v with hg
  let e : (Fin (a + 1) × Fin (b + 1)) ⊕ (Fin (a + 1) × Fin (b + 1)) → V :=
    Sum.elim (fun p => ε p.1 - δ p.2) (fun p => δ p.2 - ε p.1)
  have hneg : ∀ i j, g (δ j - ε i) = g (ε i - δ j) := fun i j => by
    rw [hg, ← neg_sub (ε i) (δ j)]
    simp only [map_neg, neg_mul_neg]
  -- the support of `g` among the `ε i - δ j`
  have hsupp : ∀ {i : Fin (a + 1)} {j : Fin (b + 1)}, g (ε i - δ j) ≠ 0 →
      i = 0 ∧ j ≠ 0 ∧ j ≠ j₁ := by
    intro i j hij
    simp only [hg, h.form_sub] at hij
    by_cases hi : (0 : Fin (a + 1)) = i
    · refine ⟨hi.symm, ?_, ?_⟩
      · rintro rfl
        simp [hi] at hij
      · rintro rfl
        simp [hi] at hij
    · exfalso
      apply hij
      by_cases hj0 : (0 : Fin (b + 1)) = j
      · rw [if_neg hi, if_neg (fun hj1 : j₁ = j => hj (hj1.trans hj0.symm))]
        simp
      · rw [if_neg hi, if_neg hj0]
        simp
  have hsum : ∑ t, g (e t) = ∑ v ∈ D.finite_odd.toFinset, g v := by
    refine Finset.sum_bij_ne_zero (fun t _ _ => e t) ?_ ?_ ?_ (fun _ _ _ => rfl)
    · rintro (⟨i, j⟩ | ⟨i, j⟩) - -
      · exact D.finite_odd.mem_toFinset.mpr ((h.mem_odd_iff _).mpr ⟨i, j, Or.inl rfl⟩)
      · exact D.finite_odd.mem_toFinset.mpr ((h.mem_odd_iff _).mpr ⟨i, j, Or.inr rfl⟩)
    · rintro (⟨i, j⟩ | ⟨i, j⟩) - ht (⟨i', j'⟩ | ⟨i', j'⟩) - ht' heq
      · obtain ⟨rfl, -, -⟩ := hsupp ht
        obtain ⟨rfl, -, -⟩ := hsupp ht'
        have h1 := congrArg (D.form (ε 0 - δ j)) heq
        simp only [e, Sum.elim_inl, h.form_sub, if_true, sub_self, mul_zero] at h1
        have h2 : j = j' := by
          by_contra hjj
          rw [if_neg hjj, sub_zero, mul_one] at h1
          exact h.ne_zero h1.symm
        rw [h2]
      · obtain ⟨rfl, hj0, -⟩ := hsupp ht
        obtain ⟨rfl, hj0', -⟩ := hsupp ((hneg _ _).symm ▸ ht')
        have h1 := congrArg (D.form (ε 0 - δ 0)) heq
        simp only [e, Sum.elim_inl, Sum.elim_inr, ← neg_sub (ε 0) (δ j'), map_neg, h.form_sub,
          if_true, if_neg (Ne.symm hj0), if_neg (Ne.symm hj0')] at h1
        have h3 : c = 0 := by linear_combination h1 / 2
        exact absurd h3 h.ne_zero
      · obtain ⟨rfl, hj0, -⟩ := hsupp ((hneg _ _).symm ▸ ht)
        obtain ⟨rfl, hj0', -⟩ := hsupp ht'
        have h1 := congrArg (D.form (ε 0 - δ 0)) heq
        simp only [e, Sum.elim_inl, Sum.elim_inr, ← neg_sub (ε 0) (δ j), map_neg, h.form_sub,
          if_true, if_neg (Ne.symm hj0), if_neg (Ne.symm hj0')] at h1
        have h3 : c = 0 := by linear_combination -h1 / 2
        exact absurd h3 h.ne_zero
      · obtain ⟨rfl, -, -⟩ := hsupp ((hneg _ _).symm ▸ ht)
        obtain ⟨rfl, -, -⟩ := hsupp ((hneg _ _).symm ▸ ht')
        have h1 := congrArg (D.form (ε 0 - δ j)) heq
        simp only [e, Sum.elim_inr, ← neg_sub (ε 0) (δ j), ← neg_sub (ε 0) (δ j'), map_neg,
          h.form_sub, if_true, sub_self, mul_zero, neg_zero] at h1
        have h2 : j = j' := by
          by_contra hjj
          rw [if_neg hjj, sub_zero, mul_one] at h1
          exact h.ne_zero (neg_eq_zero.mp h1.symm)
        rw [h2]
    · intro v hv hgv
      rcases (h.mem_odd_iff v).mp (D.finite_odd.mem_toFinset.mp hv) with ⟨i, j, rfl | rfl⟩
      · exact ⟨Sum.inl (i, j), Finset.mem_univ _, hgv, rfl⟩
      · exact ⟨Sum.inr (i, j), Finset.mem_univ _, hgv, rfl⟩
  rw [← hsum, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [e, Sum.elim_inl, Sum.elim_inr, hneg]
  rw [two_mul]

/-- The Killing identity of the roots of `sl(a + 1 | b + 1)`, `b ≥ 1`: the factor between the
Killing form and the pairing is `2 c (a - b)`. -/
theorem killingScalar_eq [CharZero K] (h : D.IsTypeA a b ε δ c) (hb : 0 < b) {s : K}
    (hs : D.IsKillingScalar s) : s = 2 * c * (a - b) := by
  classical
  have hj : Fin.last b ≠ 0 := fun h0 => hb.ne' (by simpa using congrArg Fin.val h0)
  have hxy : D.form (ε 0 - δ 0) (ε 0 - δ (Fin.last b)) = c := by
    rw [h.form_sub, if_pos rfl, if_neg (Ne.symm hj), sub_zero, mul_one]
  have key := hs (ε 0 - δ 0) (ε 0 - δ (Fin.last b))
  have hsymm : ∀ v, D.form (ε 0 - δ 0) v * D.form v (ε 0 - δ (Fin.last b)) =
      D.form (ε 0 - δ 0) v * D.form (ε 0 - δ (Fin.last b)) v := fun v => by
    rw [D.form_symm v]
  simp only [hsymm] at key
  rw [hxy, h.sum_even _ (by simp), h.sum_odd hj] at key
  -- the indicator functions of the indices `0` and `Fin.last b`
  set A : Fin (a + 1) → K := fun i => if (0 : Fin (a + 1)) = i then 1 else 0 with hA
  set B : Fin (b + 1) → K := fun j => if (0 : Fin (b + 1)) = j then 1 else 0 with hB
  set B' : Fin (b + 1) → K := fun j => if Fin.last b = j then 1 else 0 with hB'
  have h1 : ∀ i k : Fin (a + 1), D.form (ε 0 - δ 0) (ε i - ε k) *
      D.form (ε 0 - δ (Fin.last b)) (ε i - ε k) = c ^ 2 * ((A i - A k) * (A i - A k)) :=
    fun i k => by
      rw [h.form_sub_sub_left, h.form_sub_sub_left]
      ring
  have h2 : ∀ j l : Fin (b + 1), D.form (ε 0 - δ 0) (δ j - δ l) *
      D.form (ε 0 - δ (Fin.last b)) (δ j - δ l) = c ^ 2 * ((B j - B l) * (B' j - B' l)) :=
    fun j l => by
      rw [h.form_sub_sub_right, h.form_sub_sub_right]
      ring
  have h3 : ∀ (i : Fin (a + 1)) (j : Fin (b + 1)), D.form (ε 0 - δ 0) (ε i - δ j) *
      D.form (ε 0 - δ (Fin.last b)) (ε i - δ j) = c ^ 2 * ((A i - B j) * (A i - B' j)) :=
    fun i j => by
      rw [h.form_sub, h.form_sub]
      ring
  simp only [h1, h2, h3, ← Finset.mul_sum, sum_sum_sub_mul_sub, Fintype.card_fin, hA, hB, hB',
    Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero,
    if_neg (Ne.symm hj)] at key
  have h4 : s * c = 2 * c * (a - b) * c := by
    rw [key]
    push_cast
    ring
  exact mul_right_cancel₀ h.ne_zero h4

/-- **No `sl(n | n)`**: a root datum with the roots of `sl(a + 1 | b + 1)` and a non-zero Killing
form has `a ≠ b`.  For `a = b ≥ 1` the Killing identity has the factor `0`, and for `a = b = 0`
the only roots `±(ε 0 - δ 0)` are orthogonal to themselves. -/
theorem ne [CharZero K] (h : D.IsTypeA a b ε δ c) {s : K} (hs : D.IsKillingScalar s)
    (hs0 : s ≠ 0) : a ≠ b := by
  rintro rfl
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hx : ε 0 - δ 0 ∈ D.odd := (h.mem_odd_iff _).mpr ⟨0, 0, Or.inl rfl⟩
    have hsub : ∀ i k : Fin (0 + 1), i = k := fun i k => Fin.subsingleton_one.elim i k
    have h0 : ε 0 - δ 0 = 0 := by
      refine D.eq_zero_of_forall_form _ ?_
      rintro v (hv | hv)
      · rcases (h.mem_even_iff v).mp hv with ⟨i, k, hik, -⟩ | ⟨j, l, hjl, -⟩
        · exact absurd (hsub i k) hik
        · exact absurd (hsub j l) hjl
      · rcases (h.mem_odd_iff v).mp hv with ⟨i, j, rfl | rfl⟩
        · rw [h.form_sub, hsub i 0, hsub j 0, if_pos rfl, sub_self, mul_zero]
        · rw [← neg_sub (ε i) (δ j), map_neg, h.form_sub, hsub i 0, hsub j 0, if_pos rfl,
            sub_self, mul_zero, neg_zero]
    exact D.zero_notMem_odd (h0 ▸ hx)
  · refine hs0 ?_
    rw [h.killingScalar_eq ha hs, sub_self, mul_zero]

end IsTypeA

/-- The sign `1` or `-1` named by a Boolean. -/
private def sgn (K : Type*) [Field K] (p : Bool) : K :=
  if p then 1 else -1

/-- The scalar named by a Boolean is a sign. -/
private theorem isSign_sgn (p : Bool) : IsSign (sgn K p) := by
  cases p
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Every sign is named by a Boolean. -/
private theorem exists_sgn_of_isSign {s : K} (hs : IsSign s) : ∃ p, s = sgn K p := by
  rcases hs with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

/-- In characteristic zero the two signs are different. -/
private theorem sgn_injective [CharZero K] : Function.Injective (sgn K) := by
  intro p q hpq
  cases p <;> cases q <;> simp [sgn] at hpq <;> first | rfl | norm_num at hpq

/-- **No `D(2, 1; α)`**: the Killing form of the roots of `D(2, 1; α)` is zero.  In the Killing
identity at `(x, x)` the two even roots `±2x` give `8 (x, x)²` and the eight odd roots give
`(x, x)²` each. -/
theorem IsTypeDTwoOne.killingScalar_eq_zero [CharZero K] {x y z : V} (h : D.IsTypeDTwoOne x y z)
    {c : K} (hc : D.IsKillingScalar c) : c = 0 := by
  classical
  obtain ⟨hxy, hxz, hyz, -, heven, hodd⟩ := h
  -- the three vectors have non-zero length
  have hlen : ∀ w : V, (2 * (1 : K)) • w ∈ D.even → D.form w w ≠ 0 := by
    intro w hw h0
    refine D.form_self_ne_zero _ hw ?_
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h0, mul_zero]
  have hx : D.form x x ≠ 0 := hlen x ((heven _).mpr ⟨1, Or.inl rfl, Or.inl rfl⟩)
  have hy : D.form y y ≠ 0 := hlen y ((heven _).mpr ⟨1, Or.inl rfl, Or.inr (Or.inl rfl)⟩)
  have hz : D.form z z ≠ 0 := hlen z ((heven _).mpr ⟨1, Or.inl rfl, Or.inr (Or.inr rfl)⟩)
  have hyx : D.form y x = 0 := (D.form_symm y x).trans hxy
  have hzx : D.form z x = 0 := (D.form_symm z x).trans hxz
  have hzy : D.form z y = 0 := (D.form_symm z y).trans hyz
  have key := hc x x
  -- the even roots
  have hE : ∑ b ∈ D.finite_even.toFinset, D.form x b * D.form b x =
      8 * D.form x x ^ 2 := by
    rw [Finset.sum_eq_add ((2 * (1 : K)) • x) ((2 * (-1 : K)) • x)]
    · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    · intro h2
      have h3 := congrArg (D.form x) h2
      simp only [map_smul, smul_eq_mul] at h3
      have h4 : D.form x x = 0 := by linear_combination h3 / 4
      exact hx h4
    · rintro v hv ⟨hv1, hv2⟩
      obtain ⟨s, hs, rfl | rfl | rfl⟩ := (heven v).mp (D.finite_even.mem_toFinset.mp hv)
      · rcases hs with rfl | rfl
        · exact absurd rfl hv1
        · exact absurd rfl hv2
      · simp only [map_smul, smul_eq_mul, hxy, mul_zero, zero_mul]
      · simp only [map_smul, smul_eq_mul, hxz, mul_zero, zero_mul]
    · intro hn
      exact absurd (D.finite_even.mem_toFinset.mpr
        ((heven _).mpr ⟨1, Or.inl rfl, Or.inl rfl⟩)) hn
    · intro hn
      exact absurd (D.finite_even.mem_toFinset.mpr
        ((heven _).mpr ⟨-1, Or.inr rfl, Or.inl rfl⟩)) hn
  -- the odd roots
  let e : Bool × Bool × Bool → V := fun p => sgn K p.1 • x + sgn K p.2.1 • y + sgn K p.2.2 • z
  have hO : ∑ b ∈ D.finite_odd.toFinset, D.form x b * D.form b x = 8 * D.form x x ^ 2 := by
    have hsum : ∑ p, D.form x (e p) * D.form (e p) x =
        ∑ b ∈ D.finite_odd.toFinset, D.form x b * D.form b x := by
      refine Finset.sum_bij_ne_zero (fun p _ _ => e p) ?_ ?_ ?_ (fun _ _ _ => rfl)
      · rintro p - -
        exact D.finite_odd.mem_toFinset.mpr ((hodd _).mpr
          ⟨_, _, _, isSign_sgn _, isSign_sgn _, isSign_sgn _, rfl⟩)
      · rintro ⟨p₁, p₂, p₃⟩ - - ⟨q₁, q₂, q₃⟩ - - heq
        have h1 := congrArg (D.form x) heq
        have h2 := congrArg (D.form y) heq
        have h3 := congrArg (D.form z) heq
        simp only [e, map_add, map_smul, smul_eq_mul, hxy, hxz, hyx, hyz, hzx, hzy, mul_zero,
          add_zero, zero_add] at h1 h2 h3
        rw [sgn_injective (mul_right_cancel₀ hx h1), sgn_injective (mul_right_cancel₀ hy h2),
          sgn_injective (mul_right_cancel₀ hz h3)]
      · intro v hv hgv
        obtain ⟨s, t, u, hs, ht, hu, rfl⟩ := (hodd v).mp (D.finite_odd.mem_toFinset.mp hv)
        obtain ⟨p₁, rfl⟩ := exists_sgn_of_isSign hs
        obtain ⟨p₂, rfl⟩ := exists_sgn_of_isSign ht
        obtain ⟨p₃, rfl⟩ := exists_sgn_of_isSign hu
        exact ⟨(p₁, p₂, p₃), Finset.mem_univ _, hgv, rfl⟩
    rw [← hsum]
    have hterm : ∀ p, D.form x (e p) * D.form (e p) x = D.form x x ^ 2 := fun p => by
      rw [D.form_symm (e p) x]
      simp only [e, map_add, map_smul, smul_eq_mul, hxy, hxz, mul_zero, add_zero]
      linear_combination D.form x x ^ 2 * IsSign.mul_self (isSign_sgn (K := K) p.1)
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      nsmul_eq_mul]
    norm_num
  rw [hE, hO, sub_self] at key
  exact (mul_eq_zero.mp key).resolve_right hx

end SuperRootDatum

end LieSuperalgebraB
