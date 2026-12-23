import Canon.LieSuper.Classical

/-!
# Integer tables for the cross product of the imaginary octonions

The cross product `e_i × e_j` of the seven imaginary unit octonions and the derivations
`D(e_p, e_q)` of the octonions have integer matrices, `LieSuperalgebraB.octL` and
`LieSuperalgebraB.octD`.  This file holds the identities between these integer matrices that the
construction of the Lie algebra of type `G₂` and of the Lie superalgebra `G(3)` rests on:

* `LieSuperalgebraB.octL_antisymm`, `LieSuperalgebraB.octL_transpose`: the cross product is
  antisymmetric and the product `⟨u × v, w⟩` is alternating;
* `LieSuperalgebraB.octL_mul_add`: the double cross product
  `u × (v × x) + v × (u × x) = ⟨u, x⟩ v + ⟨v, x⟩ u - 2 ⟨u, v⟩ x`;
* `LieSuperalgebraB.octD_generation`: the identity behind `Σ_p D(e_p, X e_p) = 12 X` for
  derivations `X` of the cross product;
* `LieSuperalgebraB.octD_transpose`, `LieSuperalgebraB.octD_swap`,
  `LieSuperalgebraB.octD_exchange`: the symmetries of the entries of the matrices `D(e_p, e_q)`;
* `LieSuperalgebraB.gTwoBasisZ`: fourteen derivations of the cross product, each with one
  coordinate equal to `1` and the thirteen others equal to `0`
  (`LieSuperalgebraB.gTwoBasisZ_coord`), of which every `D(e_p, e_q)` is a combination
  (`LieSuperalgebraB.octD_eq_sum_gTwoBasisZ`);
* `LieSuperalgebraB.octD_mul_sub`: each `D(e_p, e_q)` is a derivation of the cross product.

The double cross product and the statements on the basis are checked on basis vectors by `decide`,
on the table of bits `LieSuperalgebraB.octSignBit` of the signs `LieSuperalgebraB.octSign`
(`LieSuperalgebraB.octSign_eq_octSignBit`); the others follow from these.
-/

namespace LieSuperalgebraB

open Matrix

/-- The signs `octSign` read off a table of 64 bits, the bit `8 a + b` being `1` for the sign
`-1`: the form in which the signs are used in the computations. -/
def octSignBit (a b : Fin 8) : ℤ :=
  if (0xb2d8741eacc66a00 >>> (8 * a.val + b.val)) % 2 = 0 then 1 else -1

/-- The table of bits gives the signs of the products of the basis octonions. -/
theorem octSign_eq_octSignBit : ∀ a b : Fin 8, octSign a b = octSignBit a b := by decide

/-- The entry `(a, b)` of the integer matrix of the cross product with the `i`-th imaginary unit
octonion, `x ↦ e_i × x`: the coefficient of `e_a` in `e_i × e_b`. -/
def octL (i a b : Fin 7) : ℤ :=
  if i ≠ b ∧ i.succ ^^^ b.succ = a.succ then octSignBit i.succ b.succ else 0

/-- The entry `(a, b)` of the integer matrix of the derivation `D(e_p, e_q)` of the octonions on
the imaginary octonions. -/
def octD (p q a b : Fin 7) : ℤ :=
  ∑ m, octL p m q * octL m a b + 3 * ∑ m, octL p a m * octL q m b +
    (if p = q then (if a = b then 3 else 0) else 0) -
    (if a = p then (if b = q then 3 else 0) else 0)

/-- The cross product is antisymmetric: `e_i × e_b = -e_b × e_i`. -/
theorem octL_antisymm : ∀ i a b : Fin 7, octL i a b = -octL b a i := by decide +kernel

/-- The matrices of the cross product with an imaginary unit are skew-symmetric. -/
theorem octL_transpose : ∀ i a b : Fin 7, octL i b a = -octL i a b := by decide +kernel

/-- `e_i × (e_j × x) + e_j × (e_i × x) = ⟨e_i, x⟩ e_j + ⟨e_j, x⟩ e_i - 2 δ_ij x`. -/
theorem octL_mul_add : ∀ i j a b : Fin 7,
    ∑ m, octL i a m * octL j m b + ∑ m, octL j a m * octL i m b =
      (if a = j then (if b = i then 1 else 0) else 0) +
        (if a = i then (if b = j then 1 else 0) else 0) -
        (if i = j then (if a = b then 2 else 0) else 0) := by
  simp only [Fin.sum_univ_seven]
  decide +kernel

/-- Exchanging the first two indices of the cross product. -/
theorem octL_swap (i a b : Fin 7) : octL a i b = -octL i a b := by
  rw [octL_antisymm a i b, octL_transpose, octL_antisymm b a i, octL_transpose]
  ring

/-- The sum `Σ_m ⟨e_i × e_a, e_m⟩ ⟨e_j × e_b, e_m⟩`. -/
def octQ (i a j b : Fin 7) : ℤ := ∑ m, octL i a m * octL j b m

/-- Exchanging the first two indices of `octQ` changes the sign. -/
theorem octQ_swap_left (i a j b : Fin 7) : octQ a i j b = -octQ i a j b := by
  rw [octQ, octQ, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [octL_swap i a m, neg_mul]

/-- `octQ` is symmetric in its two pairs of indices. -/
theorem octQ_comm (i a j b : Fin 7) : octQ j b i a = octQ i a j b :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Exchanging the last two indices of `octQ` changes the sign. -/
theorem octQ_swap_right (i a j b : Fin 7) : octQ i a b j = -octQ i a j b := by
  rw [octQ_comm b j, octQ_swap_left j b, octQ_comm i a]

/-- Kronecker's delta: `1` for equal indices and `0` for different ones. -/
def kron (i j : Fin 7) : ℤ :=
  if i = j then 1 else 0

/-- Kronecker's delta is symmetric. -/
theorem kron_comm (i j : Fin 7) : kron i j = kron j i := by simp only [kron, eq_comm]

/-- The double cross product in terms of `octQ`. -/
theorem octQ_add (i a j b : Fin 7) : octQ i a j b + octQ j a i b =
    2 * kron i j * kron a b - kron a j * kron i b - kron i a * kron j b := by
  have h := octL_mul_add i j a b
  simp only [fun m => octL_transpose j b m, fun m => octL_transpose i b m, mul_neg,
    Finset.sum_neg_distrib] at h
  have h1 : octQ i a j b + octQ j a i b = (if i = j then (if a = b then 2 else 0) else 0) -
      (if a = j then (if b = i then 1 else 0) else 0) -
      (if a = i then (if b = j then 1 else 0) else 0) := by
    rw [octQ, octQ]
    linear_combination -h
  rw [h1, kron, kron, kron, kron, kron, kron]
  simp only [eq_comm (a := b), eq_comm (a := i) (b := a)]
  split_ifs <;> rfl

/-- The entries of the matrices `D(e_p, e_q)` in terms of `octQ`. -/
theorem octD_eq (p q a b : Fin 7) : octD p q a b = octQ p q b a - 3 * octQ p a q b +
    3 * kron p q * kron a b - 3 * kron a p * kron b q := by
  have h1 : ∑ m, octL p m q * octL m a b = octQ p q b a :=
    Finset.sum_congr rfl fun m _ => by rw [octL_transpose, octL_antisymm m a b]; ring
  have h2 : ∑ m, octL p a m * octL q m b = -octQ p a q b := by
    rw [octQ, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [octL_transpose q b m]; ring
  rw [octD, h1, h2, kron, kron, kron, kron]
  split_ifs <;> ring

/-- `Σ_i ⟨e_i × e_a, e_i × e_b⟩ = 6 δ_ab`. -/
theorem sum_octQ (a b : Fin 7) : ∑ i, octQ i a i b = 6 * kron a b := by
  have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => octQ_add i a i b
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, kron, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [kron]
  simp at h
  split_ifs at h ⊢ <;> simp at h ⊢ <;> omega

/-- The identity behind `Σ_p D(e_p, X e_p) = 12 X` for derivations `X` of the cross product. -/
theorem octD_generation (r s a b : Fin 7) :
    2 * (octD s r a b - (if a = r then (if b = s then 12 else 0) else 0)) =
      -3 * ∑ p, ∑ m, octL p a m *
          ((if m = r then octL p s b else 0) - (if b = s then octL p m r else 0) -
            (if s = p then octL r m b else 0)) +
        ∑ p, ∑ m, ((if m = r then octL p s a else 0) - (if a = s then octL p m r else 0) -
            (if s = p then octL r m a else 0)) * octL p m b := by
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  have hL1 : ∀ i a b, octL i a b = -octL b a i := octL_antisymm
  have hL2 : ∀ i a b, octL i b a = -octL i a b := octL_transpose
  have e1 : ∑ x, octL x a r * octL x s b = octQ r a b s :=
    Finset.sum_congr rfl fun x _ => by rw [hL1 x a r, hL1 x s b]; ring
  have e2 : ∑ x, ∑ y, octL x a y * octL x y r = -(6 * kron a r) := by
    rw [← sum_octQ, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [octQ, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by rw [hL2 x r y]; ring
  have e3 : ∑ y, octL s a y * octL r y b = -octQ s a r b := by
    rw [octQ, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by rw [hL2 r b y]; ring
  have e4 : ∑ x, octL x s a * octL x r b = octQ a s b r :=
    Finset.sum_congr rfl fun x _ => by rw [hL1 x s a, hL1 x r b]; ring
  have e5 : ∑ x, ∑ y, octL x y r * octL x y b = 6 * kron r b := by
    rw [← sum_octQ]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [hL2 x r y, hL2 x b y]; ring
  have e6 : ∑ y, octL r y a * octL s y b = octQ r a s b :=
    Finset.sum_congr rfl fun y _ => by rw [hL2 r a y, hL2 s b y]; ring
  rw [e1, e2, e3, e4, e5, e6, octD_eq]
  have k1 := octQ_add s r b a
  have k2 := octQ_add s a r b
  have k3 : octQ b r s a = -octQ s a r b := by
    rw [octQ_comm, octQ_swap_right]
  have d1 : (if a = r then (if b = s then (2 * 12 : ℤ) else 0) else 0) =
      24 * kron a r * kron b s := by
    rw [kron, kron]
    split_ifs <;> rfl
  have d2 : (if b = s then -3 * -(6 * kron a r) else 0) = 18 * kron a r * kron b s := by
    rw [show kron b s = if b = s then 1 else 0 from rfl]
    split_ifs <;> ring
  have d3 : (if a = s then 6 * kron r b else 0) = 6 * kron a s * kron r b := by
    rw [show kron a s = if a = s then 1 else 0 from rfl]
    split_ifs <;> ring
  have k4 : octQ r a b s = -octQ r a s b := octQ_swap_right r a s b
  have k5 : octQ a s b r = octQ s a r b := by
    rw [octQ_swap_left s a, octQ_swap_right s a r b, neg_neg]
  rw [kron_comm s b, kron_comm r a, kron_comm s a, kron_comm b a] at k1
  rw [kron_comm s b, kron_comm s a] at k2
  rw [d1, d2, d3, k4, k5, kron_comm b r]
  rw [k3] at k1
  linear_combination 2 * k1 - 2 * k2


/-- The matrices `D(e_p, e_q)` are skew-symmetric. -/
theorem octD_transpose (p q a b : Fin 7) : octD p q b a = -octD p q a b := by
  have h := octQ_add p a q b
  rw [octQ_comm p b, kron_comm p a, kron_comm q b] at h
  rw [octD_eq, octD_eq, octQ_swap_right p q a b, kron_comm b a, kron_comm b p]
  linear_combination -3 * h

/-- Exchanging the two indices of `D(e_p, e_q)` changes the sign. -/
theorem octD_swap (p q a b : Fin 7) : octD q p a b = -octD p q a b := by
  have h := octQ_add p a q b
  rw [octD_eq, octD_eq, octQ_swap_left p q, kron_comm q p, kron_comm b q, kron_comm a p]
  rw [kron_comm p b] at h
  linear_combination -3 * h

/-- The entry `(s, r)` of `D(e_p, e_q)` is the entry `(q, p)` of `D(e_r, e_s)`. -/
theorem octD_exchange (p q r s : Fin 7) : octD p q s r = octD r s q p := by
  have h : octQ r q s p = octQ p s q r := by
    rw [octQ_swap_left q r, octQ_swap_right q r p s, neg_neg, octQ_comm]
  rw [octD_eq, octD_eq, h, octQ_comm p q, kron_comm s r, kron_comm p q, kron_comm r q,
    kron_comm s p]
  ring

/-! ### A basis of the derivations of the cross product -/

/-- The rows of a basis of the derivations of the cross product: the row `((j, k), (j', k'), c)`
stands for the matrix `E_{jk} - E_{kj} + c (E_{j'k'} - E_{k'j'})`. -/
def gTwoRow : Fin 14 → (Fin 7 × Fin 7) × (Fin 7 × Fin 7) × ℤ :=
  ![((1, 2), (5, 6), 1), ((3, 4), (5, 6), 1), ((0, 2), (4, 6), 1), ((3, 5), (4, 6), -1),
    ((0, 1), (4, 5), 1), ((3, 6), (4, 5), 1), ((0, 4), (2, 6), -1), ((1, 5), (2, 6), -1),
    ((0, 3), (2, 5), -1), ((1, 6), (2, 5), 1), ((0, 6), (2, 4), 1), ((1, 3), (2, 4), 1),
    ((0, 5), (2, 3), 1), ((1, 4), (2, 3), -1)]

/-- The entry `(a, b)` of the `k`-th matrix of the basis of the derivations of the cross
product. -/
def gTwoBasisZ (k : Fin 14) (a b : Fin 7) : ℤ :=
  (if a = (gTwoRow k).1.1 ∧ b = (gTwoRow k).1.2 then 1 else 0) -
    (if a = (gTwoRow k).1.2 ∧ b = (gTwoRow k).1.1 then 1 else 0) +
    (gTwoRow k).2.2 * ((if a = (gTwoRow k).2.1.1 ∧ b = (gTwoRow k).2.1.2 then 1 else 0) -
      (if a = (gTwoRow k).2.1.2 ∧ b = (gTwoRow k).2.1.1 then 1 else 0))

/-- The `k`-th basis matrix has entry `1` at the `k`-th coordinate and `0` at the others. -/
theorem gTwoBasisZ_coord : ∀ k j : Fin 14,
    gTwoBasisZ k (gTwoRow j).1.1 (gTwoRow j).1.2 = if k = j then 1 else 0 := by
  decide +kernel

/-- The basis matrices are skew-symmetric. -/
theorem gTwoBasisZ_transpose (k : Fin 14) (a b : Fin 7) :
    gTwoBasisZ k b a = -gTwoBasisZ k a b := by
  rw [gTwoBasisZ, gTwoBasisZ]
  simp only [and_comm]
  ring

/-- The sum of the row `a` of a basis matrix against a vector. -/
theorem sum_gTwoBasisZ_mul (k : Fin 14) (a : Fin 7) (g : Fin 7 → ℤ) :
    ∑ m, gTwoBasisZ k a m * g m =
      (if a = (gTwoRow k).1.1 then g (gTwoRow k).1.2 else 0) -
        (if a = (gTwoRow k).1.2 then g (gTwoRow k).1.1 else 0) +
        (gTwoRow k).2.2 * ((if a = (gTwoRow k).2.1.1 then g (gTwoRow k).2.1.2 else 0) -
          (if a = (gTwoRow k).2.1.2 then g (gTwoRow k).2.1.1 else 0)) := by
  have h (u v : Fin 7) : ∑ m, (if a = u ∧ m = v then (1 : ℤ) else 0) * g m =
      if a = u then g v else 0 := by
    by_cases hu : a = u <;> simp [hu]
  simp only [gTwoBasisZ, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, h]

/-- An alternating function of three indices vanishes if it does on increasing ones. -/
theorem eq_zero_of_alternating {f : Fin 7 → Fin 7 → Fin 7 → ℤ}
    (h1 : ∀ i a b, f a i b = -f i a b) (h2 : ∀ i a b, f i b a = -f i a b)
    (h : ∀ i a b, i < a → a < b → f i a b = 0) (i a b : Fin 7) : f i a b = 0 := by
  have h3 (i a b : Fin 7) (hab : a < b) : f i a b = 0 := by
    rcases lt_trichotomy i a with hi | rfl | hi
    · exact h i a b hi hab
    · have := h1 i i b
      omega
    · rcases lt_trichotomy i b with hb | rfl | hb
      · rw [h1 a i b, h a i b hi hb, neg_zero]
      · have h4 := h2 a i i
        rw [h1 a i i]
        omega
      · rw [h1 a i b, h2 a b i, h a b i hab hb, neg_zero, neg_zero]
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact h3 i a b hab
  · have := h2 i a a
    omega
  · rw [h2 i b a, h3 i b a hab, neg_zero]

/-- The basis matrices are derivations of the cross product. -/
theorem gTwoBasisZ_mul_sub (k : Fin 14) (i a b : Fin 7) :
    ∑ m, gTwoBasisZ k a m * octL i m b - ∑ m, octL i a m * gTwoBasisZ k m b =
      ∑ m, gTwoBasisZ k m i * octL m a b := by
  have e1 (a i b : Fin 7) : ∑ m, octL i a m * gTwoBasisZ k m b =
      -∑ m, gTwoBasisZ k b m * octL i a m := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [gTwoBasisZ_transpose k b m]; ring
  have e2 : ∑ m, gTwoBasisZ k m i * octL m a b = -∑ m, gTwoBasisZ k i m * octL m a b := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [gTwoBasisZ_transpose k i m]; ring
  suffices ∑ m, gTwoBasisZ k a m * octL i m b + ∑ m, gTwoBasisZ k b m * octL i a m +
      ∑ m, gTwoBasisZ k i m * octL m a b = 0 by
    rw [e1, e2]
    linear_combination this
  refine eq_zero_of_alternating (f := fun i a b => ∑ m, gTwoBasisZ k a m * octL i m b +
    ∑ m, gTwoBasisZ k b m * octL i a m + ∑ m, gTwoBasisZ k i m * octL m a b) ?_ ?_ ?_ i a b
  · intro i a b
    simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [octL_swap i a m, octL_swap a m b, octL_swap m i b]
    ring
  · intro i a b
    simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [octL_transpose i m a, octL_transpose i b m, octL_transpose m a b]
    ring
  · simp only [sum_gTwoBasisZ_mul]
    clear e1 e2 i a b
    revert k
    decide +kernel

/-- Each `D(e_p, e_q)` is the combination of the basis matrices given by its coordinates. -/
theorem octD_eq_sum_gTwoBasisZ (p q a b : Fin 7) :
    octD p q a b = ∑ k, octD p q (gTwoRow k).1.1 (gTwoRow k).1.2 * gTwoBasisZ k a b := by
  let k₀ (j : Fin 7) : Fin 14 := ⟨2 * j.val, by omega⟩
  let k₁ (j : Fin 7) : Fin 14 := ⟨2 * j.val + 1, by omega⟩
  have h1 : ∀ p q j : Fin 7, p < q →
      octD p q (gTwoRow (k₀ j)).2.1.1 (gTwoRow (k₀ j)).2.1.2 =
        octD p q (gTwoRow (k₀ j)).1.1 (gTwoRow (k₀ j)).1.2 * (gTwoRow (k₀ j)).2.2 +
          octD p q (gTwoRow (k₁ j)).1.1 (gTwoRow (k₁ j)).1.2 * (gTwoRow (k₁ j)).2.2 := by
    simp only [octD, Fin.sum_univ_seven]
    decide +kernel
  have h2 : ∀ (j : Fin 7) (k : Fin 14),
      gTwoBasisZ k (gTwoRow (k₀ j)).2.1.1 (gTwoRow (k₀ j)).2.1.2 =
        if k = k₀ j ∨ k = k₁ j then (gTwoRow k).2.2 else 0 := by
    decide +kernel
  have h3 : ∀ a b : Fin 7, a < b →
      (∃ j, (gTwoRow j).1 = (a, b)) ∨ ∃ j, (gTwoRow (k₀ j)).2.1 = (a, b) := by
    decide +kernel
  have h4 (p q a b : Fin 7) (hpq : p < q) (hab : a < b) :
      octD p q a b = ∑ k, octD p q (gTwoRow k).1.1 (gTwoRow k).1.2 * gTwoBasisZ k a b := by
    rcases h3 a b hab with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨rfl, rfl⟩ : a = (gTwoRow j).1.1 ∧ b = (gTwoRow j).1.2 := by simp [hj]
      simp [gTwoBasisZ_coord]
    · obtain ⟨rfl, rfl⟩ : a = (gTwoRow (k₀ j)).2.1.1 ∧ b = (gTwoRow (k₀ j)).2.1.2 := by
        simp [hj]
      have hk : k₀ j ≠ k₁ j := fun h => by simp [k₀, k₁] at h
      simp only [h1 p q j hpq, h2]
      rw [Finset.sum_eq_add (k₀ j) (k₁ j) hk (fun k _ hk => by simp [hk.1, hk.2]) (by simp)
        (by simp)]
      simp
  have h5 (p q a b : Fin 7) (hpq : p < q) :
      octD p q a b = ∑ k, octD p q (gTwoRow k).1.1 (gTwoRow k).1.2 * gTwoBasisZ k a b := by
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact h4 p q a b hpq hab
    · have h (k : Fin 14) : gTwoBasisZ k a a = 0 := by
        have := gTwoBasisZ_transpose k a a
        omega
      have h' := octD_transpose p q a a
      simp only [h, mul_zero, Finset.sum_const_zero]
      omega
    · rw [octD_transpose p q b a, h4 p q b a hpq hab, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [gTwoBasisZ_transpose k b a, mul_neg]
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · exact h5 p q a b hpq
  · have h (a b : Fin 7) : octD p p a b = 0 := by
      have := octD_swap p p a b
      omega
    simp only [h, zero_mul, Finset.sum_const_zero]
  · rw [octD_swap q p, h5 q p a b hpq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [octD_swap q p, neg_mul]

/-- The matrices `D(e_p, e_q)` are derivations of the cross product:
`[D(e_p, e_q), L_i] = Σ_m D(e_p, e_q)_{m i} L_m`. -/
theorem octD_mul_sub (p q i a b : Fin 7) :
    ∑ m, octD p q a m * octL i m b - ∑ m, octL i a m * octD p q m b =
      ∑ m, octD p q m i * octL m a b := by
  have e (a : Fin 7) (g : Fin 7 → ℤ) : ∑ m, octD p q a m * g m =
      ∑ k, octD p q (gTwoRow k).1.1 (gTwoRow k).1.2 * ∑ m, gTwoBasisZ k a m * g m := by
    simp only [octD_eq_sum_gTwoBasisZ p q a, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have e' (b : Fin 7) (g : Fin 7 → ℤ) : ∑ m, g m * octD p q m b =
      ∑ k, octD p q (gTwoRow k).1.1 (gTwoRow k).1.2 * ∑ m, g m * gTwoBasisZ k m b := by
    simp only [fun m => octD_eq_sum_gTwoBasisZ p q m b, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => mul_left_comm _ _ _
  have e'' : ∑ m, octD p q m i * octL m a b = ∑ m, octL m a b * octD p q m i :=
    Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [e, e', e'', e', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, gTwoBasisZ_mul_sub]
  exact congrArg _ (Finset.sum_congr rfl fun m _ => mul_comm _ _)

end LieSuperalgebraB
