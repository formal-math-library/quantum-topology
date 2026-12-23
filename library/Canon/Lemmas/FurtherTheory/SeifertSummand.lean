/-
The summand of the surgery sum of a Seifert manifold: symmetry, period and Weyl sums.
-/
import Canon.Lemmas.ChernSimons.SurgerySplitting.Integrand
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith

/-!
# The summand of the surgery sum

The summand is symmetric in the coordinates, is quasi-periodic of period `l P` for every `H`, and
is a product of Weyl sums, hence a signed sum of the functions `f(β, x)` of the contour argument.

## Main results

* `FurtherTheory.seifertSurgerySummand_comp_perm`
* `FurtherTheory.seifertSurgerySummand_add_period`
* `FurtherTheory.even_period_parity`
* `FurtherTheory.weylSum_eq_prod_sin`
-/

noncomputable section

open Finset
open scoped Real

namespace FurtherTheory

open ChernSimons

variable {n N : ℕ}

/-- The factor of the pair of weights at distance `u` in the summand. -/
def pairFactor (l : ℕ) (p : Fin n → ℕ) (u : ℂ) : ℂ :=
  (∏ m, -2 * Complex.I * Complex.sin (π * u / ((l : ℂ) * (p m : ℂ)))) /
    Complex.sin (π * u / (l : ℂ)) ^ ((n : ℤ) - 2)

/-- The summand is a Gaussian times one factor for each pair. -/
theorem seifertSurgerySummand_eq_pairs (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (x : Fin N → ℂ) :
    seifertSurgerySummand k p q x =
      Complex.exp (-(π * Complex.I * (seifertH p q : ℂ) * ∑ i, x i ^ 2) /
          (((k + N : ℕ) : ℂ) * ((∏ m, p m : ℕ) : ℂ))) *
        ∏ i, ∏ j ∈ Ioi i, pairFactor (k + N) p (x i - x j) :=
  rfl

/-- The factor of a pair is even. -/
theorem pairFactor_neg (l : ℕ) (p : Fin n → ℕ) (u : ℂ) :
    pairFactor l p (-u) = pairFactor l p u := by
  have h : ∀ c : ℂ, Complex.sin (π * -u / c) = -1 * Complex.sin (π * u / c) := fun c => by
    rw [mul_neg, neg_div, Complex.sin_neg, neg_one_mul]
  simp only [pairFactor, h, mul_zpow, mul_left_comm _ (-1 : ℂ), prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin]
  rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast]
  norm_num [mul_div_mul_left]

/-- The factor of a pair has period `l P` up to a sign. -/
theorem pairFactor_add_period {l : ℕ} (hl : l ≠ 0) (p : Fin n → ℕ) (hp : ∀ m, p m ≠ 0) (u : ℂ) :
    pairFactor l p (u + ((l * ∏ m, p m : ℕ) : ℂ)) =
      (-1) ^ ((∑ m, (∏ m', p m') / p m) + n * ∏ m, p m) * pairFactor l p u := by
  set P := ∏ m, p m with hP
  have hlc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have hnum : ∀ m, Complex.sin (π * (u + ((l * P : ℕ) : ℂ)) / ((l : ℂ) * (p m : ℂ))) =
      (-1) ^ (P / p m) * Complex.sin (π * u / ((l : ℂ) * (p m : ℂ))) := fun m => by
    have hd : ((P / p m : ℕ) : ℂ) * (p m : ℂ) = (P : ℂ) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (hP ▸ dvd_prod_of_mem p (mem_univ m))]
    have hpc : (p m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp m)
    rw [← Complex.sin_antiperiodic.add_nat_mul_eq]
    congr 1
    push_cast
    field_simp
    linear_combination -(l : ℂ) * hd
  have hden : Complex.sin (π * (u + ((l * P : ℕ) : ℂ)) / (l : ℂ)) =
      (-1) ^ P * Complex.sin (π * u / (l : ℂ)) := by
    rw [← Complex.sin_antiperiodic.add_nat_mul_eq]
    congr 1
    push_cast
    field_simp
  have hsign : ((-1 : ℂ) ^ P) ^ ((n : ℤ) - 2) = (-1) ^ (n * P) := by
    rw [zpow_sub₀ (pow_ne_zero _ (by norm_num)), zpow_natCast, ← pow_mul, mul_comm P n,
      zpow_ofNat, ← pow_mul, mul_comm P 2, (even_two_mul P).neg_one_pow, div_one]
  simp only [pairFactor, hnum, hden, mul_zpow, hsign, mul_left_comm _ ((-1 : ℂ) ^ _),
    prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [mul_div_mul_comm, pow_add]
  congr 1
  rw [div_eq_mul_inv, ← inv_pow, inv_neg_one]

/-- A product of a symmetric function over the pairs does not see a permutation. -/
theorem prod_pairs_comp_perm {M : Type*} [CommMonoid M] (G : Fin N → Fin N → M)
    (hG : ∀ i j, G i j = G j i) (σ : Equiv.Perm (Fin N)) :
    ∏ i, ∏ j ∈ Ioi i, G (σ i) (σ j) = ∏ i, ∏ j ∈ Ioi i, G i j := by
  rw [Finset.prod_sigma', Finset.prod_sigma']
  let f : Equiv.Perm (Fin N) → (Σ _ : Fin N, Fin N) → Σ _ : Fin N, Fin N := fun τ x =>
    if τ x.1 < τ x.2 then ⟨τ x.1, τ x.2⟩ else ⟨τ x.2, τ x.1⟩
  have hmem : ∀ τ, ∀ x ∈ (univ : Finset (Fin N)).sigma fun i => Ioi i,
      f τ x ∈ (univ : Finset (Fin N)).sigma fun i => Ioi i := by
    intro τ x hx
    simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hx
    simp only [f]
    split_ifs with h
    · simpa using h
    · simpa using lt_of_le_of_ne (not_lt.1 h) (τ.injective.ne hx.ne').symm.symm
  have hinv : ∀ τ : Equiv.Perm (Fin N), ∀ x ∈ (univ : Finset (Fin N)).sigma fun i => Ioi i,
      f τ.symm (f τ x) = x := by
    intro τ x hx
    simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hx
    simp only [f]
    by_cases h : τ x.1 < τ x.2
    · simp [h, hx]
    · simp [h, not_lt.2 hx.le]
  refine Finset.prod_bij' (fun x _ => f σ x) (fun x _ => f σ.symm x) (hmem σ) (hmem σ.symm)
    (hinv σ) (fun x hx => by simpa using hinv σ.symm x hx) fun x _ => ?_
  simp only [f]
  split_ifs
  · rfl
  · exact hG _ _

/-- The summand is invariant under the Weyl group. -/
theorem seifertSurgerySummand_comp_perm (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → ℂ) :
    seifertSurgerySummand k p q (x ∘ σ) = seifertSurgerySummand k p q x := by
  simp only [seifertSurgerySummand_eq_pairs, Function.comp_apply]
  rw [Equiv.sum_comp σ fun i => x i ^ 2]
  congr 1
  exact prod_pairs_comp_perm (fun i j => pairFactor (k + N) p (x i - x j))
    (fun i j => by rw [← pairFactor_neg, neg_sub]) σ

/-- In each coordinate the summand has period `L = l P` up to an exponential and a sign. -/
theorem seifertSurgerySummand_add_period (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hl : k + N ≠ 0) (hp : ∀ m, p m ≠ 0) (d : ℤ) (x : Fin N → ℂ) (j : Fin N) (z : ℂ) :
    seifertSurgerySummand k p q
        (Function.update x j (z + (((k + N) * ∏ m, p m : ℕ) : ℂ))) =
      (-1) ^ (seifertH p q * (d + (((k + N) * ∏ m, p m : ℕ) : ℤ)) +
          ((N - 1 : ℕ) : ℤ) * (((∑ m, (∏ m', p m') / p m) + n * ∏ m, p m : ℕ) : ℤ)) *
        Complex.exp (-(2 * π * Complex.I * (seifertH p q : ℂ) * (z - (d : ℂ) / 2))) *
          seifertSurgerySummand k p q (Function.update x j z) := by
  set τ := (∑ m, (∏ m', p m') / p m) + n * ∏ m, p m with hτ
  set L : ℂ := (((k + N) * ∏ m, p m : ℕ) : ℂ) with hL
  set ε : ℂ := (-1) ^ τ with hε
  have hLne : L ≠ 0 :=
    Nat.cast_ne_zero.2 (mul_ne_zero hl (prod_ne_zero_iff.2 fun m _ => hp m))
  have hLl : ((k + N : ℕ) : ℂ) * ((∏ m, p m : ℕ) : ℂ) = L := by rw [hL, Nat.cast_mul]
  have hpair : ∀ i, ∀ i' ∈ Ioi i,
      pairFactor (k + N) p
          (Function.update x j (z + L) i - Function.update x j (z + L) i') =
        (if i = j ∨ i' = j then ε else 1) *
          pairFactor (k + N) p (Function.update x j z i - Function.update x j z i') := by
    intro i i' hi'
    have hne : i ≠ i' := ne_of_lt (mem_Ioi.1 hi')
    by_cases hij : i = j
    · subst hij
      rw [if_pos (Or.inl rfl)]
      simp only [Function.update_self, Function.update_of_ne hne.symm]
      rw [add_sub_right_comm, pairFactor_add_period hl p hp]
    by_cases hij' : i' = j
    · subst hij'
      rw [if_pos (Or.inr rfl)]
      simp only [Function.update_self, Function.update_of_ne hne]
      rw [← pairFactor_neg, neg_sub, add_sub_right_comm, pairFactor_add_period hl p hp,
        ← pairFactor_neg _ _ (x i - z), neg_sub]
    rw [if_neg (by tauto), one_mul]
    simp only [Function.update_of_ne hij, Function.update_of_ne hij']
  simp only [seifertSurgerySummand_eq_pairs, hLl]
  rw [prod_congr rfl fun i _ => prod_congr rfl (hpair i)]
  simp only [prod_mul_distrib, prod_ite, prod_const_one, mul_one, prod_const,
    prod_pow_eq_pow_sum, SurgerySplitting.sum_pairs_containing]
  have hexp : ∀ m : ℤ, (-1 : ℂ) ^ m = Complex.exp ((m : ℂ) * (π * Complex.I)) := fun m => by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  rw [hε, ← pow_mul, ← zpow_natCast, hexp, hexp, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  refine Complex.exp_eq_exp_iff_exists_int.2
      ⟨-seifertH p q * (d + (((k + N) * ∏ m, p m : ℕ) : ℤ)), ?_⟩
  have hupd : ∀ w : ℂ, ∑ i, Function.update x j w i ^ 2 =
      w ^ 2 + ∑ i ∈ univ.erase j, x i ^ 2 := fun w => by
    rw [← add_sum_erase _ _ (mem_univ j), Function.update_self]
    exact congrArg _ (sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)])
  simp only [hupd, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_neg, ← hL, Nat.cast_mul τ]
  field_simp
  ring

/-- Twice the translation, mod `2`, from `ℤ^N` to the weights `ρ + Λ` of `U(N)` turned by
`(k + 1) c / 2`: `N - 1` for `c = 0` or odd `k`, since `2 ρ_i ≡ N - 1`. -/
def weightShift (N k : ℕ) (c : ℤ) : ℤ :=
  ((N : ℤ) - 1 + ((k : ℤ) + 1) * c) % 2

/-- For pairwise coprime orders and numerators prime to them the translate of the surgery sum is
one on which the summand has its period. -/
theorem even_period_parity (N k : ℕ) (hN : 1 ≤ N) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (hcop : Pairwise fun i j => Nat.Coprime (p i) (p j))
    (hq : ∀ j, IsCoprime (q j) (p j : ℤ)) :
    Even (seifertH p q * (weightShift N k (seifertH p q * ((∏ m, p m : ℕ) : ℤ)) +
        (((k + N) * ∏ m, p m : ℕ) : ℤ)) +
      ((N - 1 : ℕ) : ℤ) * (((∑ m, (∏ m', p m') / p m) + n * ∏ m, p m : ℕ) : ℤ)) := by
  rw [← ZMod.intCast_eq_zero_iff_even]
  set P : ℕ := ∏ m, p m with hP
  set τ : ℕ := (∑ m, P / p m) + n * P with hτ
  have key : (seifertH p q : ZMod 2) + (seifertH p q : ZMod 2) * (P : ZMod 2) +
      (τ : ZMod 2) = 0 := by
    have hH : (seifertH p q : ZMod 2) = ∑ m, (q m : ZMod 2) * ((P / p m : ℕ) : ZMod 2) := by
      rw [seifertH, Int.cast_sum]
      exact sum_congr rfl fun m _ => by rw [Int.cast_mul, Int.cast_natCast]
    rw [hτ]
    push_cast
    by_cases hall : ∀ m, Odd (p m)
    · have hPodd : Odd P :=
        Finset.prod_induction p Odd (fun _ _ => Odd.mul) odd_one fun m _ => hall m
      have h1 : (P : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.2 hPodd
      rw [sum_congr rfl fun m _ => ZMod.natCast_eq_one_iff_odd.2 (Odd.of_dvd_nat hPodd
        (Nat.div_dvd_of_dvd (dvd_prod_of_mem p (mem_univ m))))]
      simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_one, mul_one]
      generalize (seifertH p q : ZMod 2) = a, (n : ZMod 2) = b
      revert a b
      decide
    obtain ⟨m₀, hm₀⟩ := not_forall.1 hall
    have hev : Even (p m₀) := Nat.not_odd_iff_even.1 hm₀
    have hP0 : (P : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.2
      ((even_iff_two_dvd.1 hev).trans (dvd_prod_of_mem p (mem_univ m₀)) |> even_iff_two_dvd.2)
    have hzero : ∀ m, m ≠ m₀ → ((P / p m : ℕ) : ZMod 2) = 0 := fun m hm => by
      rw [ZMod.natCast_eq_zero_iff_even, hP, ← mul_prod_erase univ p (mem_univ m),
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (hp m))]
      exact (even_iff_two_dvd.1 hev).trans (dvd_prod_of_mem p (by simp [Ne.symm hm])) |>
        even_iff_two_dvd.2
    have hone : ((P / p m₀ : ℕ) : ZMod 2) = 1 := by
      rw [ZMod.natCast_eq_one_iff_odd, hP, ← mul_prod_erase univ p (mem_univ m₀),
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (hp m₀))]
      refine Finset.prod_induction p Odd (fun _ _ => Odd.mul) odd_one fun m hm => ?_
      rcases Nat.even_or_odd (p m) with h | h
      · exact absurd (Nat.dvd_gcd (even_iff_two_dvd.1 h) (even_iff_two_dvd.1 hev))
          (by rw [(hcop (ne_of_mem_erase hm)).gcd_eq_one]; decide)
      · exact h
    have hqodd : (q m₀ : ZMod 2) = 1 := by
      have h2 : Odd (q m₀) := by
        rcases Int.even_or_odd (q m₀) with h | h
        · exact absurd ((hq m₀).isUnit_of_dvd' (even_iff_two_dvd.1 h)
            (by exact_mod_cast even_iff_two_dvd.1 hev)) (by decide)
        · exact h
      obtain ⟨e, he⟩ := h2
      rw [he]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; simp
    rw [hH, Fintype.sum_eq_single m₀ (fun m hm => by rw [hzero m hm, mul_zero]),
      Fintype.sum_eq_single m₀ hzero, hone, hqodd, hP0]
    generalize (n : ZMod 2) = b
    revert b
    decide
  have hd : (weightShift N k (seifertH p q * (P : ℤ)) : ZMod 2) =
      (N : ZMod 2) - 1 + ((k : ZMod 2) + 1) * ((seifertH p q : ZMod 2) * (P : ZMod 2)) := by
    rw [weightShift, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ZMod.intCast_mod]
    push_cast
    ring
  push_cast [Nat.cast_sub hN]
  rw [hd]
  generalize (seifertH p q : ZMod 2) = h, (k : ZMod 2) = a, (N : ZMod 2) = b, (P : ZMod 2) = c,
    (τ : ZMod 2) = d at key ⊢
  revert key
  revert h a b c d
  decide

/-- For `H = ± 1` the translate does not depend on the sign. -/
theorem weightShift_seifertH_mul (N k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hH : seifertH p q = 1 ∨ seifertH p q = -1) :
    weightShift N k (seifertH p q * ((∏ j, p j : ℕ) : ℤ)) =
      weightShift N k (∏ j, p j : ℕ) := by
  rcases hH with h | h <;> rw [h]
  · rw [one_mul]
  · rw [weightShift, weightShift, show (N : ℤ) - 1 + ((k : ℤ) + 1) * (-1 * ((∏ j, p j : ℕ) : ℤ)) =
      (N : ℤ) - 1 + ((k : ℤ) + 1) * ((∏ j, p j : ℕ) : ℤ) +
        2 * -(((k : ℤ) + 1) * ((∏ j, p j : ℕ) : ℤ)) by ring, Int.add_mul_emod_self_left]

/-- The parity behind the period of the summand, for `H = ± 1`. -/
theorem even_weightShift_add_pairs (hN : 1 ≤ N) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (hcop : Pairwise fun i j => Nat.Coprime (p i) (p j))
    (hq : ∀ j, IsCoprime (q j) (p j : ℤ)) (hH : seifertH p q = 1 ∨ seifertH p q = -1) :
    Even ((((k + N) * ∏ m, p m : ℕ) : ℤ) + weightShift N k (∏ m, p m : ℕ) +
      ((N - 1 : ℕ) : ℤ) * (((∑ m, (∏ m', p m') / p m) + n * ∏ m, p m : ℕ) : ℤ)) := by
  obtain ⟨e, he⟩ := even_period_parity N k hN p q hp hcop hq
  rw [weightShift_seifertH_mul N k p q hH] at he
  rcases hH with h | h <;> rw [h] at he
  · exact ⟨e, by linear_combination he⟩
  · exact ⟨e + (((k + N) * ∏ m, p m : ℕ) : ℤ) + weightShift N k (∏ m, p m : ℕ), by
      linear_combination he⟩

/-- The `ρ` of `U(N)` for the positive roots `e_i - e_j`, `i < j`. -/
def rootHalfSum (N : ℕ) (i : Fin N) : ℂ :=
  ((N : ℂ) - 1) / 2 - (i : ℕ)

/-- In the sum over the pairs each term occurs `N - 1` times. -/
theorem sum_pairs_add (a : Fin N → ℂ) :
    ∑ i : Fin N, ∑ j ∈ Ioi i, (a i + a j) = ((N : ℂ) - 1) * ∑ i, a i := by
  have h : ∑ i : Fin N, ∑ j ∈ Ioi i, a j = ∑ j : Fin N, ((Iio j).card : ℂ) * a j := by
    rw [Finset.sum_comm' (s' := fun j => Iio j) (t' := univ) (by simp)]
    simp
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, h]
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_mul, Fin.card_Ioi, Fin.card_Iio]
  congr 1
  have := i.isLt
  rw [← Nat.cast_add, show N - 1 - (i : ℕ) + i = N - 1 by omega, Nat.cast_sub (by omega),
    Nat.cast_one]

/-- The Weyl sum of `exp (-2πi β · w ρ / M)` is the product of its sines over the positive
roots. -/
theorem weylSum_eq_prod_sin (M : ℂ) (β : Fin N → ℂ) :
    ∑ w : Equiv.Perm (Fin N), ((Equiv.Perm.sign w : ℤ) : ℂ) *
        Complex.exp (-(2 * π * Complex.I * ∑ i, β i * rootHalfSum N (w i)) / M) =
      ∏ i, ∏ j ∈ Ioi i, -2 * Complex.I * Complex.sin (π * (β i - β j) / M) := by
  set a : Fin N → ℂ := fun i => π * Complex.I * β i / M with ha
  set y : Fin N → ℂ := fun i => Complex.exp (2 * a i) with hy
  have hentry : ∀ i v : Fin N, Complex.exp (-(2 * π * Complex.I * (β i * rootHalfSum N v)) / M) =
      Complex.exp (-(((N : ℂ) - 1) * a i)) * y i ^ (v : ℕ) := fun i v => by
    rw [hy, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    simp only [ha, rootHalfSum]
    ring
  calc _ = (Matrix.of fun i v : Fin N =>
        Complex.exp (-(((N : ℂ) - 1) * a i)) * Matrix.vandermonde y i v).det := by
        rw [← Matrix.det_transpose, Matrix.det_apply']
        refine sum_congr rfl fun w _ => congrArg _ ?_
        simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.vandermonde_apply, ← hentry,
          ← Complex.exp_sum]
        congr 1
        rw [mul_sum, ← sum_neg_distrib, sum_div]
    _ = (∏ i, Complex.exp (-(((N : ℂ) - 1) * a i))) * ∏ i, ∏ j ∈ Ioi i, (y j - y i) := by
        rw [← Matrix.det_vandermonde]
        exact Matrix.det_mul_column _ _
    _ = _ := by
        have hdiff : ∀ i j : Fin N, y j - y i = Complex.exp (a i + a j) *
            (-2 * Complex.I * Complex.sin (π * (β i - β j) / M)) := fun i j => by
          rw [Complex.sin, hy, Complex.exp_add]
          simp only [two_mul, Complex.exp_add]
          rw [show -(π * (β i - β j) / M) * Complex.I = a j - a i by simp only [ha]; ring,
            show π * (β i - β j) / M * Complex.I = a i - a j by simp only [ha]; ring,
            Complex.exp_sub, Complex.exp_sub]
          field_simp
          linear_combination (Complex.exp (a j) ^ 2 - Complex.exp (a i) ^ 2) * Complex.I_sq
        simp only [hdiff, prod_mul_distrib, ← Complex.exp_sum, sum_pairs_add]
        rw [← mul_assoc, ← Complex.exp_add, sum_neg_distrib, ← mul_sum,
          neg_add_cancel, Complex.exp_zero, one_mul]

end FurtherTheory

end
