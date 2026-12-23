import Canon.ColoredJones.Braid
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Algebra.Field.GeomSum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Kashaev's equations and the braiding of quantum `sl₂` at a root of unity

Murakami and Murakami show that Kashaev's R-matrix for the integer `N` is conjugate, up to a
scalar, to the R-matrix of the `N`-dimensional representation of quantum `sl₂` at the root of
unity `exp (2πi/N)`; this is why Kashaev's invariant is a value of the coloured Jones polynomial.
This file proves that conjugation in a form that does not look at the formula for Kashaev's
matrix.  A family `e a b c d` of numbers, periodic modulo `N` in `a` and `b`, is called a
solution of Kashaev's equations when it satisfies two first-order `q`-difference equations, one
in `b` and one in `a`, and one normalisation (`Kashaev.IsKashaevEntry`).  For such a family the
double sums `∑_{a,b} e a b c d q^{a(i+1) + b(j+1)}` (a discrete Fourier transform in the lower
indices) obey a two-term recursion in `i`; the entries of the braiding matrix `B₊(N, N)` of the
coloured Jones polynomial at `T = z`, `z` a primitive `4N`-th root of unity with `q = z⁻⁴`,
transformed in the upper indices, obey the same recursion with the same start.  Hence a matrix
`R` with entries `e` satisfies `R A = z^{N² - 2N - 3} A B₊`, where `A` is the tensor product of
two Fourier matrices twisted by diagonal matrices.

## Main results

* `Kashaev.IsKashaevEntry`: Kashaev's equations.
* `Kashaev.siteGauge z N p`, `Kashaev.siteGaugeInv z N p`: the change of basis at the tensor
  factor number `p`, and its inverse.
* `Kashaev.IsKashaevEntry.mul_siteGauge`: the conjugation (Murakami–Murakami, Proposition 4.2).
* `Kashaev.siteGaugeInv_mul_siteGauge`, `Kashaev.siteGauge_mul_siteGaugeInv`: Fourier inversion.
* `Kashaev.shift_mul_siteGauge`: the change of basis diagonalises the cyclic shift
  (Murakami–Murakami, Lemma 4.6).
-/

namespace Kashaev

open Finset LaurentPolynomial

section Cyclic

variable {M : Type*} [AddCommMonoid M]

/-- A sum of a periodic function over one period does not change when the argument is shifted
up by one. -/
theorem sum_range_periodic_succ (N : ℕ) (f : ℤ → M) (hf : Function.Periodic f (N : ℤ)) :
    ∑ n ∈ range N, f ((n : ℤ) + 1) = ∑ n ∈ range N, f n := by
  rcases N with _ | N
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have h : f (((N : ℕ) : ℤ) + 1) = f ((0 : ℕ) : ℤ) := by
      have := hf 0
      simpa using this
    rw [h, add_comm]
    simp [add_comm]

/-- A sum of a periodic function over one period does not change when the argument is shifted
down by one. -/
theorem sum_range_periodic_pred (N : ℕ) (f : ℤ → M) (hf : Function.Periodic f (N : ℤ)) :
    ∑ n ∈ range N, f ((n : ℤ) - 1) = ∑ n ∈ range N, f n := by
  have h := sum_range_periodic_succ N (fun t => f (t - 1)) (fun t => by
    show f (t + N - 1) = f (t - 1)
    have := hf (t - 1)
    rw [← this]
    congr 1
    ring)
  simp only [add_sub_cancel_right] at h
  exact h.symm

/-- A sum over one period of a periodic function that vanishes outside one residue class is
the value of the function on that class. -/
theorem sum_range_periodic_eq_single {N : ℕ} (hN : N ≠ 0) (f : ℤ → M)
    (hf : Function.Periodic f (N : ℤ)) (t₀ : ℤ)
    (h0 : ∀ t : ℤ, ¬ t ≡ t₀ [ZMOD N] → f t = 0) :
    ∑ n ∈ range N, f n = f t₀ := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  set r := (t₀ % N).toNat with hr
  have hr1 : (r : ℤ) = t₀ % N := by
    rw [hr, Int.toNat_of_nonneg (Int.emod_nonneg _ hN'.ne')]
  have hr2 : r < N := by
    have := Int.emod_lt_of_pos t₀ hN'
    omega
  have hfr : f r = f t₀ := by
    have h1 : t₀ = r + (t₀ / N) * N := by
      rw [hr1]
      have := Int.emod_add_mul_ediv t₀ N
      linarith [mul_comm (t₀ / N) (N : ℤ)]
    have h2 := (hf.int_mul (t₀ / N)) r
    simp only [Int.cast_id] at h2
    rw [← h1] at h2
    exact h2.symm
  rw [Finset.sum_eq_single r, hfr]
  · intro n hn hnr
    apply h0
    intro hcon
    apply hnr
    have h3 : (n : ℤ) % N = t₀ % N := hcon
    have h4 : (n : ℤ) % N = n :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast Finset.mem_range.mp hn)
    omega
  · intro h
    exact absurd (Finset.mem_range.mpr hr2) h

end Cyclic

variable {K : Type*} [Field K]

/-- Kashaev's `q`-difference equations for a family `e a b c d` of numbers indexed by four
integers (standing for the entries `(R_K)^{cd}_{ab}` of Kashaev's R-matrix continued
periodically): periodicity in `a` and `b`, one equation for the step `b - 1 → b`, one for the
step `a - 1 → a`, and the value at `a = c`, `b = c + 1`. -/
structure IsKashaevEntry (q : K) (N : ℕ) (e : ℤ → ℤ → ℤ → ℤ → K) : Prop where
  periodic_fst : ∀ b c d, Function.Periodic (fun a => e a b c d) (N : ℤ)
  periodic_snd : ∀ a c d, Function.Periodic (fun b => e a b c d) (N : ℤ)
  snd_rel : ∀ a b c d, (1 - q ^ (b - a - 1)) * e a b c d =
    q ^ (d - a - 1) * (1 - q ^ (b - d - 1)) * e a (b - 1) c d
  fst_rel : ∀ a b c d, (1 - q ^ (b - a)) * e (a - 1) b c d =
    q ^ (b - c) * (1 - q ^ (c - a)) * e a b c d
  diag : ∀ c d, e c (c + 1) c d = q ^ (d - c)

/-- The double sum `∑_{a,b} e a b c d q^{a(i+1) + b(j+1)}` over one period. -/
def rowSum (q : K) (N : ℕ) (e : ℤ → ℤ → ℤ → ℤ → K) (c d i j : ℤ) : K :=
  ∑ a ∈ range N, ∑ b ∈ range N, e a b c d * q ^ ((a : ℤ) * (i + 1) + (b : ℤ) * (j + 1))

/-- Powers of an `N`-th root of unity depend only on the exponent modulo `N`. -/
theorem zpow_add_mul_self {q : K} {N : ℕ} (hq : q ^ N = 1) (x t : ℤ) :
    q ^ (x + t * N) = q ^ x := by
  rcases eq_or_ne q 0 with rfl | h0
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [zero_pow hN.ne'] at hq
      exact absurd hq zero_ne_one
  · rw [zpow_add₀ h0, show t * (N : ℤ) = N * t by ring, zpow_mul, zpow_natCast, hq, one_zpow,
      mul_one]

namespace IsKashaevEntry

variable {q : K} {N : ℕ} {e : ℤ → ℤ → ℤ → ℤ → K}

/-- The recursion in the first Fourier index. -/
theorem rowSum_succ (he : IsKashaevEntry q N e) (hq : IsPrimitiveRoot q N) (hN : N ≠ 0)
    (c d i j : ℤ) :
    rowSum q N e c d (i + 1) j =
      q ^ (j + d) * rowSum q N e c d i j + (q⁻¹ - q ^ j) * rowSum q N e c d i (j + 1) := by
  have hq0 : q ≠ 0 := hq.ne_zero hN
  have hqN : q ^ N = 1 := hq.pow_eq_one
  -- the telescoping term
  set Qf : ℤ → ℤ → K := fun a b =>
    e a b c d * q ^ (a * (i + 1) + b * (j + 1)) * (q ^ (b + j) - q ^ (j + d)) with hQf
  have hper : ∀ a, Function.Periodic (Qf a) (N : ℤ) := by
    intro a b
    show e a (b + N) c d * q ^ (a * (i + 1) + (b + N) * (j + 1)) * (q ^ (b + N + j) - q ^ (j + d))
      = e a b c d * q ^ (a * (i + 1) + b * (j + 1)) * (q ^ (b + j) - q ^ (j + d))
    have hp : e a (b + N) c d = e a b c d := he.periodic_snd a c d b
    rw [hp,
      show a * (i + 1) + (b + N) * (j + 1) = (a * (i + 1) + b * (j + 1)) + (j + 1) * N by ring,
      zpow_add_mul_self hqN, show b + N + j = (b + j) + 1 * N by ring, zpow_add_mul_self hqN]
  have hterm : ∀ a b : ℤ,
      e a b c d * q ^ (a * (i + 1 + 1) + b * (j + 1)) -
        q ^ (j + d) * (e a b c d * q ^ (a * (i + 1) + b * (j + 1))) -
        (q⁻¹ - q ^ j) * (e a b c d * q ^ (a * (i + 1) + b * (j + 1 + 1))) =
      Qf a b - Qf a (b - 1) := by
    intro a b
    have h1 := he.snd_rel a b c d
    simp only [hQf]
    have e1 : q ^ (a * (i + 1 + 1) + b * (j + 1)) = q ^ (a * (i + 1) + b * (j + 1)) * q ^ a := by
      rw [← zpow_add₀ hq0]; congr 1; ring
    have e2 : q ^ (a * (i + 1) + b * (j + 1 + 1)) = q ^ (a * (i + 1) + b * (j + 1)) * q ^ b := by
      rw [← zpow_add₀ hq0]; congr 1; ring
    have e3 : q ^ (a * (i + 1) + (b - 1) * (j + 1)) =
        q ^ (a * (i + 1) + b * (j + 1)) * (q ^ j)⁻¹ * q⁻¹ := by
      rw [← zpow_neg, ← zpow_neg_one, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
    rw [e1, e2, e3]
    simp only [zpow_add₀ hq0, zpow_sub₀ hq0, zpow_one] at h1 ⊢
    have ha : q ^ a ≠ 0 := zpow_ne_zero _ hq0
    have hb : q ^ b ≠ 0 := zpow_ne_zero _ hq0
    have hd : q ^ d ≠ 0 := zpow_ne_zero _ hq0
    have hj : q ^ j ≠ 0 := zpow_ne_zero _ hq0
    field_simp at h1 ⊢
    linear_combination h1
  have hsum : ∀ a : ℤ, ∑ b ∈ range N, (Qf a b - Qf a ((b : ℤ) - 1)) = 0 := by
    intro a
    rw [Finset.sum_sub_distrib, sum_range_periodic_pred N (Qf a) (hper a), sub_self]
  rw [← sub_eq_zero, ← sub_sub]
  unfold rowSum
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← hsum a]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact hterm a b

/-- The weighted column sums `∑_a q^a e a b c d` vanish unless `b ≡ c + 1`. -/
theorem colSum_mul (he : IsKashaevEntry q N e) (hq : IsPrimitiveRoot q N) (hN : N ≠ 0)
    (b c d : ℤ) :
    (q - q ^ (b - c)) * ∑ a ∈ range N, q ^ (a : ℤ) * e a b c d = 0 := by
  have hq0 : q ≠ 0 := hq.ne_zero hN
  have hqN : q ^ N = 1 := hq.pow_eq_one
  have hg : Function.Periodic (fun a : ℤ => q ^ a * e a b c d) (N : ℤ) := by
    intro a
    show q ^ (a + N) * e (a + N) b c d = q ^ a * e a b c d
    have hp : e (a + N) b c d = e a b c d := he.periodic_fst b c d a
    rw [hp, show a + (N : ℤ) = a + 1 * N by ring, zpow_add_mul_self hqN]
  have h1 := sum_range_periodic_pred N (fun a : ℤ => q ^ a * e a b c d) hg
  have h2 := sum_range_periodic_pred N (fun a : ℤ => e a b c d) (he.periodic_fst b c d)
  have h3 : ∀ a : ℤ, q * (q ^ (a - 1) * e (a - 1) b c d) - q ^ b * e (a - 1) b c d =
      q ^ (b - c) * (q ^ a * e a b c d) - q ^ b * e a b c d := by
    intro a
    have h := he.fst_rel a b c d
    simp only [zpow_sub₀ hq0, zpow_one] at h ⊢
    have ha : q ^ a ≠ 0 := zpow_ne_zero _ hq0
    have hc : q ^ c ≠ 0 := zpow_ne_zero _ hq0
    field_simp at h ⊢
    linear_combination h
  have h4 := Finset.sum_congr (rfl : range N = range N) (fun a _ => h3 (a : ℤ))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, h1, h2] at h4
  linear_combination h4

/-- The weighted column sums `∑_a q^a e a b c d` vanish unless `b ≡ c + 1` modulo `N`. -/
theorem colSum_eq_zero (he : IsKashaevEntry q N e) (hq : IsPrimitiveRoot q N) (hN : N ≠ 0)
    {b c : ℤ} (d : ℤ) (hb : ¬ b ≡ c + 1 [ZMOD N]) :
    ∑ a ∈ range N, q ^ (a : ℤ) * e a b c d = 0 := by
  have hq0 : q ≠ 0 := hq.ne_zero hN
  have h := he.colSum_mul hq hN b c d
  rcases mul_eq_zero.mp h with h1 | h1
  · exfalso
    apply hb
    have h2 : q ^ (b - c - 1) = 1 := by
      rw [zpow_sub₀ hq0, zpow_one, div_eq_one_iff_eq hq0]
      exact (sub_eq_zero.mp h1).symm
    have h3 := (hq.zpow_eq_one_iff_dvd _).mp h2
    exact (Int.modEq_iff_dvd.mpr (by
      obtain ⟨t, ht⟩ := h3
      exact ⟨-t, by linarith⟩))
  · exact h1

/-- In the column `b = c + 1` only the entry with `a ≡ c` is not zero. -/
theorem apply_eq_zero (he : IsKashaevEntry q N e) (hq : IsPrimitiveRoot q N) (hN : N ≠ 0)
    {a c : ℤ} (d : ℤ) (ha : ¬ a ≡ c [ZMOD N]) : e a (c + 1) c d = 0 := by
  have hq0 : q ≠ 0 := hq.ne_zero hN
  have key : ∀ t : ℕ, 1 ≤ t → t < N → e (c + t) (c + 1) c d = 0 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro h1N
      have h := he.fst_rel (c + 1) (c + 1) c d
      rw [sub_self, zpow_zero, sub_self, zero_mul] at h
      have h2 : q ^ (c + 1 - c) * (1 - q ^ (c - (c + 1))) ≠ 0 := by
        rw [show c + 1 - c = (1 : ℤ) by ring, show c - (c + 1) = (-1 : ℤ) by ring, zpow_one,
          zpow_neg_one]
        refine mul_ne_zero hq0 ?_
        intro h3
        have h4 : q = 1 := by
          have : q⁻¹ = 1 := (sub_eq_zero.mp h3).symm
          rw [inv_eq_one] at this
          exact this
        have := hq.pow_ne_one_of_pos_of_lt one_ne_zero h1N
        rw [pow_one] at this
        exact this h4
      have h5 := mul_eq_zero.mp h.symm
      rcases h5 with h5 | h5
      · exact absurd h5 h2
      · simpa using h5
    | succ t ht ih =>
      intro htN
      have h := he.fst_rel (c + (t + 1 : ℕ)) (c + 1) c d
      have e1 : c + ((t + 1 : ℕ) : ℤ) - 1 = c + (t : ℤ) := by push_cast; ring
      rw [e1, ih (by omega), mul_zero] at h
      have h2 : q ^ (c + 1 - c) * (1 - q ^ (c - (c + ((t + 1 : ℕ) : ℤ)))) ≠ 0 := by
        rw [show c + 1 - c = (1 : ℤ) by ring, zpow_one]
        refine mul_ne_zero hq0 ?_
        intro h3
        have h4 : q ^ (c - (c + ((t + 1 : ℕ) : ℤ))) = 1 := (sub_eq_zero.mp h3).symm
        have h5 := (hq.zpow_eq_one_iff_dvd _).mp h4
        obtain ⟨u, hu⟩ := h5
        have h6 : ((t + 1 : ℕ) : ℤ) = (N : ℤ) * (-u) := by linarith
        have h7 : (N : ℤ) ∣ ((t + 1 : ℕ) : ℤ) := ⟨-u, h6⟩
        have h8 : N ∣ t + 1 := by exact_mod_cast h7
        have := Nat.le_of_dvd (by omega) h8
        omega
      rcases mul_eq_zero.mp h.symm with h5 | h5
      · exact absurd h5 h2
      · exact h5
  have hN' : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  set t := ((a - c) % N).toNat with ht
  have ht1 : (t : ℤ) = (a - c) % N := by
    rw [ht, Int.toNat_of_nonneg (Int.emod_nonneg _ hN'.ne')]
  have ht2 : t < N := by
    have := Int.emod_lt_of_pos (a - c) hN'
    omega
  have ht3 : 1 ≤ t := by
    by_contra hcon
    have h0 : (a - c) % N = 0 := by omega
    apply ha
    exact Int.modEq_iff_dvd.mpr (by
      have := Int.dvd_of_emod_eq_zero h0
      obtain ⟨u, hu⟩ := this
      exact ⟨-u, by linarith⟩)
  have h1 : a = (c + t) + ((a - c) / N) * N := by
    rw [ht1]
    have := Int.emod_add_mul_ediv (a - c) N
    linarith [mul_comm ((a - c) / N) (N : ℤ)]
  have h2 := ((he.periodic_fst (c + 1) c d).int_mul ((a - c) / N)) (c + t)
  simp only [Int.cast_id] at h2
  rw [← h1] at h2
  rw [h2]
  exact key t ht3 ht2

/-- The weighted column sum `∑_a q^a e a (c + 1) c d` is `q^d`. -/
theorem colSum_succ (he : IsKashaevEntry q N e) (hq : IsPrimitiveRoot q N) (hN : N ≠ 0)
    (c d : ℤ) : ∑ a ∈ range N, q ^ (a : ℤ) * e a (c + 1) c d = q ^ d := by
  have hq0 : q ≠ 0 := hq.ne_zero hN
  have hqN : q ^ N = 1 := hq.pow_eq_one
  have hg : Function.Periodic (fun a : ℤ => q ^ a * e a (c + 1) c d) (N : ℤ) := by
    intro a
    show q ^ (a + N) * e (a + N) (c + 1) c d = q ^ a * e a (c + 1) c d
    have hp : e (a + N) (c + 1) c d = e a (c + 1) c d := he.periodic_fst (c + 1) c d a
    rw [hp, show a + (N : ℤ) = a + 1 * N by ring, zpow_add_mul_self hqN]
  rw [sum_range_periodic_eq_single hN (fun a : ℤ => q ^ a * e a (c + 1) c d) hg c]
  · rw [he.diag, ← zpow_add₀ hq0]
    congr 1
    ring
  · intro t ht
    rw [he.apply_eq_zero hq hN d ht, mul_zero]

/-- The base case: the row sums for the first Fourier index `0`. -/
theorem rowSum_zero (he : IsKashaevEntry q N e) (hq : IsPrimitiveRoot q N) (hN : N ≠ 0)
    (c d j : ℤ) : rowSum q N e c d 0 j = q ^ (1 + j + c * (j + 1) + d) := by
  have hq0 : q ≠ 0 := hq.ne_zero hN
  have hqN : q ^ N = 1 := hq.pow_eq_one
  unfold rowSum
  rw [Finset.sum_comm]
  have h1 : ∀ b : ℤ, ∑ a ∈ range N, e a b c d * q ^ ((a : ℤ) * (0 + 1) + b * (j + 1)) =
      q ^ (b * (j + 1)) * ∑ a ∈ range N, q ^ (a : ℤ) * e a b c d := by
    intro b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [zpow_add₀ hq0]
    ring_nf
  rw [Finset.sum_congr rfl fun (b : ℕ) _ => h1 (b : ℤ)]
  have hf : Function.Periodic
      (fun b : ℤ => q ^ (b * (j + 1)) * ∑ a ∈ range N, q ^ (a : ℤ) * e a b c d) (N : ℤ) := by
    intro b
    show q ^ ((b + N) * (j + 1)) * ∑ a ∈ range N, q ^ (a : ℤ) * e a (b + N) c d =
      q ^ (b * (j + 1)) * ∑ a ∈ range N, q ^ (a : ℤ) * e a b c d
    rw [show (b + N) * (j + 1) = b * (j + 1) + (j + 1) * N by ring, zpow_add_mul_self hqN]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hp : e a (b + N) c d = e a b c d := he.periodic_snd a c d b
    rw [hp]
  rw [sum_range_periodic_eq_single hN _ hf (c + 1)]
  · rw [he.colSum_succ hq hN, ← zpow_add₀ hq0]
    congr 1
    ring
  · intro t ht
    rw [he.colSum_eq_zero hq hN d ht, mul_zero]

end IsKashaevEntry



/-- The evaluation of Laurent polynomials with integer coefficients at a unit `z`. -/
noncomputable abbrev evalAt (z : Kˣ) : LaurentPolynomial ℤ →+* K :=
  LaurentPolynomial.eval₂ (Int.castRingHom K) z

/-- The number `z^{2x} - z^{-2x}`, the value at `T = z` of `{x} = v^x - v^{-x}`. -/
def braceAt (z : Kˣ) (x : ℤ) : K :=
  (z : K) ^ (2 * x) - (z : K) ^ (-(2 * x))

/-- The value of the monomial `T^n` at `T = z`. -/
theorem evalAt_T (z : Kˣ) (n : ℤ) : evalAt z (T n) = (z : K) ^ n := by
  rw [evalAt, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]

/-- The value of `{x} = v^x - v^{-x}` at `T = z`. -/
theorem evalAt_brace (z : Kˣ) (x : ℤ) : evalAt z (ColoredJones.brace x) = braceAt z x := by
  rw [ColoredJones.brace, map_sub, evalAt_T, evalAt_T, braceAt]

/-- The evaluation at `T = z` sends the unit `v = T²` to `z²`. -/
theorem map_v (z : Kˣ) :
    Units.map (evalAt z : LaurentPolynomial ℤ →* K) ColoredJones.v = z ^ 2 := by
  ext
  rw [Units.coe_map]
  show evalAt z (T 2) = _
  rw [evalAt_T, Units.val_pow_eq_pow_val]
  norm_cast

/-- The value at `T = z` of the coefficient `f₊` of the braiding matrix `B₊(N, N)`. -/
theorem evalAt_fPlus (z : Kˣ) (N a b k : ℕ) :
    evalAt z (ColoredJones.fPlus N N a b k) =
      (-1) ^ k * (z : K) ^ (-(((N : ℤ) - 1 - 2 * a) * ((N : ℤ) - 1 - 2 * b) + k * ((k : ℤ) - 1))) *
        QuantumGroup.qBinomial (z ^ 2) (b + k) k *
        ∏ t ∈ range k, braceAt z ((N : ℤ) - 1 + k - a - t) := by
  rw [ColoredJones.fPlus, map_mul, map_mul, map_mul, map_pow, map_neg, map_one, evalAt_T,
    QuantumGroup.map_qBinomial, map_v, ColoredJones.braceFactorial, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [evalAt_brace]

section Root

variable {z : Kˣ} {N : ℕ}

/-- A primitive `4N`-th root of unity has `2N`-th power `-1`. -/
theorem pow_two_mul_eq_neg_one (hz : IsPrimitiveRoot (z : K) (4 * N)) (hN : N ≠ 0) :
    (z : K) ^ (2 * N) = -1 := by
  have h1 : ((z : K) ^ (2 * N)) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * N * 2 = 4 * N by ring, hz.pow_eq_one]
  have h2 : (z : K) ^ (2 * N) ≠ 1 :=
    hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have h3 : ((z : K) ^ (2 * N) - 1) * ((z : K) ^ (2 * N) + 1) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (sub_eq_zero.mp h) h2
  · exact eq_neg_of_add_eq_zero_left h

/-- For `z^{2N} = -1`, raising the exponent by `2N` changes the sign of a power of `z`. -/
theorem zpow_two_mul_natCast_add (hz : (z : K) ^ (2 * N) = -1) (x : ℤ) :
    (z : K) ^ (2 * (N : ℤ) + x) = -(z : K) ^ x := by
  rw [zpow_add₀ z.ne_zero, show (2 * (N : ℤ)) = ((2 * N : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, hz]
  ring

/-- For `z^{2N} = -1`, lowering the exponent by `2N` changes the sign of a power of `z`. -/
theorem zpow_neg_two_mul_natCast_add (hz : (z : K) ^ (2 * N) = -1) (x : ℤ) :
    (z : K) ^ (-(2 * (N : ℤ)) + x) = -(z : K) ^ x := by
  rw [zpow_add₀ z.ne_zero, zpow_neg, show (2 * (N : ℤ)) = ((2 * N : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, hz]
  norm_num

/-- For `z^{2N} = -1` the numbers `z^{2x} - z^{-2x}` satisfy `{N - x} = {x}`. -/
theorem braceAt_natCast_sub (hz : (z : K) ^ (2 * N) = -1) (x : ℤ) :
    braceAt z ((N : ℤ) - x) = braceAt z x := by
  unfold braceAt
  rw [show 2 * ((N : ℤ) - x) = 2 * (N : ℤ) + -(2 * x) by ring,
    show -(2 * (N : ℤ) + -(2 * x)) = -(2 * (N : ℤ)) + 2 * x by ring,
    zpow_two_mul_natCast_add hz, zpow_neg_two_mul_natCast_add hz]
  ring

/-- For `z^{2N} = -1` the numbers `z^{2x} - z^{-2x}` satisfy `{N + x} = -{x}`. -/
theorem braceAt_natCast_add (hz : (z : K) ^ (2 * N) = -1) (x : ℤ) :
    braceAt z ((N : ℤ) + x) = -braceAt z x := by
  unfold braceAt
  rw [show 2 * ((N : ℤ) + x) = 2 * (N : ℤ) + 2 * x by ring,
    show -(2 * (N : ℤ) + 2 * x) = -(2 * (N : ℤ)) + -(2 * x) by ring,
    zpow_two_mul_natCast_add hz, zpow_neg_two_mul_natCast_add hz]
  ring

/-- The number `z^{2x} - z^{-2x}` is `z² - z⁻²` times the quantum integer `[x]` at `v = z²`. -/
theorem braceAt_eq_qInt (z : Kˣ) (x : ℤ) :
    braceAt z x = ((z : K) ^ 2 - ((z : K) ^ 2)⁻¹) * QuantumGroup.qInt (z ^ 2) x := by
  have h := QuantumGroup.sub_inv_mul_qInt (z ^ 2) x
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val] at h
  rw [h, braceAt, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
  norm_num

/-- At a primitive `4N`-th root of unity the numbers `z^{2x} - z^{-2x}` do not vanish for
`0 < x < N`. -/
theorem braceAt_ne_zero (hz : IsPrimitiveRoot (z : K) (4 * N)) {x : ℕ} (h0 : 0 < x)
    (hx : x < N) : braceAt z x ≠ 0 := by
  intro h
  unfold braceAt at h
  have h1 : (z : K) ^ (4 * x) = 1 := by
    have h2 : (z : K) ^ (2 * (x : ℤ)) = (z : K) ^ (-(2 * (x : ℤ))) := sub_eq_zero.mp h
    have h3 : (z : K) ^ (2 * (x : ℤ)) * (z : K) ^ (2 * (x : ℤ)) = 1 := by
      nth_rewrite 2 [h2]
      rw [← zpow_add₀ z.ne_zero]
      simp
    rw [← zpow_add₀ z.ne_zero] at h3
    rw [← zpow_natCast]
    rw [← h3]
    congr 1
    push_cast
    ring
  have h4 := (hz.pow_eq_one_iff_dvd _).mp h1
  have h5 : N ∣ x := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h4
  have := Nat.le_of_dvd h0 h5
  omega

/-- The step `i → i + 1` in the first column index for the diagonal coefficients (`k = 0`) of the
braiding matrix at `T = z`. -/
theorem evalAt_fPlus_zero (hz : (z : K) ^ (2 * N) = -1) (i j : ℕ) :
    evalAt z (ColoredJones.fPlus N N (i + 1) j 0) =
      -(z : K) ^ (-(4 * (j : ℤ)) - 2) * evalAt z (ColoredJones.fPlus N N i j 0) := by
  rw [evalAt_fPlus, evalAt_fPlus]
  simp only [pow_zero, Finset.range_zero, Finset.prod_empty, QuantumGroup.qBinomial_zero_right,
    mul_one, one_mul, Nat.cast_zero, zero_mul, add_zero]
  rw [show -(((N : ℤ) - 1 - 2 * ((i + 1 : ℕ) : ℤ)) * ((N : ℤ) - 1 - 2 * j)) =
      2 * (N : ℤ) + ((-(4 * (j : ℤ)) - 2) + -(((N : ℤ) - 1 - 2 * i) * ((N : ℤ) - 1 - 2 * j))) by
    push_cast; ring, zpow_two_mul_natCast_add hz, neg_mul, zpow_add₀ z.ne_zero]

/-- The recursion in the first column index for the coefficients of the braiding matrix at a
primitive `4N`-th root of unity: the coefficient for `(i + 1, j, m + 1)` in terms of those for
`(i, j, m + 1)` and `(i, j + 1, m)`. -/
theorem evalAt_fPlus_succ (hz : IsPrimitiveRoot (z : K) (4 * N)) (hN : N ≠ 0) (i j m : ℕ)
    (hjm : j + m + 1 < N) :
    evalAt z (ColoredJones.fPlus N N (i + 1) j (m + 1)) =
      -(z : K) ^ (2 * (m : ℤ) - 4 * j) * evalAt z (ColoredJones.fPlus N N i j (m + 1)) -
        ((z : K) ^ (4 : ℤ) - (z : K) ^ (-(4 * (j : ℤ)))) * (z : K) ^ (2 * (i : ℤ) - 2 * j - 2) *
          evalAt z (ColoredJones.fPlus N N i (j + 1) m) := by
  have h2N := pow_two_mul_eq_neg_one hz hN
  have hζ0 : (z : K) ≠ 0 := z.ne_zero
  set ζ : K := (z : K) with hζ
  -- the three values
  set X := QuantumGroup.qBinomial (z ^ 2) (j + (m + 1)) (m + 1) with hX
  set Y := QuantumGroup.qBinomial (z ^ 2) (j + (m + 1)) m with hY
  set P := ∏ t ∈ range m, braceAt z ((N : ℤ) - 1 + m - i - t) with hP
  set μ := ζ ^ (-(((N : ℤ) - 1 - 2 * i) * ((N : ℤ) - 1 - 2 * j) + ((m : ℤ) + 1) * m)) with hμ
  have hφ1 : evalAt z (ColoredJones.fPlus N N (i + 1) j (m + 1)) =
      (-1) ^ (m + 1) * (μ * ζ ^ (2 * ((N : ℤ) - 1 - 2 * j))) * X *
        (P * braceAt z ((N : ℤ) - 1 - i)) := by
    rw [evalAt_fPlus, Finset.prod_range_succ]
    congr 1
    · congr 2
      rw [hμ, ← zpow_add₀ hζ0]
      congr 1
      push_cast
      ring
    · congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        congr 1
        push_cast
        ring
      · congr 1
        push_cast
        ring
  have hφ2 : evalAt z (ColoredJones.fPlus N N i j (m + 1)) =
      (-1) ^ (m + 1) * μ * X * (braceAt z ((N : ℤ) + (m - i)) * P) := by
    rw [evalAt_fPlus, Finset.prod_range_succ']
    congr 1
    · congr 2
      rw [hμ]
      congr 1
      push_cast
      ring
    · rw [mul_comm]
      congr 1
      · congr 1
        push_cast
        ring
      · refine Finset.prod_congr rfl fun t _ => ?_
        congr 1
        push_cast
        ring
  have hφ3 : evalAt z (ColoredJones.fPlus N N i (j + 1) m) =
      (-1) ^ m * (μ * ζ ^ (2 * ((N : ℤ) - 1 - 2 * i) + 2 * m)) * Y * P := by
    rw [evalAt_fPlus, show j + 1 + m = j + (m + 1) by ring]
    congr 2
    congr 1
    rw [hμ, ← zpow_add₀ hζ0]
    congr 1
    push_cast
    ring
  have hXY : braceAt z ((m : ℤ) + 1) * X = braceAt z ((j : ℤ) + 1) * Y := by
    have h := QuantumGroup.qInt_mul_qBinomial_succ (z ^ 2) (j + (m + 1)) m
    rw [braceAt_eq_qInt, braceAt_eq_qInt, hX, hY]
    have e : ((j + (m + 1) : ℕ) : ℤ) - (m : ℤ) = (j : ℤ) + 1 := by push_cast; ring
    rw [e] at h
    linear_combination (ζ ^ 2 - (ζ ^ 2)⁻¹) * h
  have hbr : braceAt z ((j : ℤ) + 1) ≠ 0 := by
    have := braceAt_ne_zero hz (x := j + 1) (by omega) (by omega)
    push_cast at this
    exact this
  have e1 : braceAt z ((N : ℤ) - 1 - i) = braceAt z ((i : ℤ) + 1) := by
    rw [show (N : ℤ) - 1 - i = (N : ℤ) - (i + 1) by ring, braceAt_natCast_sub h2N]
  have e2 : braceAt z ((N : ℤ) + (m - i)) = -braceAt z ((m : ℤ) - i) := braceAt_natCast_add h2N _
  have e3 : ζ ^ (2 * ((N : ℤ) - 1 - 2 * j)) = -ζ ^ (-2 - 4 * (j : ℤ)) := by
    rw [show 2 * ((N : ℤ) - 1 - 2 * j) = 2 * (N : ℤ) + (-2 - 4 * (j : ℤ)) by ring,
      zpow_two_mul_natCast_add h2N]
  have e4 : ζ ^ (2 * ((N : ℤ) - 1 - 2 * i) + 2 * m) = -ζ ^ (-2 - 4 * (i : ℤ) + 2 * m) := by
    rw [show 2 * ((N : ℤ) - 1 - 2 * i) + 2 * m = 2 * (N : ℤ) + (-2 - 4 * (i : ℤ) + 2 * m) by ring,
      zpow_two_mul_natCast_add h2N]
  have key : ζ ^ (-2 - 4 * (j : ℤ)) * braceAt z ((i : ℤ) + 1) * braceAt z ((j : ℤ) + 1) =
      -ζ ^ (2 * (m : ℤ) - 4 * j) * braceAt z ((m : ℤ) - i) * braceAt z ((j : ℤ) + 1) +
      (ζ ^ (4 : ℤ) - ζ ^ (-(4 * (j : ℤ)))) * ζ ^ (2 * (i : ℤ) - 2 * j - 2) *
        ζ ^ (-2 - 4 * (i : ℤ) + 2 * m) * braceAt z ((m : ℤ) + 1) := by
    unfold braceAt
    rw [← hζ]
    have h4 : ∀ x : ℤ, ζ ^ (x * 4) = (ζ ^ (x * 2)) ^ 2 := fun x => by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
    ring_nf
    simp only [zpow_add₀ hζ0, zpow_sub₀ hζ0, zpow_neg, h4]
    field_simp
    ring
  rw [hφ1, hφ2, hφ3, e1, e2, e3, e4]
  apply mul_right_cancel₀ hbr
  rw [pow_succ]
  linear_combination ((-1) ^ m * μ * X * P) * key +
    ((-1) ^ m * μ * P * (ζ ^ (4 : ℤ) - ζ ^ (-(4 * (j : ℤ)))) * ζ ^ (2 * (i : ℤ) - 2 * j - 2) *
      ζ ^ (-2 - 4 * (i : ℤ) + 2 * m)) * hXY

/-- At `z^{2N} = -1` the coefficient `f₊(i, j, n)` of the braiding matrix `B₊(N, N)` vanishes
for `i < n`: one of the factors `{N - 1 + n - i - t}` is `{N}`. -/
theorem evalAt_fPlus_eq_zero (hz : (z : K) ^ (2 * N) = -1) {i n : ℕ} (j : ℕ) (h : i < n) :
    evalAt z (ColoredJones.fPlus N N i j n) = 0 := by
  rw [evalAt_fPlus]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := n - 1 - i) ?_ ?_)
  · exact Finset.mem_range.mpr (by omega)
  · have e : (N : ℤ) - 1 + n - i - ((n - 1 - i : ℕ) : ℤ) = (N : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e, braceAt, show -(2 * (N : ℤ)) = -(2 * (N : ℤ)) + 0 by ring,
      zpow_neg_two_mul_natCast_add hz, show 2 * (N : ℤ) = 2 * (N : ℤ) + 0 by ring,
      zpow_two_mul_natCast_add hz]
    ring

/-- The value at `T = z` of the entry of the braiding matrix `B₊(N, N)` in row `(k, l)` and
column `(i, j)`. -/
noncomputable def bPlusAt (z : Kˣ) (N i j k l : ℕ) : K :=
  evalAt z (ColoredJones.bPlus N N i j k l)

/-- The entries of the braiding matrix at `T = z` in terms of the coefficients `f₊`. -/
theorem bPlusAt_eq (z : Kˣ) (N i j k l : ℕ) :
    bPlusAt z N i j k l =
      if j ≤ k ∧ k + l = i + j then evalAt z (ColoredJones.fPlus N N i j (k - j)) else 0 := by
  unfold bPlusAt ColoredJones.bPlus
  split_ifs <;> simp

/-- The entries in the rows `(k, 0)`. -/
theorem bPlusAt_succ_zero (hz : IsPrimitiveRoot (z : K) (4 * N)) (hN : N ≠ 0) (i j k : ℕ)
    (hk : k < N) :
    bPlusAt z N (i + 1) j k 0 =
      -(((z : K) ^ (4 : ℤ) - (z : K) ^ (-(4 * (j : ℤ)))) * (z : K) ^ (2 * (i : ℤ) - 2 * j - 2)) *
        bPlusAt z N i (j + 1) k 0 := by
  have h2N := pow_two_mul_eq_neg_one hz hN
  rw [bPlusAt_eq, bPlusAt_eq]
  by_cases h : k = i + 1 + j
  · subst h
    rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩,
      show i + 1 + j - j = i + 1 by omega, show i + 1 + j - (j + 1) = i by omega,
      evalAt_fPlus_succ hz hN i j i (by omega), evalAt_fPlus_eq_zero h2N j (Nat.lt_succ_self i)]
    ring
  · rw [if_neg (by omega), if_neg (by omega), mul_zero]

/-- The entries in the rows `(k, l + 1)`. -/
theorem bPlusAt_succ_succ (hz : IsPrimitiveRoot (z : K) (4 * N)) (hN : N ≠ 0) (i j k l : ℕ)
    (hk : k < N) :
    bPlusAt z N (i + 1) j k (l + 1) =
      -(z : K) ^ (2 * (i : ℤ) - 4 * j - 2 * l - 2) * bPlusAt z N i j k l -
        ((z : K) ^ (4 : ℤ) - (z : K) ^ (-(4 * (j : ℤ)))) * (z : K) ^ (2 * (i : ℤ) - 2 * j - 2) *
          bPlusAt z N i (j + 1) k (l + 1) := by
  have h2N := pow_two_mul_eq_neg_one hz hN
  rw [bPlusAt_eq, bPlusAt_eq, bPlusAt_eq]
  by_cases h : j ≤ k ∧ k + l = i + j
  · obtain ⟨h1, h2⟩ := h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h1
    have hi : i = l + n := by omega
    subst hi
    rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
    rcases n with _ | m
    · rw [if_neg (by omega), mul_zero, sub_zero, evalAt_fPlus_zero h2N]
      rw [show 2 * ((l + 0 : ℕ) : ℤ) - 4 * (j : ℤ) - 2 * l - 2 = -(4 * (j : ℤ)) - 2 by
        push_cast; ring]
      rfl
    · rw [if_pos ⟨by omega, by omega⟩, show j + (m + 1) - (j + 1) = m by omega,
        show l + (m + 1) + 1 = (l + m + 1) + 1 by ring, show l + (m + 1) = l + m + 1 by ring,
        evalAt_fPlus_succ hz hN (l + m + 1) j m (by omega)]
      rw [show 2 * ((l + m + 1 : ℕ) : ℤ) - 4 * (j : ℤ) - 2 * l - 2 = 2 * (m : ℤ) - 4 * j by
        push_cast; ring]
  · rw [if_neg (by omega), if_neg h, if_neg (by omega), mul_zero, mul_zero, sub_zero]

/-- No entry in a row `(k, N - 1)` unless the first index of the column is `N - 1`. -/
theorem bPlusAt_eq_zero_of_lt (z : Kˣ) {N i : ℕ} (j k : ℕ) (hi : i + 1 < N) :
    bPlusAt z N i j k (N - 1) = 0 := by
  rw [bPlusAt_eq, if_neg (by omega)]


/-- Minus the square of a primitive `4N`-th root of unity `z` is `z^{2N + 2}`. -/
theorem neg_sq_pow (hz : (z : K) ^ (2 * N) = -1) (j : ℕ) :
    (-(z : K) ^ 2) ^ j = (z : K) ^ (2 * ((N : ℤ) + 1) * j) := by
  have h : -(z : K) ^ 2 = (z : K) ^ (2 * ((N : ℤ) + 1)) := by
    rw [show 2 * ((N : ℤ) + 1) = 2 * (N : ℤ) + 2 by ring, zpow_two_mul_natCast_add hz, zpow_ofNat]
  rw [h, ← zpow_natCast, ← zpow_mul]

/-- The weight `z^{i² + j²} (-z²)^j` of the change of basis on two tensor factors. -/
def gaugeWeight (z : Kˣ) (i j : ℕ) : K :=
  (z : K) ^ ((i : ℤ) ^ 2 + (j : ℤ) ^ 2) * (-(z : K) ^ 2) ^ j

/-- The step `i → i + 1` in the first index of the weight. -/
theorem gaugeWeight_succ_left (z : Kˣ) (i j : ℕ) :
    gaugeWeight z (i + 1) j = (z : K) ^ (2 * (i : ℤ) + 1) * gaugeWeight z i j := by
  unfold gaugeWeight
  rw [← mul_assoc, ← zpow_add₀ z.ne_zero]
  congr 2
  push_cast
  ring

/-- The step `j → j + 1` in the second index of the weight. -/
theorem gaugeWeight_succ_right (z : Kˣ) (i j : ℕ) :
    gaugeWeight z i (j + 1) = -(z : K) ^ (2 * (j : ℤ) + 3) * gaugeWeight z i j := by
  unfold gaugeWeight
  rw [show (i : ℤ) ^ 2 + ((j + 1 : ℕ) : ℤ) ^ 2 = ((i : ℤ) ^ 2 + (j : ℤ) ^ 2) + (2 * (j : ℤ) + 1) by
      push_cast; ring, show 2 * (j : ℤ) + 3 = (2 * (j : ℤ) + 1) + 2 by ring,
    zpow_add₀ z.ne_zero ((i : ℤ) ^ 2 + (j : ℤ) ^ 2) (2 * (j : ℤ) + 1),
    zpow_add₀ z.ne_zero (2 * (j : ℤ) + 1) 2, zpow_ofNat, pow_succ (-(z : K) ^ 2) j]
  ring

/-- The entry of the product of a solution `e` of Kashaev's equations with the change of basis,
in row `(c, d)` and column `(i, j)`. -/
def kashaevSide (z : Kˣ) (N : ℕ) (e : ℤ → ℤ → ℤ → ℤ → K) (c d : ℤ) (i j : ℕ) : K :=
  gaugeWeight z i j * rowSum ((z : K) ^ (-4 : ℤ)) N e c d i j

/-- The entry of the product of the change of basis with the braiding matrix `B₊(N, N)` at
`T = z`, in row `(c, d)` and column `(i, j)`. -/
noncomputable def jonesSide (z : Kˣ) (N : ℕ) (c d : ℤ) (i j : ℕ) : K :=
  ∑ k ∈ range N, ∑ l ∈ range N,
    (z : K) ^ (-(4 * (c * ((k : ℤ) + 1) + d * ((l : ℤ) + 1)))) * gaugeWeight z k l *
      bPlusAt z N i j k l

/-- If `z` is a primitive `4N`-th root of unity then `z⁻⁴` is a primitive `N`-th root of
unity. -/
theorem isPrimitiveRoot_zpow_neg_four (hz : IsPrimitiveRoot (z : K) (4 * N)) (hN : N ≠ 0) :
    IsPrimitiveRoot ((z : K) ^ (-4 : ℤ)) N := by
  have h := (hz.pow (by omega) (rfl : 4 * N = 4 * N)).inv
  rwa [← zpow_natCast, ← zpow_neg] at h

/-- The recursion in the first column index on the side of the solution of Kashaev's
equations. -/
theorem kashaevSide_succ (hz : IsPrimitiveRoot (z : K) (4 * N)) (hN : N ≠ 0)
    {e : ℤ → ℤ → ℤ → ℤ → K} (he : IsKashaevEntry ((z : K) ^ (-4 : ℤ)) N e) (c d : ℤ) (i j : ℕ) :
    kashaevSide z N e c d (i + 1) j =
      (z : K) ^ (2 * (i : ℤ) + 1 - 4 * j) * (z : K) ^ (-(4 * d)) * kashaevSide z N e c d i j -
        ((z : K) ^ (4 : ℤ) - (z : K) ^ (-(4 * (j : ℤ)))) * (z : K) ^ (2 * (i : ℤ) - 2 * j - 2) *
          kashaevSide z N e c d i (j + 1) := by
  have h := he.rowSum_succ (isPrimitiveRoot_zpow_neg_four hz hN) hN c d i j
  unfold kashaevSide
  rw [gaugeWeight_succ_left, gaugeWeight_succ_right]
  push_cast
  rw [h, ← zpow_mul, ← zpow_neg, ← zpow_mul]
  have e1 : (z : K) ^ (-4 * ((j : ℤ) + d)) = (z : K) ^ (-(4 * (j : ℤ))) * (z : K) ^ (-(4 * d)) := by
    rw [← zpow_add₀ z.ne_zero]; congr 1; ring
  have e2 : (z : K) ^ (2 * (i : ℤ) + 1 - 4 * j) =
      (z : K) ^ (2 * (i : ℤ) + 1) * (z : K) ^ (-(4 * (j : ℤ))) := by
    rw [sub_eq_add_neg, zpow_add₀ z.ne_zero]
  have e3 : (z : K) ^ (2 * (i : ℤ) + 1) =
      (z : K) ^ (2 * (i : ℤ) - 2 * j - 2) * (z : K) ^ (2 * (j : ℤ) + 3) := by
    rw [← zpow_add₀ z.ne_zero]; congr 1; ring
  rw [e1, e2, show -(-4 : ℤ) = 4 by norm_num, show (-4 : ℤ) * (j : ℤ) = -(4 * (j : ℤ)) by ring]
  linear_combination
    (gaugeWeight z i j * rowSum ((z : K) ^ (-4 : ℤ)) N e c d i (j + 1) *
      ((z : K) ^ (4 : ℤ) - (z : K) ^ (-(4 * (j : ℤ))))) * e3

/-- The column index `i = 0` on the side of the solution of Kashaev's equations. -/
theorem kashaevSide_zero (hz : IsPrimitiveRoot (z : K) (4 * N)) (hN : N ≠ 0)
    {e : ℤ → ℤ → ℤ → ℤ → K} (he : IsKashaevEntry ((z : K) ^ (-4 : ℤ)) N e) (c d : ℤ) (j : ℕ) :
    kashaevSide z N e c d 0 j =
      gaugeWeight z 0 j * (z : K) ^ (-(4 * (1 + (j : ℤ) + c * ((j : ℤ) + 1) + d))) := by
  have h := he.rowSum_zero (isPrimitiveRoot_zpow_neg_four hz hN) hN c d j
  unfold kashaevSide
  rw [Nat.cast_zero, h, ← zpow_mul]
  congr 2
  ring

/-- The recursion in the first column index on the side of the braiding matrix: the same as
`kashaevSide_succ`. -/
theorem jonesSide_succ (hz : IsPrimitiveRoot (z : K) (4 * N)) (hN : N ≠ 0) (c d : ℤ) {i : ℕ}
    (j : ℕ) (hi : i + 1 < N) :
    jonesSide z N c d (i + 1) j =
      (z : K) ^ (2 * (i : ℤ) + 1 - 4 * j) * (z : K) ^ (-(4 * d)) * jonesSide z N c d i j -
        ((z : K) ^ (4 : ℤ) - (z : K) ^ (-(4 * (j : ℤ)))) * (z : K) ^ (2 * (i : ℤ) - 2 * j - 2) *
          jonesSide z N c d i (j + 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  unfold jonesSide
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < M + 1 := Finset.mem_range.mp hk
  set A : K := (z : K) ^ (2 * (i : ℤ) + 1 - 4 * j) * (z : K) ^ (-(4 * d)) with hA
  set C : K := ((z : K) ^ (4 : ℤ) - (z : K) ^ (-(4 * (j : ℤ)))) *
    (z : K) ^ (2 * (i : ℤ) - 2 * j - 2) with hC
  set a : ℕ → K := fun l =>
    (z : K) ^ (-(4 * (c * ((k : ℤ) + 1) + d * ((l : ℤ) + 1)))) * gaugeWeight z k l with ha
  have ha1 : ∀ l : ℕ, a (l + 1) * (z : K) ^ (2 * (i : ℤ) - 4 * j - 2 * l - 2) = -(A * a l) := by
    intro l
    simp only [ha, hA]
    rw [gaugeWeight_succ_right]
    have e1 : (z : K) ^ (-(4 * (c * ((k : ℤ) + 1) + d * (((l + 1 : ℕ) : ℤ) + 1)))) =
        (z : K) ^ (-(4 * (c * ((k : ℤ) + 1) + d * ((l : ℤ) + 1)))) * (z : K) ^ (-(4 * d)) := by
      rw [← zpow_add₀ z.ne_zero]; congr 1; push_cast; ring
    have e2 : (z : K) ^ (2 * (l : ℤ) + 3) * (z : K) ^ (2 * (i : ℤ) - 4 * j - 2 * l - 2) =
        (z : K) ^ (2 * (i : ℤ) + 1 - 4 * j) := by
      rw [← zpow_add₀ z.ne_zero]; congr 1; ring
    rw [e1]
    linear_combination
      (-(z : K) ^ (-(4 * (c * ((k : ℤ) + 1) + d * ((l : ℤ) + 1)))) * (z : K) ^ (-(4 * d)) *
        gaugeWeight z k l) * e2
  have hterm : ∀ l : ℕ, a (l + 1) * bPlusAt z (M + 1) (i + 1) j k (l + 1) =
      A * (a l * bPlusAt z (M + 1) i j k l) -
        C * (a (l + 1) * bPlusAt z (M + 1) i (j + 1) k (l + 1)) := by
    intro l
    rw [bPlusAt_succ_succ hz hN i j k l hk']
    linear_combination (-bPlusAt z (M + 1) i j k l) * ha1 l
  have h0 : bPlusAt z (M + 1) i j k M = 0 := bPlusAt_eq_zero_of_lt z j k hi
  show ∑ l ∈ range (M + 1), a l * bPlusAt z (M + 1) (i + 1) j k l =
    A * ∑ l ∈ range (M + 1), a l * bPlusAt z (M + 1) i j k l -
      C * ∑ l ∈ range (M + 1), a l * bPlusAt z (M + 1) i (j + 1) k l
  rw [Finset.sum_range_succ' _ M, Finset.sum_congr rfl fun l _ => hterm l,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_succ (fun l => a l * bPlusAt z (M + 1) i j k l) M, h0,
    Finset.sum_range_succ' (fun l => a l * bPlusAt z (M + 1) i (j + 1) k l) M,
    bPlusAt_succ_zero hz hN i j k hk']
  ring

/-- The column index `i = 0` on the side of the braiding matrix. -/
theorem jonesSide_zero (z : Kˣ) (N : ℕ) (c d : ℤ) {j : ℕ} (hj : j < N) :
    jonesSide z N c d 0 j =
      (z : K) ^ (-(4 * (c * ((j : ℤ) + 1) + d))) * (z : K) ^ ((j : ℤ) ^ 2) *
        (z : K) ^ (-(((N : ℤ) - 1) * ((N : ℤ) - 1 - 2 * j))) := by
  unfold jonesSide
  rw [Finset.sum_eq_single j, Finset.sum_eq_single 0]
  · rw [bPlusAt_eq, if_pos ⟨le_refl j, by omega⟩, Nat.sub_self, evalAt_fPlus]
    simp only [gaugeWeight, pow_zero, Finset.range_zero, Finset.prod_empty,
      QuantumGroup.qBinomial_zero_right, mul_one, one_mul, Nat.cast_zero, zero_mul, add_zero,
      mul_zero, sub_zero, zero_add]
    norm_num
  · intro l _ hl
    rw [bPlusAt_eq, if_neg (by omega), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [bPlusAt_eq, if_neg (by omega), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr hj) h

/-- **The Fourier transform of a solution of Kashaev's equations is the braiding of quantum
`sl₂`**, entry by entry. -/
theorem kashaevSide_eq (hz : IsPrimitiveRoot (z : K) (4 * N)) (hN : N ≠ 0)
    {e : ℤ → ℤ → ℤ → ℤ → K} (he : IsKashaevEntry ((z : K) ^ (-4 : ℤ)) N e) (c d : ℤ) {i : ℕ}
    (hi : i < N) : ∀ j : ℕ, j < N →
      kashaevSide z N e c d i j =
        (z : K) ^ ((N : ℤ) ^ 2 - 2 * N - 3) * jonesSide z N c d i j := by
  have h2N := pow_two_mul_eq_neg_one hz hN
  induction i with
  | zero =>
    intro j hj
    rw [kashaevSide_zero hz hN he, jonesSide_zero z N c d hj, gaugeWeight, neg_sq_pow h2N]
    simp only [← zpow_add₀ z.ne_zero]
    congr 1
    push_cast
    ring
  | succ i ih =>
    intro j hj
    rw [kashaevSide_succ hz hN he, jonesSide_succ hz hN c d j hi, ih (by omega) j hj]
    rcases Nat.lt_or_ge (j + 1) N with hj1 | hj1
    · rw [ih (by omega) (j + 1) hj1]
      ring
    · have hjN : (j : ℤ) = (N : ℤ) - 1 := by omega
      have h0 : (z : K) ^ (4 : ℤ) - (z : K) ^ (-(4 * (j : ℤ))) = 0 := by
        rw [hjN, show -(4 * ((N : ℤ) - 1)) = -(2 * (N : ℤ)) + (-(2 * (N : ℤ)) + 4) by ring,
          zpow_neg_two_mul_natCast_add h2N, zpow_neg_two_mul_natCast_add h2N]
        ring
      rw [h0]
      ring

/-- A double sum over `Fin n` as a double sum over `range n`. -/
theorem sum_fin_fin {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ a : Fin n, ∑ b : Fin n, f a b = ∑ a ∈ range n, ∑ b ∈ range n, f a b := by
  rw [← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ range n, f a b) n]
  exact Finset.sum_congr rfl fun a _ => Fin.sum_univ_eq_sum_range (f a) n

/-- The matrix of the change of basis at the tensor factor number `p`: a discrete Fourier
transform followed by a diagonal matrix, the entry in row `x` and column `i` being
`z^{-4x(i+1) + i²} (-z²)^{ip}`. -/
def siteGauge (z : Kˣ) (N p : ℕ) : Matrix (Fin N) (Fin N) K :=
  fun x i => (z : K) ^ (-(4 * ((x : ℕ) : ℤ) * (((i : ℕ) : ℤ) + 1)) + ((i : ℕ) : ℤ) ^ 2) *
    (-(z : K) ^ 2) ^ ((i : ℕ) * p)

/-- The inverse of the change of basis at the tensor factor number `p`. -/
def siteGaugeInv (z : Kˣ) (N p : ℕ) : Matrix (Fin N) (Fin N) K :=
  fun i x => (N : K)⁻¹ *
    (z : K) ^ (4 * ((x : ℕ) : ℤ) * (((i : ℕ) : ℤ) + 1) - ((i : ℕ) : ℤ) ^ 2) *
    ((-(z : K) ^ 2) ^ ((i : ℕ) * p))⁻¹

open Kronecker in
/-- **A solution of Kashaev's equations is conjugate to the braiding of quantum `sl₂` at a root
of unity** (Murakami–Murakami, Proposition 4.2): if the entries `R (c, d) (a, b)` of a matrix
are given by a solution `e a b c d` of Kashaev's equations for `q = z⁻⁴`, where `z` is a
primitive `4N`-th root of unity, then `R` carries the change of basis on two neighbouring
tensor factors to itself times the value at `T = z` of the braiding matrix of the coloured Jones
polynomial, up to the factor `z^{N² - 2N - 3}`. -/
theorem IsKashaevEntry.mul_siteGauge (hz : IsPrimitiveRoot (z : K) (4 * N)) (hN : N ≠ 0)
    {e : ℤ → ℤ → ℤ → ℤ → K} (he : IsKashaevEntry ((z : K) ^ (-4 : ℤ)) N e)
    (R : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (hR : ∀ a b c d : Fin N, R (c, d) (a, b) =
      e ((a : ℕ) : ℤ) ((b : ℕ) : ℤ) ((c : ℕ) : ℤ) ((d : ℕ) : ℤ)) (p : ℕ) :
    R * (siteGauge z N p ⊗ₖ siteGauge z N (p + 1)) =
      (z : K) ^ ((N : ℤ) ^ 2 - 2 * N - 3) •
        ((siteGauge z N p ⊗ₖ siteGauge z N (p + 1)) * (ColoredJones.rPlus N).map (evalAt z)) := by
  ext ⟨c, d⟩ ⟨i, j⟩
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have hL : ∀ a b : Fin N,
      R (c, d) (a, b) * (siteGauge z N p ⊗ₖ siteGauge z N (p + 1)) (a, b) (i, j) =
        (-(z : K) ^ 2) ^ (((i : ℕ) + j) * p) * (gaugeWeight z i j *
          (e ((a : ℕ) : ℤ) ((b : ℕ) : ℤ) ((c : ℕ) : ℤ) ((d : ℕ) : ℤ) *
            ((z : K) ^ (-4 : ℤ)) ^ ((((a : ℕ) : ℤ)) * ((((i : ℕ) : ℕ) : ℤ) + 1) +
              (((b : ℕ) : ℤ)) * ((((j : ℕ) : ℕ) : ℤ) + 1)))) := by
    intro a b
    rw [hR, Matrix.kroneckerMap_apply, siteGauge, siteGauge, gaugeWeight, ← zpow_mul,
      zpow_add₀ z.ne_zero, zpow_add₀ z.ne_zero, zpow_add₀ z.ne_zero,
      show (-4 : ℤ) * (((a : ℕ) : ℤ) * (((i : ℕ) : ℤ) + 1) + ((b : ℕ) : ℤ) * (((j : ℕ) : ℤ) + 1)) =
        -(4 * ((a : ℕ) : ℤ) * (((i : ℕ) : ℤ) + 1)) + -(4 * ((b : ℕ) : ℤ) * (((j : ℕ) : ℤ) + 1)) by
        ring, zpow_add₀ z.ne_zero]
    ring
  have hRr : ∀ k l : Fin N,
      (siteGauge z N p ⊗ₖ siteGauge z N (p + 1)) (c, d) (k, l) *
          ((ColoredJones.rPlus N).map (evalAt z)) (k, l) (i, j) =
        (-(z : K) ^ 2) ^ (((i : ℕ) + j) * p) *
          ((z : K) ^ (-(4 * (((c : ℕ) : ℤ) * (((k : ℕ) : ℤ) + 1) +
            ((d : ℕ) : ℤ) * (((l : ℕ) : ℤ) + 1)))) * gaugeWeight z k l * bPlusAt z N i j k l) := by
    intro k l
    have hB : ((ColoredJones.rPlus N).map (evalAt z)) (k, l) (i, j) = bPlusAt z N i j k l := rfl
    rw [hB]
    by_cases h : (k : ℕ) + l = i + j
    · rw [Matrix.kroneckerMap_apply, siteGauge, siteGauge, gaugeWeight, ← h,
        zpow_add₀ z.ne_zero, zpow_add₀ z.ne_zero, zpow_add₀ z.ne_zero,
        show -(4 * (((c : ℕ) : ℤ) * (((k : ℕ) : ℤ) + 1) + ((d : ℕ) : ℤ) * (((l : ℕ) : ℤ) + 1))) =
          -(4 * ((c : ℕ) : ℤ) * (((k : ℕ) : ℤ) + 1)) + -(4 * ((d : ℕ) : ℤ) * (((l : ℕ) : ℤ) + 1)) by
          ring, zpow_add₀ z.ne_zero]
      ring
    · rw [bPlusAt_eq, if_neg (fun h' => h h'.2), mul_zero, mul_zero, mul_zero]
  simp only [hL, hRr, ← Finset.mul_sum]
  rw [sum_fin_fin N fun a b => e (a : ℤ) (b : ℤ) ((c : ℕ) : ℤ) ((d : ℕ) : ℤ) *
      ((z : K) ^ (-4 : ℤ)) ^
        ((a : ℤ) * ((((i : ℕ) : ℕ) : ℤ) + 1) + (b : ℤ) * ((((j : ℕ) : ℕ) : ℤ) + 1)),
    sum_fin_fin N fun k l => (z : K) ^ (-(4 * (((c : ℕ) : ℤ) * ((k : ℤ) + 1) +
      ((d : ℕ) : ℤ) * ((l : ℤ) + 1)))) * gaugeWeight z k l * bPlusAt z N i j k l]
  have key := kashaevSide_eq hz hN he ((c : ℕ) : ℤ) ((d : ℕ) : ℤ) i.isLt j j.isLt
  unfold kashaevSide rowSum jonesSide at key
  rw [key]
  ring

/-- The number of tensor factors is not zero in a field with a primitive `4N`-th root of
unity. -/
theorem natCast_ne_zero (hz : IsPrimitiveRoot (z : K) (4 * N)) (hN : N ≠ 0) : (N : K) ≠ 0 := by
  have : NeZero (4 * N) := ⟨by omega⟩
  have h := (hz.neZero').out
  intro h0
  apply h
  rw [Nat.cast_mul, h0, mul_zero]

/-- The change of basis is invertible (Fourier inversion). -/
theorem siteGaugeInv_mul_siteGauge (hz : IsPrimitiveRoot (z : K) (4 * N)) (hN : N ≠ 0) (p : ℕ) :
    siteGaugeInv z N p * siteGauge z N p = 1 := by
  have hN0 := natCast_ne_zero hz hN
  have h4N : (z : K) ^ (4 * N) = 1 := hz.pow_eq_one
  ext i i'
  rw [Matrix.mul_apply]
  have hterm : ∀ x : Fin N, siteGaugeInv z N p i x * siteGauge z N p x i' =
      (N : K)⁻¹ * (z : K) ^ (((i' : ℕ) : ℤ) ^ 2 - ((i : ℕ) : ℤ) ^ 2) *
        ((-(z : K) ^ 2) ^ ((i : ℕ) * p))⁻¹ * (-(z : K) ^ 2) ^ ((i' : ℕ) * p) *
        ((z : K) ^ (4 * (((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ)))) ^ (x : ℕ) := by
    intro x
    have hpow : ((z : K) ^ (4 * (((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ)))) ^ (x : ℕ) =
        (z : K) ^ (4 * ((x : ℕ) : ℤ) * (((i : ℕ) : ℤ) + 1)) *
          (z : K) ^ (-(4 * ((x : ℕ) : ℤ) * (((i' : ℕ) : ℤ) + 1))) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ z.ne_zero]
      congr 1
      ring
    rw [hpow, siteGaugeInv, siteGauge, sub_eq_add_neg, sub_eq_add_neg, zpow_add₀ z.ne_zero,
      zpow_add₀ z.ne_zero, zpow_add₀ z.ne_zero]
    ring
  rw [Finset.sum_congr rfl fun x _ => hterm x, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun x => ((z : K) ^ (4 * (((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ)))) ^ x) N]
  by_cases hii : i = i'
  · subst hii
    rw [Matrix.one_apply_eq, sub_self, sub_self, mul_zero, zpow_zero]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hne : (-(z : K) ^ 2) ^ ((i : ℕ) * p) ≠ 0 :=
      pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ z.ne_zero))
    field_simp
  · rw [Matrix.one_apply_ne hii]
    have hw : (z : K) ^ (4 * (((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ))) ≠ 1 := by
      intro h1
      have h2 := (hz.zpow_eq_one_iff_dvd _).mp h1
      obtain ⟨t, ht⟩ := h2
      have h3 : ((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ) = (N : ℤ) * t := by
        push_cast at ht
        linarith
      have h4 : (N : ℤ) ∣ ((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ) := ⟨t, h3⟩
      have h5 := Int.eq_zero_of_abs_lt_dvd h4 (by
        rw [abs_lt]
        have := i.isLt
        have := i'.isLt
        constructor <;> omega)
      exact hii (Fin.ext (by omega))
    have hwN : ((z : K) ^ (4 * (((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ)))) ^ N = 1 := by
      rw [← zpow_natCast, ← zpow_mul,
        show 4 * (((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ)) * (N : ℤ) =
          ((4 * N : ℕ) : ℤ) * (((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ)) by push_cast; ring,
        zpow_mul, zpow_natCast, h4N, one_zpow]
    rw [geom_sum_eq hw, hwN, sub_self, zero_div, mul_zero]

/-- The change of basis is invertible, on the other side. -/
theorem siteGauge_mul_siteGaugeInv (hz : IsPrimitiveRoot (z : K) (4 * N)) (hN : N ≠ 0) (p : ℕ) :
    siteGauge z N p * siteGaugeInv z N p = 1 :=
  mul_eq_one_comm.mp (siteGaugeInv_mul_siteGauge hz hN p)

/-- **The change of basis diagonalises the cyclic shift** (Murakami–Murakami, Lemma 4.6): a
matrix `μ` with the entries `c` at the places `(j + 1, j)`, indices read modulo `N`, and zero
elsewhere, becomes the diagonal matrix with the entries `c z^{4(i + 1)}`. -/
theorem shift_mul_siteGauge (hz : IsPrimitiveRoot (z : K) (4 * N)) (hN : N ≠ 0) (c : K)
    (μ : Matrix (Fin N) (Fin N) K)
    (hμ : ∀ x y : Fin N, μ x y = if (x : ℕ) = ((y : ℕ) + 1) % N then c else 0) (p : ℕ) :
    μ * siteGauge z N p =
      siteGauge z N p *
        Matrix.diagonal fun i : Fin N => c * (z : K) ^ (4 * (((i : ℕ) : ℤ) + 1)) := by
  have h4N : (z : K) ^ (4 * N) = 1 := hz.pow_eq_one
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  ext x i
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  set y₀ : Fin N := ⟨((x : ℕ) + (N - 1)) % N, Nat.mod_lt _ hNpos⟩ with hy₀
  have hx : (x : ℕ) = ((y₀ : ℕ) + 1) % N := by
    show (x : ℕ) = (((x : ℕ) + (N - 1)) % N + 1) % N
    rw [Nat.mod_add_mod, show (x : ℕ) + (N - 1) + 1 = x + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt x.isLt]
  have huniq : ∀ y : Fin N, (x : ℕ) = ((y : ℕ) + 1) % N → y = y₀ := by
    intro y hy
    apply Fin.ext
    show (y : ℕ) = ((x : ℕ) + (N - 1)) % N
    rw [hy, Nat.mod_add_mod, show (y : ℕ) + 1 + (N - 1) = y + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt y.isLt]
  rw [Finset.sum_eq_single y₀]
  · rw [hμ, if_pos hx, siteGauge, siteGauge]
    obtain ⟨t, ht⟩ : ∃ t : ℤ, ((y₀ : ℕ) : ℤ) = ((x : ℕ) : ℤ) - 1 + t * N := by
      have h1 := Nat.mod_add_div ((x : ℕ) + (N - 1)) N
      have h2 : (((y₀ : ℕ) : ℤ)) + (N : ℤ) * ((((x : ℕ) + (N - 1)) / N : ℕ) : ℤ) =
          ((x : ℕ) : ℤ) + ((N : ℤ) - 1) := by
        have h3 := congrArg (Nat.cast : ℕ → ℤ) h1
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega)] at h3
        exact_mod_cast h3
      exact ⟨1 - ((((x : ℕ) + (N - 1)) / N : ℕ) : ℤ), by linarith⟩
    have e1 : (z : K) ^ (-(4 * ((y₀ : ℕ) : ℤ) * (((i : ℕ) : ℤ) + 1)) + ((i : ℕ) : ℤ) ^ 2) =
        (z : K) ^ (-(4 * ((x : ℕ) : ℤ) * (((i : ℕ) : ℤ) + 1)) + ((i : ℕ) : ℤ) ^ 2) *
          (z : K) ^ (4 * (((i : ℕ) : ℤ) + 1)) := by
      rw [← zpow_add₀ z.ne_zero, ht,
        show -(4 * (((x : ℕ) : ℤ) - 1 + t * N) * (((i : ℕ) : ℤ) + 1)) + ((i : ℕ) : ℤ) ^ 2 =
          (-(4 * ((x : ℕ) : ℤ) * (((i : ℕ) : ℤ) + 1)) + ((i : ℕ) : ℤ) ^ 2 +
            4 * (((i : ℕ) : ℤ) + 1)) + (-(t * (((i : ℕ) : ℤ) + 1))) * ((4 * N : ℕ) : ℤ) by
          push_cast; ring, zpow_add_mul_self h4N]
    rw [e1]
    ring
  · intro y _ hy
    rw [hμ, if_neg fun h => hy (huniq y h), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Root

section Complex

open Complex

/-- The primitive `4N`-th root of unity `exp (-2πi/(4N))`, as a unit of `ℂ`: its inverse fourth
power is `q = exp (2πi/N)`, and it is the value of the variable `T` at which the coloured Jones
polynomial of colour `N` is Kashaev's invariant. -/
noncomputable def zeta (N : ℕ) : ℂˣ :=
  Units.mk0 (exp (-(2 * Real.pi * I / N / 4))) (exp_ne_zero _)

/-- The number `exp (-2πi/(4N))` is a primitive `4N`-th root of unity. -/
theorem isPrimitiveRoot_zeta {N : ℕ} (hN : N ≠ 0) :
    IsPrimitiveRoot ((zeta N : ℂˣ) : ℂ) (4 * N) := by
  have h := (Complex.isPrimitiveRoot_exp (4 * N) (by omega)).inv
  have e : ((zeta N : ℂˣ) : ℂ) = (exp (2 * Real.pi * I / ((4 * N : ℕ) : ℂ)))⁻¹ := by
    rw [← exp_neg]
    show exp (-(2 * Real.pi * I / N / 4)) = _
    congr 1
    push_cast
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    field_simp
  rw [e]
  exact h

/-- The inverse fourth power of `exp (-2πi/(4N))` is `exp (2πi/N)`. -/
theorem zeta_zpow_neg_four (N : ℕ) :
    ((zeta N : ℂˣ) : ℂ) ^ (-4 : ℤ) = exp (2 * Real.pi * I / N) := by
  show exp (-(2 * Real.pi * I / N / 4)) ^ (-4 : ℤ) = _
  rw [← exp_int_mul]
  congr 1
  push_cast
  ring

/-- The inverse square of `exp (-2πi/(4N))` is `exp (πi/N)`. -/
theorem zeta_zpow_neg_two (N : ℕ) :
    ((zeta N : ℂˣ) : ℂ) ^ (-2 : ℤ) = exp (Real.pi * I / N) := by
  show exp (-(2 * Real.pi * I / N / 4)) ^ (-2 : ℤ) = _
  rw [← exp_int_mul]
  congr 1
  push_cast
  ring

end Complex

end Kashaev
