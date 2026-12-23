/-
The values of the pivotal element on the quantum symmetric powers.
-/
import Canon.Lemmas.Links2.QuantumSymmetricPower.RootVector
import Canon.Published2.QuantumSymmetricPower.Pivot

/-!
# The pivotal element on monomials

* `pivot_eq_torus`: the pivotal element acts by the torus at `(1 - N, 3 - N, …, N - 1)`.
* `sum_pivot`: the sum of its values on the monomials is a Gaussian binomial coefficient.
-/

namespace Published2.QuantumSymmetricPower

open QuantumGroup

/-- The pivotal element acts by the torus. -/
theorem pivot_eq_torus {k : Type*} [Field k] (q : kˣ) (N n : ℕ) (hq : q ^ 2 ≠ 1) :
    pivot q N n hq = torus q fun i => -((N : ℤ) - 1 - 2 * i) := by
  rw [pivot, slRep_K_eq_torus]
  congr 1
  funext i
  rw [map_neg, Pi.neg_apply, rootVector_twoRho]

/-- A sum over the monomials in `N + 1` variables, by the exponent of the first variable. -/
theorem sum_finAntidiagonal_succ {M : Type*} [AddCommMonoid M] (N n : ℕ)
    (f : (Fin (N + 1) → ℕ) → M) : ∑ a ∈ Finset.finAntidiagonal (N + 1) n, f a =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ b ∈ Finset.finAntidiagonal N p.2,
        f (Fin.cons p.1 b) := by
  rw [Finset.finAntidiagonal, Finset.finAntidiagonal.aux, Finset.sum_disjiUnion]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_map _ _ _

/-- The sum of the values of the pivotal element on the monomials is a Gaussian binomial
coefficient. -/
theorem sum_pivot {k : Type*} [CommRing k] (q : kˣ) (N n : ℕ) :
    ∑ a ∈ Finset.finAntidiagonal N n, ((q ^ ∑ i, -((N : ℤ) - 1 - 2 * i) * a i : kˣ) : k) =
      qBinomial q (N + n - 1) n := by
  have h : ∀ N n : ℕ, ∑ a ∈ Finset.finAntidiagonal (N + 1) n,
      ((q ^ ∑ i, -(((N + 1 : ℕ) : ℤ) - 1 - 2 * i) * a i : kˣ) : k) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ((q ^ (-(N : ℤ) * p.1 + p.2) : kˣ) : k) *
        ∑ a ∈ Finset.finAntidiagonal N p.2,
          ((q ^ ∑ i, -((N : ℤ) - 1 - 2 * i) * a i : kˣ) : k) := fun N n => by
    rw [sum_finAntidiagonal_succ]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← Units.val_mul, ← zpow_add]
    congr 2
    have hb' : (p.2 : ℤ) = ∑ i, (b i : ℤ) := by
      rw [← Finset.mem_finAntidiagonal.1 hb, Nat.cast_sum]
    rw [Fin.sum_univ_succ, hb', add_assoc, ← Finset.sum_add_distrib]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
  induction N generalizing n with
  | zero =>
    cases n with
    | zero =>
      rw [show Finset.finAntidiagonal 0 0 = {0} from rfl]
      simp
    | succ n =>
      rw [show Finset.finAntidiagonal 0 (n + 1) = ∅ from rfl, qBinomial_eq_zero_of_lt q (by omega)]
      simp
  | succ N ih =>
    induction n with
    | zero =>
      rw [h, show Finset.HasAntidiagonal.antidiagonal 0 = {(0, 0)} from rfl,
        Finset.sum_singleton, ih]
      simp
    | succ n ihn =>
      rw [h] at ihn
      rw [h, Finset.Nat.sum_antidiagonal_succ, ih, show N + 1 + (n + 1) - 1 = N + n + 1 by omega,
        qBinomial_succ_succ', show N + n = N + 1 + n - 1 by omega, ← ihn, Finset.mul_sum]
      congr 1
      · rw [show N + (n + 1) - 1 = N + 1 + n - 1 by omega]
        simp
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [← mul_assoc, ← Units.val_mul, ← zpow_add, show N + 1 + n - 1 = N + n by omega]
        congr 3
        push_cast
        ring

end Published2.QuantumSymmetricPower
