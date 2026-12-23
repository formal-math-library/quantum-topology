/-
Sums of an antitone function over the tuples of total `n` are a polynomial in `n`.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.HilbertPoly

/-!
# Sums over the tuples of a given total

Let `r` be a function from the `d`-tuples of natural numbers to the natural numbers which does not
increase when an entry grows.  The sum of `r` over the tuples of total `n` is a polynomial in `n`
for large `n`.  By Dickson's lemma `r` does not depend on the first entry once that is large; so the
generating function of the sums is a polynomial divided by `(1 - X) ^ d`, by induction on `d`.

* `FurtherProofs.QuiverAzumaya.exists_polynomial_sum_antidiagonalTuple`: the result.
-/

open Finset

namespace FurtherProofs.QuiverAzumaya

/-- A sum over the tuples of total `n`, by the first entry. -/
theorem sum_antidiagonalTuple_succ {M : Type*} [AddCommMonoid M] {d : ℕ} (n : ℕ)
    (f : (Fin (d + 1) → ℕ) → M) :
    ∑ a ∈ Nat.antidiagonalTuple (d + 1) n, f a =
      ∑ p ∈ antidiagonal n, ∑ b ∈ Nat.antidiagonalTuple d p.2, f (Fin.cons p.1 b) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun a => ⟨(a 0, ∑ i, Fin.tail a i), Fin.tail a⟩)
    (fun x => Fin.cons x.1.1 x.2) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simpa [Nat.mem_antidiagonalTuple, Fin.sum_univ_succ, Fin.tail] using ha
  · rintro ⟨⟨i, j⟩, b⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, Nat.mem_antidiagonalTuple] at h
    simp [Nat.mem_antidiagonalTuple, Fin.sum_univ_succ, h.2, h.1]
  · intro a _
    simp
  · rintro ⟨⟨i, j⟩, b⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal, Nat.mem_antidiagonalTuple] at h
    obtain ⟨_, rfl⟩ := h
    simp
  · intro a _
    simp

/-- An antitone function of tuples no longer depends on the first entry once that is large. -/
theorem exists_forall_cons_eq {d : ℕ} {r : (Fin (d + 1) → ℕ) → ℕ} (hr : Antitone r) :
    ∃ T, ∀ t ≥ T, ∀ b : Fin d → ℕ, r (Fin.cons t b) = r (Fin.cons T b) := by
  by_contra! h
  choose t ht b hb using h
  have hlt T : r (Fin.cons (t T) (b T)) < r (Fin.cons T (b T)) :=
    (hr (Fin.cons_le_cons.2 ⟨ht T, le_rfl⟩)).lt_of_ne (hb T)
  obtain ⟨g, hg⟩ := (wellQuasiOrdered_le (α := Fin d → ℕ)).exists_monotone_subseq b
  obtain ⟨m, hm⟩ := exists_minimalFor_of_wellFoundedLT (fun _ : ℕ => True)
    (fun m => r (Fin.cons (g m) (b (g m)))) ⟨0, trivial⟩
  let k := max m (t (g m))
  have hk : r (Fin.cons (g k) (b (g k))) ≤ r (Fin.cons (t (g m)) (b (g m))) :=
    hr (Fin.cons_le_cons.2 ⟨(le_max_right _ _).trans (g.strictMono.id_le k),
      hg _ _ (le_max_left _ _)⟩)
  exact (hk.trans_lt (hlt _)).not_ge (hm.2 trivial (hk.trans (hlt _).le))

/-- The generating function of the sums of `r` splits by whether the first entry is zero. -/
theorem mk_sum_antidiagonalTuple_succ {d : ℕ} (r : (Fin (d + 1) → ℕ) → ℕ) :
    PowerSeries.mk (fun n => ((∑ a ∈ Nat.antidiagonalTuple (d + 1) n, r a : ℕ) : ℂ)) =
      PowerSeries.mk (fun n =>
        ((∑ b ∈ Nat.antidiagonalTuple d n, r (Fin.cons 0 b) : ℕ) : ℂ)) +
      PowerSeries.X * PowerSeries.mk (fun n => ((∑ a ∈ Nat.antidiagonalTuple (d + 1) n,
        r (Fin.cons (a 0 + 1) (Fin.tail a)) : ℕ) : ℂ)) := by
  ext n
  cases n with
  | zero => simp [sum_antidiagonalTuple_succ]
  | succ n =>
    rw [map_add, PowerSeries.coeff_succ_X_mul]
    simp [sum_antidiagonalTuple_succ, Nat.sum_antidiagonal_succ]

/-- The generating function of the sums of an antitone function of `d` arguments is a polynomial
divided by `(1 - X) ^ d`. -/
theorem exists_polynomial_one_sub_X_pow_mul {d : ℕ} {r : (Fin d → ℕ) → ℕ} (hr : Antitone r) :
    ∃ p : Polynomial ℂ, (1 - PowerSeries.X) ^ d * PowerSeries.mk
      (fun n => ((∑ a ∈ Nat.antidiagonalTuple d n, r a : ℕ) : ℂ)) = (p : PowerSeries ℂ) := by
  induction d with
  | zero =>
    refine ⟨Polynomial.C (r ![] : ℂ), ?_⟩
    ext n
    cases n <;> simp
  | succ d ih =>
    obtain ⟨T, hT⟩ := exists_forall_cons_eq hr
    induction T generalizing r with
    | zero =>
      obtain ⟨p, hp⟩ := ih (r := fun b => r (Fin.cons 0 b))
        fun a b h => hr (Fin.cons_le_cons.2 ⟨le_rfl, h⟩)
      have h := mk_sum_antidiagonalTuple_succ r
      have ha (a : Fin (d + 1) → ℕ) : r (Fin.cons (a 0 + 1) (Fin.tail a)) = r a := by
        rw [hT _ (Nat.zero_le _), ← hT _ (Nat.zero_le (a 0)), Fin.cons_self_tail]
      simp only [ha] at h
      refine ⟨p, ?_⟩
      rw [← hp, pow_succ, mul_assoc, sub_mul, one_mul, sub_eq_of_eq_add h]
    | succ T ihT =>
      obtain ⟨p, hp⟩ := ih (r := fun b => r (Fin.cons 0 b))
        fun a b h => hr (Fin.cons_le_cons.2 ⟨le_rfl, h⟩)
      obtain ⟨q, hq⟩ := ihT (r := fun a => r (Fin.cons (a 0 + 1) (Fin.tail a)))
        (fun a b h => hr (Fin.cons_le_cons.2 ⟨by simpa using h 0, fun i => h i.succ⟩))
        (fun t ht b => by simpa using hT (t + 1) (by omega) b)
      refine ⟨(1 - .X) * p + .X * q, ?_⟩
      rw [mk_sum_antidiagonalTuple_succ, mul_add, pow_succ', mul_assoc, hp, ← mul_assoc,
        mul_comm _ PowerSeries.X, mul_assoc, ← pow_succ', hq]
      simp

/-- **The sums of an antitone function over the tuples of total `n` are a polynomial in `n`** for
large `n`. -/
theorem exists_polynomial_sum_antidiagonalTuple {d : ℕ} {r : (Fin d → ℕ) → ℕ} (hr : Antitone r) :
    ∃ (P : Polynomial ℂ) (N : ℕ), ∀ n ≥ N,
      ((∑ a ∈ Nat.antidiagonalTuple d n, r a : ℕ) : ℂ) = P.eval (n : ℂ) := by
  obtain ⟨p, hp⟩ := exists_polynomial_one_sub_X_pow_mul hr
  refine ⟨p.hilbertPoly d, p.natDegree + 1, fun n hn => ?_⟩
  rw [← Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval d (by omega), ← hp,
    ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, mul_right_comm, Units.inv_eq_val_inv,
    Units.inv_mul, one_mul, PowerSeries.coeff_mk]

end FurtherProofs.QuiverAzumaya
