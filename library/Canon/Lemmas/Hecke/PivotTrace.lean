/-
The pivot trace of the Hecke algebra on words.
-/
import Canon.Lemmas.Hecke.TensorShapes
import Canon.Lemmas.Hecke.WordTrace

/-!
# The pivot trace on words

Let `K` be a field and `t = s * s`. The Hecke algebra `H_m(t)` acts on the words of length `m`
in `n` letters (`HeckeAlgebraB.TensorRep.rep`). The letter `i` has the pivot weight
`s ^ (n - 1 - 2 i)` (`HeckeAlgebraB.TensorRep.pivotWt`), and the *pivot trace*
`HeckeAlgebraB.TensorRep.pivotTrace` of an element of `H_m(t)` is its weighted trace on words
for these weights: the quantum trace of the `m`-th tensor power of the vector representation of
quantum `GL_n`.

## The pivot trace is a Markov trace

* `pivotTrace_mul_comm`: it is a trace;
* `pivotTrace_incl`: one more strand multiplies it by the sum of the pivot weights;
* `pivotTrace_incl_mul_T`: the Markov property, with the constant `s ^ (n + 1)`.
-/

namespace HeckeAlgebraB

namespace ContentRep

open TensorRep

section Units

variable {R : Type*} [CommRing R]

/-- For a unit `q` of a commutative ring and every letter `a` among `n` letters, the powers
`q ^ (n - 1 - 2 i)`, multiplied by the diagonal coefficients of the exchange operator with
parameter `q ^ 2` on the pairs of letters `(a, i)`, add up to `q ^ (n + 1)`. -/
theorem sum_zp_mul_alpha (q : Rˣ) (n : ℕ) (a : Fin n) :
    ∑ i : Fin n, zp q ((n : ℤ) - 1 - 2 * (i : ℕ)) *
        alpha ((q : R) ^ 2) (fun _ : Fin n => (q : R) ^ 2) a i =
      (q : R) ^ (n + 1) := by
  have hq2 : (q : R) ^ 2 = zp q 2 := (zp_natCast q 2).symm
  have hA : ∀ N : ℕ, zp q ((n : ℤ) - 1 - 2 * (N : ℕ)) * (q : R) ^ 2 =
      zp q ((n : ℤ) + 1 - 2 * (N : ℕ)) := by
    intro N
    rw [hq2, ← zp_add]
    congr 1
    ring
  have hB : ∀ N : ℕ, zp q ((n : ℤ) + 1 - 2 * ((N + 1 : ℕ) : ℤ)) =
      zp q ((n : ℤ) - 1 - 2 * (N : ℕ)) := by
    intro N
    congr 1
    push_cast
    ring
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range N, zp q ((n : ℤ) - 1 - 2 * (i : ℕ)) *
      (if (a : ℕ) = i then (q : R) ^ 2 else if (a : ℕ) < i then 0 else (q : R) ^ 2 - 1) =
      if N ≤ (a : ℕ) then zp q ((n : ℤ) + 1) - zp q ((n : ℤ) + 1 - 2 * (N : ℕ))
      else zp q ((n : ℤ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      rcases lt_trichotomy N (a : ℕ) with h | h | h
      · rw [if_pos h.le, if_pos (Nat.succ_le_of_lt h), if_neg h.ne',
          if_neg (show ¬ (a : ℕ) < N by omega), hB]
        linear_combination hA N
      · rw [if_pos h.le, if_neg (show ¬ N + 1 ≤ (a : ℕ) by omega), if_pos h.symm]
        linear_combination hA N
      · rw [if_neg (show ¬ N ≤ (a : ℕ) by omega), if_neg (show ¬ N + 1 ≤ (a : ℕ) by omega),
          if_neg (show ¬ (a : ℕ) = N by omega), if_pos h, mul_zero, add_zero]
  have e : ∀ i : Fin n, zp q ((n : ℤ) - 1 - 2 * (i : ℕ)) *
      alpha ((q : R) ^ 2) (fun _ : Fin n => (q : R) ^ 2) a i =
      (fun i : ℕ => zp q ((n : ℤ) - 1 - 2 * (i : ℕ)) *
        (if (a : ℕ) = i then (q : R) ^ 2 else if (a : ℕ) < i then 0 else (q : R) ^ 2 - 1)) i := by
    intro i
    simp only [alpha, Fin.ext_iff, Fin.lt_def]
  rw [Finset.sum_congr rfl fun i _ => e i, Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    zp q ((n : ℤ) - 1 - 2 * (i : ℕ)) *
      (if (a : ℕ) = i then (q : R) ^ 2 else if (a : ℕ) < i then 0 else (q : R) ^ 2 - 1)) n,
    key n, if_neg (show ¬ n ≤ (a : ℕ) by have := a.isLt; omega)]
  exact_mod_cast zp_natCast q (n + 1)

end Units

end ContentRep

namespace TensorRep

variable {K : Type*} [Field K]

/-- The pivot weight `s ^ (n - 1 - 2 i)` of the letter `i` among `n` letters. -/
def pivotWt (s : K) (n : ℕ) (i : Fin n) : K :=
  s ^ (n - 1 - (i : ℕ)) / s ^ (i : ℕ)

/-- The pivot weight as an integer power of the unit `s`. -/
theorem pivotWt_eq_zp {s : K} (hs0 : s ≠ 0) (n : ℕ) (i : Fin n) :
    pivotWt s n i = ContentRep.zp (Units.mk0 s hs0) ((n : ℤ) - 1 - 2 * (i : ℕ)) := by
  have hi : (i : ℕ) + 1 ≤ n := i.isLt
  have e : (n : ℤ) - 1 - 2 * (i : ℕ) = ((n - 1 - (i : ℕ) : ℕ) : ℤ) - ((i : ℕ) : ℤ) := by omega
  rw [pivotWt, ContentRep.zp, Units.val_zpow_eq_zpow_val, Units.val_mk0, e, zpow_sub₀ hs0,
    zpow_natCast, zpow_natCast]

/-- **The Markov constant of the pivot weights.** For every letter `a` the pivot weights of the
letters, multiplied by the diagonal coefficients of the exchange operator with parameter
`t = s * s` on the pairs `(a, i)`, add up to `s ^ (n + 1)`. -/
theorem sum_pivotWt_mul_alpha {t s : K} (hs : s * s = t) (hs0 : s ≠ 0) (n : ℕ) (a : Fin n) :
    ∑ i, pivotWt s n i * alpha t (fun _ : Fin n => t) a i = s ^ (n + 1) := by
  have h := ContentRep.sum_zp_mul_alpha (Units.mk0 s hs0) n a
  rw [Units.val_mk0] at h
  have ht : t = s ^ 2 := by rw [← hs, sq]
  rw [← h, ht]
  exact Finset.sum_congr rfl fun i _ => by rw [pivotWt_eq_zp hs0 n i]

/-- The pivot trace of an element of the Hecke algebra with parameter `t = s * s` on the words
of length `m` in `n` letters: the sum over the words `w` of the coefficient of `w` in the image
of `w`, times the product of the pivot weights of the letters of `w`. -/
noncomputable def pivotTrace (n : ℕ) (t s : K) (hs : s * s = t) (m : ℕ) :
    HeckeAlgebraB K (t - 1) t m →ₗ[K] K :=
  (wordTrace (pivotWt s n) m).comp
    (rep (I := Fin n) t s (fun _ => t) hs (fun _ => Or.inl rfl) m).toLinearMap

variable (n : ℕ) (t s : K) (hs : s * s = t)

/-- The pivot trace is the weighted trace on words for the pivot weights. -/
theorem pivotTrace_eq_wordTrace {m : ℕ} (x : HeckeAlgebraB K (t - 1) t m) :
    pivotTrace n t s hs m x = wordTrace (pivotWt s n) m
      (rep (I := Fin n) t s (fun _ => t) hs (fun _ => Or.inl rfl) m x) :=
  rfl

/-- The pivot trace as a sum over the words. -/
theorem pivotTrace_apply {m : ℕ} (x : HeckeAlgebraB K (t - 1) t m) :
    pivotTrace n t s hs m x = ∑ w : Fin m → Fin n, (∏ a, pivotWt s n (w a)) *
      rep (I := Fin n) t s (fun _ => t) hs (fun _ => Or.inl rfl) m x (bas w) w :=
  rfl

/-- The pivot trace of the unit of the Hecke algebra on no strands is `1`. -/
theorem pivotTrace_zero_one : pivotTrace n t s hs 0 1 = 1 := by
  rw [pivotTrace_eq_wordTrace, map_one, wordTrace_one, pow_zero]

/-- The pivot trace is a trace. -/
theorem pivotTrace_mul_comm {m : ℕ} (x y : HeckeAlgebraB K (t - 1) t m) :
    pivotTrace n t s hs m (x * y) = pivotTrace n t s hs m (y * x) :=
  wordTrace_rep_mul_comm (pivotWt s n) t s (fun _ => t) hs (fun _ => Or.inl rfl) x y

/-- The pivot trace along the tower: one more strand multiplies it by the sum of the pivot
weights of the letters. -/
theorem pivotTrace_incl {m : ℕ} (x : HeckeAlgebraB K (t - 1) t m) :
    pivotTrace n t s hs (m + 1) (incl (t - 1) t (Nat.le_succ m) x) =
      (∑ i, pivotWt s n i) * pivotTrace n t s hs m x :=
  wordTrace_rep_incl (pivotWt s n) t s (fun _ => t) hs (fun _ => Or.inl rfl) x

/-- The Markov property of the pivot trace, with the constant `s ^ (n + 1)`. -/
theorem pivotTrace_incl_mul_T (hs0 : s ≠ 0) {m : ℕ} (x : HeckeAlgebraB K (t - 1) t (m + 1)) :
    pivotTrace n t s hs (m + 2)
        (incl (t - 1) t (Nat.le_succ (m + 1)) x * T (t - 1) t (⟨m, by omega⟩ : Fin (m + 2 - 1))) =
      s ^ (n + 1) * pivotTrace n t s hs (m + 1) x :=
  wordTrace_rep_markov (pivotWt s n) t s (fun _ => t) hs (fun _ => Or.inl rfl) (s ^ (n + 1))
    (sum_pivotWt_mul_alpha hs hs0 n) x

end TensorRep

end HeckeAlgebraB
