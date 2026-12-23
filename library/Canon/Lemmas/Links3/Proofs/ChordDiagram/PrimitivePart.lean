/-
The first Eulerian idempotent on chord diagrams with a bounded number of chords.
-/
import Canon.Lemmas.Links3.Hopf.EulerianIdempotent
import Canon.Lemmas.StrandChord.FourTerm
import Canon.Lemmas.StrandChord.PrimitiveProjection

/-!
# The first Eulerian idempotent on chord diagrams

The bialgebra of chord diagrams on strands is graded by the number of chords.  The logarithm of its
identity map, cut off after the `n`-th power, is the first Eulerian idempotent on the diagrams with
at most `n` chords.

## Main results

* `Published3.Links.PrimitivePart.linearCoeff_succ`: the coefficients of the logarithm.
* `Published3.Links.PrimitivePart.primitivePart_eq`: the two projections agree.
-/

namespace Published3.Links.PrimitivePart

open StrandChord StrandChord.ChordAlgebra

/-- The coefficient of `m` in the binomial coefficient `m.choose (k + 1)` is the coefficient of
`x ^ (k + 1)` in the logarithm of `1 + x`. -/
theorem linearCoeff_succ (k : ℕ) : linearCoeff (k + 1) = (-1) ^ k / (k + 1) := by
  have h1 := ascPochhammer_eval_neg_eq_descPochhammer ℚ (-1) k
  rw [neg_neg, ascPochhammer_eval_one] at h1
  have h2 : (descPochhammer ℚ k).eval (-1) = (-1) ^ k * (k.factorial : ℚ) := by
    rw [h1, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have h3 : (descPochhammer ℚ (k + 1)).coeff 1 = (-1) ^ k * (k.factorial : ℚ) := by
    rw [descPochhammer_succ_left, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_comp]
    simpa using h2
  rw [linearCoeff, choosePoly, Polynomial.coeff_C_mul, h3, Nat.factorial_succ]
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  push_cast
  field_simp

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*} [DecidableEq ι]

/-- On the chord diagrams with at most `n` chords the logarithm of the identity map that is cut off
after the `n`-th power is the first Eulerian idempotent of the graded bialgebra of chord
diagrams. -/
theorem primitivePart_eq [GradedBialgebra (degreePart R ι)] {m n : ℕ} (hmn : m ≤ n)
    {x : ChordAlgebra R ι} (hx : x ∈ degreePart R ι m) :
    primitivePart R ι n x = eulerianIdempotent (degreePart R ι) x := by
  have h0 := degreePart_zero R ι
  have hJ : ∀ b ∈ degreePart R ι 0, idSubOne R ι b = 0 := by
    intro b hb
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (h0.le hb)
    rw [← map_one (of R ι)]
    change (idSubOne R ι).ofConv _ = 0
    rw [map_smul]
    exact (congrArg (s • ·) ((idSubOne_apply_of 1).trans (if_pos Diagram.degree_one))).trans
      (smul_zero s)
  rw [Eulerian.eulerianIdempotent_of_mem _ h0 hx, primitivePart, LinearMap.sum_apply,
    Finset.sum_range_succ', linearCoeff_zero, map_zero, zero_smul, LinearMap.zero_apply, add_zero]
  refine (Finset.sum_subset (Finset.range_subset_range.2 hmn) fun k _ hk => ?_).symm.trans
    (Finset.sum_congr rfl fun k _ => by rw [linearCoeff_succ]; rfl)
  rw [LinearMap.smul_apply]
  exact (congrArg _ (Eulerian.convPow_eq_zero (degreePart R ι) hJ (k + 1) m
    (by rw [Finset.mem_range] at hk; omega) x hx)).trans (smul_zero _)

end Published3.Links.PrimitivePart
