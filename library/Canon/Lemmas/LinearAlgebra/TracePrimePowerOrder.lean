/-
Traces of linear maps whose order is a prime power.
-/
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Quotient
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Trace

/-!
# Traces of linear maps of prime power order

Over a field of characteristic zero the eigenvalues of a map `f` with `f ^ p ^ s = 1` are roots
of unity that are congruent to `1` modulo every prime above `p`, so the trace of `f` is congruent
to the dimension.

* `Matrix.not_dvd_card_of_pow_prime_pow_eq_one_of_trace_eq_one`,
  `LinearMap.not_dvd_finrank_of_pow_prime_pow_eq_one_of_trace_eq_one`: such a map of trace `1`
  lives in a dimension that `p` does not divide.
-/

namespace Matrix

/-- A matrix `A` over a field of characteristic zero with `A ^ p ^ s = 1` and trace `1` has a
size that is not divisible by the prime `p`. -/
theorem not_dvd_card_of_pow_prime_pow_eq_one_of_trace_eq_one {k : Type*} [Field k] [CharZero k]
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n k} {p s : ℕ} (hp : p.Prime)
    (hA : A ^ p ^ s = 1) (htr : A.trace = 1) : ¬ p ∣ Fintype.card n := by
  intro hdvd
  have : CharZero (AlgebraicClosure k) :=
    charZero_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective
  set K := AlgebraicClosure k
  set B : Matrix n n K := (algebraMap k K).mapMatrix A with hB
  have hBq : B ^ p ^ s = 1 := by rw [hB, ← map_pow, hA, map_one]
  have hBtr : B.charpoly.roots.sum = 1 := by
    rw [← trace_eq_sum_roots_charpoly, hB, RingHom.mapMatrix_apply, ← map_one (algebraMap k K),
      ← htr]
    simp [Matrix.trace]
  have hroot : ∀ x ∈ B.charpoly.roots, x ^ p ^ s = 1 := by
    intro x hx
    have h1 : x ∈ spectrum K B :=
      mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.mem_roots'.1 hx).2
    have h2 := spectrum.pow_mem_pow (𝕜 := K) B (p ^ s) h1
    rw [hBq] at h2
    rcases isEmpty_or_nonempty n with h | h
    · simp [spectrum.of_subsingleton] at h2
    · simpa [spectrum.one_eq] using h2
  have hq : p ^ s ≠ 0 := (pow_pos hp.pos s).ne'
  let A' := integralClosure ℤ K
  have hint : ∀ x ∈ B.charpoly.roots, x ∈ A' := fun x hx =>
    IsIntegral.of_pow (Nat.pos_of_ne_zero hq) (by rw [hroot x hx]; exact isIntegral_one)
  set m : Multiset A' := B.charpoly.roots.pmap (fun x hx => (⟨x, hx⟩ : A')) hint with hm
  have hmval : m.map (fun x : A' => (x : K)) = B.charpoly.roots := by
    rw [hm, Multiset.map_pmap, Multiset.pmap_eq_map]
    exact Multiset.map_id' _
  have hm1 : m.sum = 1 := by
    have : ((m.sum : A') : K) = 1 := by
      rw [← hBtr, ← hmval]
      exact map_multiset_sum A'.val m
    exact Subtype.ext this
  have hcard : m.card = Fintype.card n := by
    rw [hm, Multiset.card_pmap, IsAlgClosed.card_roots_eq_natDegree,
      B.charpoly_natDegree_eq_dim]
  have hmq : ∀ x ∈ m, x ^ p ^ s = 1 := by
    intro x hx
    have : (x : K) ∈ B.charpoly.roots := hmval ▸ Multiset.mem_map_of_mem _ hx
    exact Subtype.ext (by simpa using hroot _ this)
  let I : Ideal A' := Ideal.span {(p : A')}
  have : Nontrivial (A' ⧸ I) := by
    rw [Ideal.Quotient.nontrivial_iff]
    intro h
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 ((Ideal.eq_top_iff_one I).1 h)
    have hyK : (y : K) * (p : K) = 1 := by simpa using congrArg (fun z : A' => (z : K)) hy
    have hy' : (y : K) = algebraMap ℚ K ((p : ℚ)⁻¹) := by
      rw [eq_inv_of_mul_eq_one_left hyK]
      simp
    have hi : IsIntegral ℤ (algebraMap ℚ K ((p : ℚ)⁻¹)) := hy' ▸ y.2
    have hi' : IsIntegral ℤ ((p : ℚ)⁻¹) :=
      (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).1 hi
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi'
    have hz' : (z : ℚ) * p = 1 := by
      rw [show (z : ℚ) = (p : ℚ)⁻¹ from hz]
      exact inv_mul_cancel₀ (by exact_mod_cast hp.ne_zero)
    have hz'' : z * (p : ℤ) = 1 := by exact_mod_cast hz'
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hz'' with h | h <;>
      · have := h.2
        have := hp.two_le
        omega
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (A' ⧸ I) p := by
    refine (CharP.quotient A' p ?_)
    intro h
    exact (Ideal.Quotient.nontrivial_iff.1 ‹Nontrivial (A' ⧸ I)›)
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self _) h)
  set π := Ideal.Quotient.mk I
  set g : A' → A' ⧸ I := fun x => π x - 1
  have hsum : (m.map g).sum ^ p ^ s = 0 := by
    rw [multiset_sum_pow_char_pow, Multiset.map_map]
    refine Multiset.sum_eq_zero fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    simp only [g, Function.comp_apply]
    rw [sub_pow_char_pow, ← map_pow, hmq x hx, map_one, one_pow, sub_self]
  have hg : (m.map g).sum = 1 := by
    simp only [g]
    rw [Multiset.sum_map_sub, ← map_multiset_sum, hm1, map_one, Multiset.map_const',
      Multiset.sum_replicate, hcard, nsmul_one, (CharP.cast_eq_zero_iff (A' ⧸ I) p _).2 hdvd,
      sub_zero]
  rw [hg, one_pow] at hsum
  exact one_ne_zero hsum

end Matrix

namespace LinearMap

/-- An endomorphism `f` of a finite-dimensional space over a field of characteristic zero with
`f ^ p ^ s = 1` and trace `1` acts in a dimension that is not divisible by the prime `p`. -/
theorem not_dvd_finrank_of_pow_prime_pow_eq_one_of_trace_eq_one {k V : Type*} [Field k]
    [CharZero k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] {f : Module.End k V}
    {p s : ℕ} (hp : p.Prime) (hf : f ^ p ^ s = 1) (htr : LinearMap.trace k V f = 1) :
    ¬ p ∣ Module.finrank k V := by
  classical
  let b := Module.finBasis k V
  have h := Matrix.not_dvd_card_of_pow_prime_pow_eq_one_of_trace_eq_one (k := k)
    (A := LinearMap.toMatrixAlgEquiv b f) (s := s) hp (by rw [← map_pow, hf, map_one])
    (by rw [← htr, LinearMap.trace_eq_matrix_trace k b]; rfl)
  simpa using h

end LinearMap
