import Mathlib.NumberTheory.FLT.MasonStothers
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination

/-!
# Exceptional units of a punctured line

The unit equation `u - v = 1` has only finitely many non-constant solutions in the ring of functions
on the affine line without the zeros of a polynomial.

## Main results

* `FurtherNotions.StableMap.finite_exceptionalUnits`: there are only finitely many non-constant units
  `u` of `k[X, 1/f]` such that `u - 1` is a unit as well.
-/

open Polynomial UniqueFactorizationMonoid

namespace FurtherNotions.StableMap

variable {k : Type*} [Field k] {f : k[X]}

/-- A polynomial that divides a power of `f` divides the power whose exponent is its degree. -/
theorem dvd_pow_natDegree {n N : ℕ} {g : k[X]} (hf : f ≠ 0) (hg : g ∣ f ^ N)
    (hn : g.natDegree ≤ n) : g ∣ f ^ n := by
  induction n generalizing g with
  | zero =>
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (Nat.le_zero.1 hn)
    have hc : c ≠ 0 := by
      rintro rfl
      rw [C_0] at hg
      exact pow_ne_zero N hf (zero_dvd_iff.1 hg)
    exact (isUnit_C.2 hc.isUnit).dvd
  | succ n ih =>
    by_cases hu : IsUnit g
    · exact hu.dvd
    have hg0 : g ≠ 0 := fun h => pow_ne_zero N hf (zero_dvd_iff.1 (h ▸ hg))
    obtain ⟨p, hp, g, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu hg0
    have hp' : p ∣ f := hp.prime.dvd_of_dvd_pow ((dvd_mul_right p g).trans hg)
    rw [natDegree_mul hp.ne_zero (right_ne_zero_of_mul hg0)] at hn
    rw [pow_succ']
    exact mul_dvd_mul hp' (ih ((dvd_mul_left g p).trans hg) (by
      have := hp.natDegree_pos
      omega))

variable [CharZero k]

/-- Coprime divisors of powers of `f` whose difference is of this kind have degree less than `f`,
unless they are constant. -/
theorem natDegree_lt_of_dvd_pow {P Q R : k[X]} (hf : f ≠ 0) {a b c : ℕ} (hP : P ∣ f ^ a)
    (hQ : Q ∣ f ^ b) (hR : R ∣ f ^ c) (hPQ : IsCoprime P Q) (h : P - Q = R)
    (hn : P.natDegree ≠ 0 ∨ Q.natDegree ≠ 0) :
    P.natDegree < f.natDegree ∧ Q.natDegree < f.natDegree ∧ R.natDegree < f.natDegree := by
  classical
  have h0 {S : k[X]} {n : ℕ} (hS : S ∣ f ^ n) : S ≠ 0 := fun h =>
    pow_ne_zero n hf (zero_dvd_iff.1 (h ▸ hS))
  have hdvd : P * -Q * -R ∣ f ^ (a + b + c) := by
    rw [pow_add, pow_add]
    exact mul_dvd_mul (mul_dvd_mul hP (neg_dvd.2 hQ)) (neg_dvd.2 hR)
  have hrad : (radical (P * -Q * -R)).natDegree ≤ f.natDegree :=
    natDegree_le_of_dvd (((radical_dvd_radical hdvd (pow_ne_zero _ hf)).trans
      radical_pow_dvd).trans radical_dvd_self) hf
  rcases Polynomial.abc (h0 hP) (neg_ne_zero.2 (h0 hQ)) (neg_ne_zero.2 (h0 hR)) hPQ.neg_right
    (by rw [← h]; ring) with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, -⟩
  · rw [natDegree_neg] at h₂ h₃
    omega
  · rw [derivative_neg, neg_eq_zero] at h₂
    exact (hn.elim (· (derivative_eq_zero.1 h₁)) (· (derivative_eq_zero.1 h₂))).elim

variable (f) (A : Type*) [CommRing A] [Algebra k[X] A] [IsLocalization.Away f A]

omit [CharZero k] in
/-- A unit in the ring of fractions divides a power of the denominator. -/
theorem exists_dvd_pow_of_isUnit (hf : f ≠ 0) {P : k[X]} (h : IsUnit (algebraMap k[X] A P)) :
    ∃ n, P ∣ f ^ n := by
  obtain ⟨v, hv⟩ := h.exists_right_inv
  obtain ⟨n, q, hq⟩ := IsLocalization.Away.surj f v
  have hinj : Function.Injective (algebraMap k[X] A) := IsLocalization.injective A
    (M := Submonoid.powers f) (Submonoid.powers_le.2 (mem_nonZeroDivisors_of_ne_zero hf))
  refine ⟨n, q, hinj ?_⟩
  rw [map_mul, ← hq, ← mul_assoc, hv, one_mul, map_pow]

/-- **The unit equation of a punctured line** has finitely many non-constant solutions. -/
theorem finite_exceptionalUnits (hf : f ≠ 0) :
    {u : A | IsUnit u ∧ IsUnit (u - 1) ∧ ∀ c : k, u ≠ algebraMap k[X] A (C c)}.Finite := by
  classical
  have hunit {Q : k[X]} {n : ℕ} (hQ : Q ∣ f ^ n) : IsUnit (algebraMap k[X] A Q) :=
    isUnit_of_dvd_unit (map_dvd _ hQ) (by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit f).pow n)
  let T := {g : k[X] // g.Monic ∧ g ∣ f ^ f.natDegree}
  have : Finite T := @Finite.of_fintype _ (fintypeSubtypeMonicDvd _ (pow_ne_zero _ hf))
  let S (t : T × T × T) : Set A := {u | (∀ c : k, u ≠ algebraMap k[X] A (C c)) ∧
    IsCoprime t.1.1 t.2.1.1 ∧ ∃ c d : k, u * algebraMap k[X] A t.2.1.1 =
      algebraMap k[X] A (C c * t.1.1) ∧ C c * t.1.1 - t.2.1.1 = C d * t.2.2.1}
  refine (Set.finite_iUnion (f := S) fun t => Set.Subsingleton.finite ?_).subset ?_
  · rintro u ⟨hu, hco, c, d, h₁, h₂⟩ v ⟨hv, -, c', d', h₁', h₂'⟩
    by_cases hc : c = c'
    · subst hc
      exact (hunit t.2.1.2.2).mul_right_cancel (h₁.trans h₁'.symm)
    have hc' : c - c' ≠ 0 := sub_ne_zero.2 hc
    have hd : C (c - c') * t.1.1 = C (d - d') * t.2.2.1 := by
      rw [C_sub, C_sub]
      linear_combination h₂ - h₂'
    have hd0 : d - d' ≠ 0 := by
      intro h0
      rw [h0, C_0, zero_mul, mul_eq_zero, C_eq_zero] at hd
      exact hd.elim hc' t.1.2.1.ne_zero
    have h₃ : t.2.2.1 = C ((d - d')⁻¹ * (c - c')) * t.1.1 := by
      rw [C_mul, mul_assoc, hd, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hd0, C_1, one_mul]
    have h₄ : t.2.1.1 = t.1.1 * C (c - d * ((d - d')⁻¹ * (c - c'))) := by
      rw [C_sub, C_mul]
      linear_combination -h₂ - C d * h₃
    have h₅ : t.1.1 = 1 := t.1.2.1.isUnit_iff.1 (hco.isUnit_of_dvd' dvd_rfl ⟨_, h₄⟩)
    have h₆ : t.2.1.1 = 1 := by
      have := t.2.1.2.1
      rw [h₅, one_mul] at h₄
      rw [h₄, Monic, leadingCoeff_C] at this
      rw [h₄, this, C_1]
    exact (hu c (by simpa [h₅, h₆] using h₁)).elim
  · rintro u ⟨hu, hu', hc⟩
    obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj f u
    obtain ⟨P, Q, g, hPQ, rfl, hgQ⟩ := exists_reduced_factors' p (f ^ n) (pow_ne_zero n hf)
    have hPQ := isRelPrime_iff_isCoprime.1 hPQ
    have hQ : Q ∣ f ^ n := ⟨g, by rw [← hgQ, mul_comm]⟩
    have hP' : u * algebraMap k[X] A Q = algebraMap k[X] A P := by
      refine (hunit (n := n) ⟨Q, hgQ.symm⟩).mul_left_cancel ?_
      rw [← map_mul, ← hp, ← map_pow, ← hgQ, map_mul]
      ring
    obtain ⟨a, hP⟩ := exists_dvd_pow_of_isUnit f A hf (hP' ▸ hu.mul (hunit hQ))
    obtain ⟨b, hR⟩ := exists_dvd_pow_of_isUnit f A hf (P := P - Q) (by
      rw [map_sub, ← hP', ← sub_one_mul]
      exact hu'.mul (hunit hQ))
    have hn : P.natDegree ≠ 0 ∨ Q.natDegree ≠ 0 := by
      by_contra! h
      obtain ⟨x, rfl⟩ := natDegree_eq_zero.1 h.1
      obtain ⟨y, rfl⟩ := natDegree_eq_zero.1 h.2
      refine hc (x * y⁻¹) ((hunit hQ).mul_right_cancel ?_)
      have hy : y ≠ 0 := fun h0 => pow_ne_zero n hf (zero_dvd_iff.1 (by simpa [h0] using hQ))
      rw [hP', ← map_mul, ← C_mul, inv_mul_cancel_right₀ hy]
    obtain ⟨h₁, h₂, h₃⟩ := natDegree_lt_of_dvd_pow hf hP hQ hR hPQ rfl hn
    have hmonic {S : k[X]} {m : ℕ} (hS : S ∣ f ^ m) (hlt : S.natDegree < f.natDegree) :
        ∃ s : T, ∃ c : k, c ≠ 0 ∧ S = C c * s.1 := by
      have h0 : S ≠ 0 := fun h => pow_ne_zero m hf (zero_dvd_iff.1 (h ▸ hS))
      have hl := leadingCoeff_ne_zero.2 h0
      have hm : S = C S.leadingCoeff * (S * C S.leadingCoeff⁻¹) := by
        rw [mul_left_comm, ← C_mul, mul_inv_cancel₀ hl, C_1, mul_one]
      exact ⟨⟨_, monic_mul_leadingCoeff_inv h0, (Dvd.intro_left _ hm.symm).trans
        (dvd_pow_natDegree hf hS hlt.le)⟩, _, hl, hm⟩
    obtain ⟨s, x, -, rfl⟩ := hmonic hP h₁
    obtain ⟨s', y, hy, rfl⟩ := hmonic hQ h₂
    obtain ⟨s'', z, -, hz⟩ := hmonic hR h₃
    have hy' : C y * C y⁻¹ = (1 : k[X]) := by rw [← C_mul, mul_inv_cancel₀ hy, C_1]
    refine Set.mem_iUnion.2 ⟨(s, s', s''), hc, hPQ.of_mul_left_right.of_mul_right_right,
      y⁻¹ * x, y⁻¹ * z, ?_, ?_⟩
    · rw [map_mul] at hP'
      have := congrArg (algebraMap k[X] A) hy'
      rw [map_mul, map_one] at this
      rw [C_mul, mul_assoc, map_mul, ← hP']
      linear_combination (-u * algebraMap k[X] A s'.1) * this
    · rw [C_mul, C_mul]
      linear_combination C y⁻¹ * hz + s'.1 * hy'

end FurtherNotions.StableMap
