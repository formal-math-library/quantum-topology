/-
Expansions of the functions of a smooth affine curve at finitely many points.
-/
import Canon.ClassicalLanglands.FormalDiscAtPoint
import Canon.Lemmas.Unicity.Density
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Expansions at the zeros of a function

The functions of a smooth affine curve over an algebraically closed field have expansions at each
point, which approximate all power series at finitely many points and see divisibility by a function
with zeros only there.

## Main results

* `AlgHom.pow_dvd_expansionAt_iff`: the order of the expansion.
* `exists_expansion`: the expansion at a point.
* `exists_discs`: **the expansions at the zeros of a function.**
-/

open IsLocalRing IsDedekindDomain
open scoped PowerSeries WithZero

universe u

namespace AlgHom

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] (ε : A →ₐ[k] k) (t : A)
  (hε : RingHom.ker ε = Ideal.span {t}) (ht : t ∈ nonZeroDivisors A)

/-- The expansion begins with the power of `X` by which the function is divisible by `t`. -/
theorem pow_dvd_expansionAt_iff (n : ℕ) (f : A) :
    PowerSeries.X ^ n ∣ expansionAt ε t hε ht f ↔ t ^ n ∣ f := by
  have h₁ (f : A) : expansionAt ε t hε ht f =
      PowerSeries.C (ε f) + PowerSeries.X * expansionAt ε t hε ht (divAt ε t hε f) :=
    expansionSeries_eq ε t hε f
  have h₂ : ε t = 0 := (RingHom.mem_ker (f := ε)).1 (hε ▸ Ideal.mem_span_singleton_self t)
  have h₃ : PowerSeries.X ∣ expansionAt ε t hε ht t := ⟨_, by rw [h₁, h₂, map_zero, zero_add]⟩
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ ?_⟩
  · induction n generalizing f with
    | zero => simp
    | succ n ih =>
      have h₄ : ε f = 0 := by
        have h₅ := (PowerSeries.X_dvd_iff.1 ((dvd_pow_self _ n.succ_ne_zero).trans h))
        rw [h₁] at h₅
        simpa using h₅
      rw [h₁, h₄, map_zero, zero_add, pow_succ',
        mul_dvd_mul_iff_left PowerSeries.X_ne_zero] at h
      have h₅ := divAt_mul ε t hε f
      rw [h₄, map_zero, sub_zero] at h₅
      rw [← h₅, pow_succ]
      exact mul_dvd_mul_right (ih _ h) t
  · rw [map_mul, map_pow]
    exact (pow_dvd_pow_of_dvd h₃ n).mul_right _

end AlgHom

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A]
  [Algebra k A] [Algebra.FiniteType k A]

/-- The functions of a smooth affine curve over an algebraically closed field have an expansion at
each point, which sees the powers of the ideal of the point. -/
theorem exists_expansion (v : HeightOneSpectrum A) : ∃ φ : A →ₐ[k] k⟦X⟧,
    ∀ (n : ℕ) (a : A), PowerSeries.X ^ n ∣ φ a ↔ a ∈ v.asIdeal ^ n := by
  have := v.isMaximal
  obtain ⟨z, hz⟩ := Unicity.exists_algHom_ker_eq (k := k) v.asIdeal
  let B := Localization.AtPrime v.asIdeal
  let ε : B →ₐ[k] k := IsLocalization.liftAlgHom (M := v.asIdeal.primeCompl) (f := z)
    fun y ↦ isUnit_iff_ne_zero.2 fun h ↦ y.2 (hz.le h)
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A v.ne_bot B
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible B
  have hε : RingHom.ker ε = Ideal.span {t} := (eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective ε fun c ↦ ⟨algebraMap k B c, ε.commutes c⟩)).trans
      ht.maximalIdeal_eq
  refine ⟨(AlgHom.expansionAt ε t hε (mem_nonZeroDivisors_of_ne_zero ht.ne_zero)).comp
    (IsScalarTower.toAlgHom k A B), fun n a ↦ ?_⟩
  rw [AlgHom.comp_apply, AlgHom.pow_dvd_expansionAt_iff, ← Ideal.mem_span_singleton,
    ← Ideal.span_singleton_pow, ← ht.maximalIdeal_eq,
    ← IsLocalization.AtPrime.under_maximalIdeal_pow v.asIdeal B n]
  rfl

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- Every power series is approximated by expansions at a point. -/
theorem exists_pow_dvd_sub {v : HeightOneSpectrum A} {φ : A →ₐ[k] k⟦X⟧}
    (hφ : ∀ (n : ℕ) (a : A), PowerSeries.X ^ n ∣ φ a ↔ a ∈ v.asIdeal ^ n) (f : k⟦X⟧) (n : ℕ) :
    ∃ a, PowerSeries.X ^ n ∣ φ a - f := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, g, hg⟩ := ih
    obtain ⟨s, h₁, h₂⟩ := v.asIdeal.exists_mem_pow_notMem_pow_succ v.ne_bot v.isPrime.ne_top n
    obtain ⟨h, hh⟩ := (hφ n s).2 h₁
    have h₃ : PowerSeries.constantCoeff h ≠ 0 := fun h₄ ↦ h₂ ((hφ _ _).1 (by
      rw [hh, pow_succ]
      exact mul_dvd_mul_left _ (PowerSeries.X_dvd_iff.2 h₄)))
    refine ⟨a - (PowerSeries.constantCoeff g / PowerSeries.constantCoeff h) • s, ?_⟩
    rw [map_sub, map_smul, hh, sub_right_comm, hg, ← mul_smul_comm, ← mul_sub, pow_succ]
    refine mul_dvd_mul_left _ (PowerSeries.X_dvd_iff.2 ?_)
    rw [map_sub, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C,
      div_mul_cancel₀ _ h₃, sub_self]

/-- **The expansions at the zeros of a function** on a smooth affine curve approximate all families
of power series and see divisibility by the powers of the function. -/
theorem exists_discs (b : A) (hb : b ≠ 0) :
    ∃ (S : Type u) (_ : Finite S) (φ : S → (A →ₐ[k] k⟦X⟧)),
      (∀ v, φ v b ≠ 0) ∧ (∀ v, PowerSeries.X ∣ φ v b) ∧
      (∀ (f : S → k⟦X⟧) (n : ℕ), ∃ a, ∀ v, PowerSeries.X ^ n ∣ φ v a - f v) ∧
      ∀ (a : A) (n : ℕ), (∀ v, φ v b ^ n ∣ φ v a) → b ^ n ∣ a := by
  choose φ hφ using exists_expansion (k := k) (A := A)
  have hS : {v : HeightOneSpectrum A | b ∈ v.asIdeal}.Finite := by
    simpa [Ideal.dvd_span_singleton] using
      Ideal.finite_factors (I := Ideal.span {b}) (by simpa using hb)
  refine ⟨{v : HeightOneSpectrum A | b ∈ v.asIdeal}, hS, fun v ↦ φ v, fun v h ↦ hb ?_,
    fun v ↦ by simpa using (hφ v 1 b).2 (by rw [pow_one]; exact v.2), fun f n ↦ ?_, fun a n h ↦ ?_⟩
  · have := Ideal.iInf_pow_eq_bot_of_isDomain v.1.asIdeal v.1.isPrime.ne_top
    rw [← Ideal.mem_bot, ← this, Ideal.mem_iInf]
    exact fun n ↦ (hφ v n b).1 (h ▸ dvd_zero _)
  · choose a ha using fun v : {v : HeightOneSpectrum A | b ∈ v.asIdeal} ↦
      exists_pow_dvd_sub (hφ v) (f v) n
    obtain ⟨c, hc⟩ := exists_forall_sub_mem_ideal (s := hS.toFinset)
      HeightOneSpectrum.asIdeal (fun _ ↦ n) (fun v _ ↦ v.prime)
      (fun v _ w _ h h' ↦ h (HeightOneSpectrum.ext h')) fun v ↦ a ⟨v, hS.mem_toFinset.1 v.2⟩
    refine ⟨c, fun v ↦ ?_⟩
    rw [← sub_add_sub_cancel _ (φ v (a v)), ← map_sub]
    exact dvd_add ((hφ _ _ _).2 (hc v (hS.mem_toFinset.2 v.2))) (ha v)
  · have h₁ (v : HeightOneSpectrum A) (j : ℕ) (hj : b ^ n ∈ v.asIdeal ^ j) :
        a ∈ v.asIdeal ^ j := by
      by_cases hv : b ∈ v.asIdeal
      · exact (hφ v j a).1 (((hφ v j _).2 hj).trans (map_pow (φ v) b n ▸ h ⟨v, hv⟩))
      · obtain rfl : j = 0 := by
          by_contra hj'
          exact hv (v.isPrime.mem_of_pow_mem n (Ideal.pow_le_self hj' hj))
        simp
    have h₂ : b ^ n ≠ 0 := pow_ne_zero n hb
    let K := FractionRing A
    obtain ⟨c, hc⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K
      (algebraMap A K a / algebraMap A K (b ^ n)) fun v ↦ by
        rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.valuation_of_algebraMap, div_le_one₀ (zero_lt_iff.2
            (v.intValuation_ne_zero _ h₂)), v.intValuation_if_neg h₂,
          v.intValuation_le_pow_iff_mem]
        exact h₁ v _ ((v.intValuation_le_pow_iff_mem _ _).1 (v.intValuation_if_neg h₂).le)
    refine ⟨c, IsFractionRing.injective A K ?_⟩
    rw [map_mul, hc, mul_div_cancel₀]
    simpa using h₂
