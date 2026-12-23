/-
The local rings of `ℚ(a, q)` at the roots of unity in `q`.
-/
import Canon.Lemmas.LMOV.Assembly.PrimeFractions
import Canon.Lemmas.LMOV.Congruence.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The local ring at a root of unity

For `N ≥ 1` the elements of `ℚ(a, q)` without a pole along `Φ_N(q) = 0` form a discrete valuation
ring, whose maximal ideal is that of `Φ_N(q)`.  An element `f(q)` is a unit there exactly when
`f` does not vanish at the primitive roots of order `N`; if `q²` has order `n ≥ 2` there, the
hypotheses `LMOV.Congruence.IsRootParam` hold.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Assembly

open Homfly MvPolynomial
open Polynomial (cyclotomic)
open LMOV.Congruence

/-- A polynomial in `q` as a polynomial in `a` and `q`. -/
def qPoly : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  Polynomial.aeval (X 1)

/-- The cyclotomic polynomial in `q`. -/
def rootPoly (N : ℕ) : MvPolynomial (Fin 2) ℚ :=
  qPoly (cyclotomic N ℚ)

/-- The cyclotomic polynomials in `q` are prime. -/
theorem prime_rootPoly {N : ℕ} (hN : 0 < N) : Prime (rootPoly N) := by
  have h : finSuccEquiv ℚ 1 (rootPoly N) =
      Polynomial.C ((uniqueAlgEquiv ℚ (Fin 1)).symm (cyclotomic N ℚ)) := by
    rw [rootPoly, qPoly]
    generalize cyclotomic N ℚ = f
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
    | monomial m c =>
      rw [Polynomial.aeval_monomial, map_mul, map_pow,
        show (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)) c = C c from rfl,
        show finSuccEquiv ℚ 1 (C c) = Polynomial.C (C c) by simp [finSuccEquiv_apply],
        show (1 : Fin 2) = (0 : Fin 1).succ from rfl, finSuccEquiv_X_succ,
        show (uniqueAlgEquiv ℚ (Fin 1)).symm (Polynomial.monomial m c) = C c * X 0 ^ m by
          simp [← Polynomial.C_mul_X_pow_eq_monomial],
        Polynomial.C_mul, Polynomial.C_pow]
  rw [← MulEquiv.prime_iff (finSuccEquiv ℚ 1), h]
  refine Polynomial.prime_C_iff.2 ?_
  rw [MulEquiv.prime_iff (uniqueAlgEquiv ℚ (Fin 1)).symm]
  exact (Polynomial.cyclotomic.irreducible_rat hN).prime

/-- Specialising `a` to one recovers a polynomial in `q`. -/
theorem aeval_qPoly (f : Polynomial ℚ) :
    aeval (![1, Polynomial.X] : Fin 2 → Polynomial ℚ) (qPoly f) = f := by
  rw [qPoly, ← Polynomial.aeval_algHom_apply, aeval_X]
  simp

/-- A primitive root of order `N` detects divisibility by `Φ_N(q)` among the polynomials in
`q`. -/
theorem rootPoly_dvd_qPoly_iff {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {f : Polynomial ℚ} : rootPoly N ∣ qPoly f ↔ Polynomial.aeval ζ f = 0 := by
  rw [← minpoly.dvd_iff, ← Polynomial.cyclotomic_eq_minpoly_rat hζ hN]
  refine ⟨fun h => ?_, fun h => map_dvd qPoly h⟩
  simpa [rootPoly, aeval_qPoly] using
    map_dvd (aeval (![1, Polynomial.X] : Fin 2 → Polynomial ℚ)) h

/-- The powers of `a` and `q` are prime to `Φ_N(q)`. -/
theorem not_rootPoly_dvd_monomial {N : ℕ} (hN : 0 < N) (i j : ℕ) :
    ¬rootPoly N ∣ X 0 ^ i * X 1 ^ j := by
  intro h
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ N := ⟨_, Complex.isPrimitiveRoot_exp N hN.ne'⟩
  have h1 := map_dvd (aeval (![1, Polynomial.X] : Fin 2 → Polynomial ℚ)) h
  rw [rootPoly, aeval_qPoly] at h1
  have h2 : Polynomial.aeval ζ ((Polynomial.X : Polynomial ℚ) ^ j) = 0 :=
    (rootPoly_dvd_qPoly_iff hN hζ).1 (map_dvd qPoly (by simpa using h1))
  simp [hζ.ne_zero hN.ne'] at h2

/-- The fraction field map of `ℚ[a, q]` is injective. -/
theorem algebraMap_AQField_injective :
    Function.Injective (algebraMap (MvPolynomial (Fin 2) ℚ) AQField) :=
  IsFractionRing.injective _ _

variable (N : ℕ) [NeZero N]

/-- The elements of `ℚ(a, q)` without a pole along `Φ_N(q) = 0`. -/
def rootRing : Subalgebra ℚ AQField :=
  { primeFractions (algebraMap (MvPolynomial (Fin 2) ℚ) AQField)
      (prime_rootPoly (NeZero.pos N)) with
    algebraMap_mem' := fun c => by
      rw [IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin 2) ℚ) AQField]
      exact map_mem _ _ _ }

/-- Membership in the ring. -/
theorem mem_rootRing_iff {x : AQField} :
    x ∈ rootRing N ↔ ∃ p d : MvPolynomial (Fin 2) ℚ, ¬rootPoly N ∣ d ∧
      x * algebraMap _ AQField d = algebraMap _ AQField p :=
  Iff.rfl

instance : IsDiscreteValuationRing (rootRing N) :=
  isDiscreteValuationRing_primeFractions (prime_rootPoly (NeZero.pos N))
    algebraMap_AQField_injective

/-- A polynomial as an element of the ring. -/
def rootMap : MvPolynomial (Fin 2) ℚ →+* rootRing N :=
  (algebraMap (MvPolynomial (Fin 2) ℚ) AQField).codRestrict (rootRing N).toSubring
    (map_mem _ (prime_rootPoly (NeZero.pos N)))

/-- The value of `rootMap` in the field. -/
@[simp]
theorem coe_rootMap (b : MvPolynomial (Fin 2) ℚ) :
    (rootMap N b : AQField) = algebraMap _ AQField b :=
  rfl

/-- The units among the polynomials. -/
theorem isUnit_rootMap_iff {b : MvPolynomial (Fin 2) ℚ} :
    IsUnit (rootMap N b) ↔ ¬rootPoly N ∣ b :=
  isUnit_map_iff (prime_rootPoly (NeZero.pos N)) algebraMap_AQField_injective

/-- The variable `q` as a unit of the ring. -/
def rootQ : (rootRing N)ˣ :=
  (((isUnit_rootMap_iff N).2 (by
    simpa using not_rootPoly_dvd_monomial (NeZero.pos N) 0 1 :
      ¬rootPoly N ∣ X 1))).unit

/-- The variable `a` as a unit of the ring. -/
def rootA : (rootRing N)ˣ :=
  (((isUnit_rootMap_iff N).2 (by
    simpa using not_rootPoly_dvd_monomial (NeZero.pos N) 1 0 :
      ¬rootPoly N ∣ X 0))).unit

/-- The unit `q` of the ring is the variable `q`. -/
theorem map_rootQ : Units.map ((rootRing N).val : rootRing N →* AQField) (rootQ N) = AQField.q :=
  Units.ext rfl

/-- The unit `a` of the ring is the variable `a`. -/
theorem map_rootA : Units.map ((rootRing N).val : rootRing N →* AQField) (rootA N) = AQField.a :=
  Units.ext rfl

/-- A polynomial in the unit `q`. -/
theorem aeval_rootQ (f : Polynomial ℚ) :
    Polynomial.aeval (rootQ N : rootRing N) f = rootMap N (qPoly f) := by
  refine Subtype.ext ?_
  rw [coe_rootMap, qPoly, ← Polynomial.aeval_algebraMap_apply,
    ← Subalgebra.coe_val, ← Polynomial.aeval_algHom_apply]
  rfl

variable {N} {ζ : ℂ}

/-- A polynomial in `q` is a unit exactly when it is not zero at the primitive root. -/
theorem isUnit_aeval_rootQ_iff (hζ : IsPrimitiveRoot ζ N) {f : Polynomial ℚ} :
    IsUnit (Polynomial.aeval (rootQ N : rootRing N) f) ↔ Polynomial.aeval ζ f ≠ 0 := by
  rw [aeval_rootQ, isUnit_rootMap_iff, rootPoly_dvd_qPoly_iff (NeZero.pos N) hζ]

/-- The difference `q ^ k - 1` is a unit unless `N` divides `k`. -/
theorem isUnit_rootQ_pow_sub_one {k : ℕ} (hk : ¬N ∣ k) :
    IsUnit ((rootQ N : rootRing N) ^ k - 1) := by
  have hζ := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have := (isUnit_aeval_rootQ_iff hζ (f := Polynomial.X ^ k - 1)).2 (by
    simpa [sub_eq_zero, hζ.pow_eq_one_iff_dvd] using hk)
  simpa using this

/-- The quantum integers `[k]` at `q²` are units unless `N` divides `2 k`. -/
theorem isUnit_qnum_rootQ {k : ℕ} (hk : ¬N ∣ 2 * k) :
    IsUnit (HeckeAlgebraB.ContentRep.qnum (rootQ N ^ 2) k) := by
  have h := isUnit_rootQ_pow_sub_one hk
  rw [pow_mul, ← geom_sum_mul] at h
  rw [HeckeAlgebraB.ContentRep.qnum_natCast]
  simpa using isUnit_of_mul_isUnit_left h

/-- The difference `z` is a unit unless `N` divides `2`. -/
theorem isUnit_skeinZ_rootQ (h2 : ¬N ∣ 2) : IsUnit (skeinZ (rootQ N)) := by
  have h : skeinZ (rootQ N) =
      ((rootQ N)⁻¹ : (rootRing N)ˣ) * ((rootQ N : rootRing N) ^ 2 - 1) := by
    rw [skeinZ, mul_sub, mul_one, sq, ← mul_assoc, Units.inv_mul, one_mul]
  rw [h]
  exact (Units.isUnit _).mul (isUnit_rootQ_pow_sub_one h2)

/-- At the rings of the roots of unity of order at least three the hypotheses on the parameter
hold, with `n` the order of `q²`. -/
theorem isRootParam_rootQ {n : ℕ} (hn : 0 < n) (h2 : ¬N ∣ 2) (hdvd : N ∣ 2 * n)
    (hmin : ∀ k, 0 < k → k < n → ¬N ∣ 2 * k) :
    IsRootParam (rootQ N) n (if N ∣ n then 1 else -1) where
  two_le := by
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      exact absurd hdvd (by simpa using h2)
    · exact h
  isUnit_qnum k hk hkn := isUnit_qnum_rootQ (hmin k hk hkn)
  isUnit_z := isUnit_skeinZ_rootQ h2
  dvd_pow_sub := by
    have hζ := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
    set ζ := Complex.exp (2 * Real.pi * Complex.I / N)
    obtain ⟨ε, hε, hεn, hεR⟩ : ∃ ε : ℚ, ε * ε = 1 ∧ ζ ^ n = ε ∧
        (if N ∣ n then (1 : rootRing N) else -1) = algebraMap ℚ _ ε := by
      by_cases h : N ∣ n
      · exact ⟨1, one_mul 1, by simpa [hζ.pow_eq_one_iff_dvd] using h, by simp [h]⟩
      · refine ⟨-1, by norm_num, ?_, by simp [h]⟩
        have h1 : (ζ ^ n) ^ 2 = 1 := by
          rwa [← pow_mul, hζ.pow_eq_one_iff_dvd, mul_comm]
        rcases sq_eq_one_iff.1 h1 with h' | h'
        · exact absurd ((hζ.pow_eq_one_iff_dvd n).1 h') h
        · simpa using h'
    rw [hεR]
    have hu : IsUnit ((rootQ N : rootRing N) ^ n + algebraMap ℚ _ ε) := by
      have := (isUnit_aeval_rootQ_iff hζ (f := Polynomial.X ^ n + Polynomial.C ε)).2 (by
        rw [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hεn, eq_ratCast]
        have : (ε : ℂ) + ε ≠ 0 := by
          intro h0
          rw [← two_mul, mul_eq_zero] at h0
          have : (ε : ℂ) = 0 := h0.resolve_left two_ne_zero
          simp [Rat.cast_eq_zero.1 this] at hε
        exact this)
      simpa using this
    refine hu.dvd_mul_right.1 ⟨(rootQ N : rootRing N) ^ 2 - 1, ?_⟩
    rw [HeckeAlgebraB.ContentRep.qnum_natCast, Units.val_pow_eq_pow_val, geom_sum_mul, ← pow_mul]
    rw [show ((rootQ N : rootRing N) ^ n - algebraMap ℚ _ ε) *
      ((rootQ N : rootRing N) ^ n + algebraMap ℚ _ ε) =
      (rootQ N : rootRing N) ^ (2 * n) - algebraMap ℚ _ (ε * ε) by rw [map_mul]; ring, hε, map_one]
  mul_self := by split_ifs <;> simp

/-- The image of `t = q²` in the field is not a root of unity. -/
theorem admissible_rootQ :
    HeckeAlgebraB.ContentRep.Admissible
      (Units.map ((rootRing N).val : rootRing N →* AQField) (rootQ N ^ 2)) := fun k => by
  rw [map_pow, map_rootQ, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
    HeckeAlgebraB.ContentRep.qnum_natCast, isUnit_iff_ne_zero, Units.val_pow_eq_pow_val]
  intro h
  have h' : Polynomial.aeval (AQField.q : AQField)
      ((Polynomial.X : Polynomial ℚ) ^ (2 * (k + 1))) =
        Polynomial.aeval (AQField.q : AQField) (1 : Polynomial ℚ) := by
    have := geom_sum_mul ((AQField.q : AQField) ^ 2) (k + 1)
    rw [h, zero_mul, eq_comm, sub_eq_zero, ← pow_mul] at this
    simpa using this
  simpa using congrArg Polynomial.natDegree (AQField.aeval_q_injective h')

end LMOV.Assembly
