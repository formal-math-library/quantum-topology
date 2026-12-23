/-
Orders of functions at the points of an étale curve over the line.
-/
import Canon.Lemmas.RingTheory.OpenOrbit
import Canon.Lemmas.StatementNotions.EtaleCohomology.Dedekind
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Orders of functions at points

Let `K` be a field and `A` a Dedekind domain that is étale over `K[X]`. The coordinate `X - p(X)` is
a uniformizer at each point `p : A → K`, which gives the order of a function at `p` in terms of
equations in `A`.

## Main results

* `exists_mul_eq_mul_pow`: the order of a function at a point.
* `dvd_of_pow_eq_span_singleton`, `exists_pow_eq_span_singleton`: if `K` is algebraically closed, a
  function generates an `N`-th power of an ideal if and only if `N` divides all its orders.
* `exists_etale_tensorProduct`: extension of the constants.
-/

open Polynomial TensorProduct IsLocalRing UniqueFactorizationMonoid

namespace ComparisonTheorems.GeometricCanonicalBasis

section Order

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] [Algebra K[X] A]
  [IsScalarTower K K[X] A]

/-- The coordinate of the line, moved to a point of an unramified algebra over the line, generates
the maximal ideal of the local ring of the point. -/
theorem maximalIdeal_localization_ker [Algebra.FiniteType K[X] A]
    [Algebra.FormallyUnramified K[X] A] (p : A →ₐ[K] K) (P : Ideal A) [P.IsPrime]
    (hP : RingHom.ker p = P) :
    maximalIdeal (Localization.AtPrime P) = Ideal.span {algebraMap A _
      (algebraMap K[X] A X - algebraMap K A (p (algebraMap K[X] A X)))} := by
  let a := p (algebraMap K[X] A X)
  let := Localization.AtPrime.algebraOfLiesOver (P.under K[X]) P
  have h := ((Algebra.isUnramifiedAt_iff_map_eq K[X] (P.under K[X]) P).1 inferInstance).2
  have h1 : p.comp (IsScalarTower.toAlgHom K K[X] A) = aeval a :=
    Polynomial.algHom_ext (by simp [a])
  have h2 : P.under K[X] = Ideal.span {X - C a} := by
    ext f
    rw [Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot.def, Ideal.mem_comap, ← hP,
      RingHom.mem_ker]
    exact Eq.congr_left (by simpa using DFunLike.congr_fun h1 f)
  rw [← h, h2, Ideal.map_span, Set.image_singleton, IsScalarTower.algebraMap_apply K[X] A,
    map_sub (algebraMap K[X] A), IsScalarTower.algebraMap_apply K K[X] A, Polynomial.algebraMap_eq]

variable [IsDedekindDomain A] [Algebra.Etale K[X] A] (p : A →ₐ[K] K)

/-- The points of an étale curve over the line are primes of its ideals. -/
theorem prime_ker : Prime (RingHom.ker p) := by
  refine Ideal.prime_of_isPrime (fun h => ?_) (RingHom.ker_isPrime p)
  have h1 : algebraMap K[X] A (X - C (p (algebraMap K[X] A X))) = 0 := by
    rw [← Ideal.mem_bot, ← h, RingHom.mem_ker, map_sub, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
      sub_self]
  exact X_sub_C_ne_zero _ ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).1 h1)

/-- The local rings of an étale curve over the line are discrete valuation rings, with the
coordinate as uniformizer. -/
theorem irreducible_localization_ker (P : Ideal A) [P.IsPrime] (hP : RingHom.ker p = P) :
    IsDiscreteValuationRing (Localization.AtPrime P) ∧ Irreducible (algebraMap A
      (Localization.AtPrime P)
      (algebraMap K[X] A X - algebraMap K A (p (algebraMap K[X] A X)))) := by
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A
    (hP ▸ (prime_ker p).ne_zero) (Localization.AtPrime P)
  exact ⟨this, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2
    (maximalIdeal_localization_ker p P hP)⟩

/-- **Orders at points.** Near a point a nonzero function on an étale curve over the line is a power
of the coordinate, up to functions that do not vanish at the point. -/
theorem exists_mul_eq_mul_pow {f : A} (hf : f ≠ 0) : ∃ (m : ℕ) (g h : A), p g ≠ 0 ∧ p h ≠ 0 ∧
    f * g = h * (algebraMap K[X] A X - algebraMap K A (p (algebraMap K[X] A X))) ^ m := by
  let P := RingHom.ker p
  have : P.IsPrime := RingHom.ker_isPrime p
  obtain ⟨_, h1⟩ := irreducible_localization_ker p P rfl
  have hinj : Function.Injective (algebraMap A (Localization.AtPrime P)) :=
    IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    ((map_ne_zero_iff _ hinj).2 hf) h1
  obtain ⟨h, g, hgh⟩ := IsLocalization.exists_mk'_eq P.primeCompl (u : Localization.AtPrime P)
  refine ⟨m, g, h, g.2, ?_, hinj ?_⟩
  · have h2 := u.isUnit
    rw [← hgh, IsLocalization.AtPrime.isUnit_mk'_iff _ P] at h2
    exact h2
  · rw [map_mul, hu, map_mul, map_pow, ← IsLocalization.mk'_spec (Localization.AtPrime P) h g, hgh]
    ring

variable {p} {f g h : A} {m : ℕ} (hg : p g ≠ 0) (hh : p h ≠ 0)
  (hf : f * g = h * (algebraMap K[X] A X - algebraMap K A (p (algebraMap K[X] A X))) ^ m)

include hg hh hf in
/-- The order of a function at a point is the multiplicity of the point. -/
theorem emultiplicity_ker_span_singleton :
    emultiplicity (RingHom.ker p) (Ideal.span {f}) = m := by
  let P := RingHom.ker p
  have : P.IsPrime := RingHom.ker_isPrime p
  obtain ⟨_, h1⟩ := irreducible_localization_ker p P rfl
  have h2 := maximalIdeal_localization_ker p P rfl
  set t := algebraMap K[X] A X - algebraMap K A (p (algebraMap K[X] A X)) with ht
  have h0 (a : A) (ha : p a ≠ 0) : emultiplicity P (Ideal.span {a}) = 0 :=
    emultiplicity_eq_zero.2 (mt Ideal.dvd_span_singleton.1 ha)
  have htP : emultiplicity P (Ideal.span {t}) = (1 : ℕ) := by
    refine emultiplicity_eq_coe.2 ⟨?_, fun h => ?_⟩
    · rw [pow_one, Ideal.dvd_span_singleton, RingHom.mem_ker, ht, map_sub, AlgHom.commutes,
        Algebra.algebraMap_self_apply, sub_self]
    · have h3 := Ideal.mem_map_of_mem (algebraMap A (Localization.AtPrime P))
        (Ideal.dvd_span_singleton.1 h)
      rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal, h2, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] at h3
      have h4 := (pow_dvd_pow_iff h1.ne_zero h1.not_isUnit).1 (h3.trans (pow_one _).symm.dvd)
      omega
  have h3 := congr_arg (fun a => emultiplicity P (Ideal.span {a})) hf
  simp only [← Ideal.span_singleton_mul_span_singleton, emultiplicity_mul (prime_ker p),
    ← Ideal.span_singleton_pow, emultiplicity_pow (prime_ker p), P, h0 _ hg, h0 _ hh, htP] at h3
  simpa using h3

include hg hh hf in
/-- If a function generates an `N`-th power of an ideal, then `N` divides its orders. -/
theorem dvd_of_pow_eq_span_singleton {N : ℕ} {I : Ideal A} (hI : I ^ N = Ideal.span {f}) :
    N ∣ m := by
  have h1 := emultiplicity_ker_span_singleton hg hh hf
  rw [← hI, emultiplicity_pow (prime_ker p)] at h1
  generalize emultiplicity (RingHom.ker p) I = e at h1
  induction e using ENat.recTopCoe with
  | top =>
    obtain rfl | hN := eq_or_ne N 0
    · rw [Nat.cast_zero, zero_mul] at h1
      exact ⟨0, by exact_mod_cast h1.symm⟩
    · simp [hN] at h1
  | coe e => exact ⟨e, by exact_mod_cast h1.symm⟩

/-- **Powers of ideals on an étale curve.** If `N` divides the orders of a nonzero function at all
points, then it generates the `N`-th power of an ideal. -/
theorem exists_pow_eq_span_singleton [IsAlgClosed K] {N : ℕ} {f : A} (hf : f ≠ 0)
    (hN : ∀ (p : A →ₐ[K] K) (m : ℕ) (g h : A), p g ≠ 0 → p h ≠ 0 →
      f * g = h * (algebraMap K[X] A X - algebraMap K A (p (algebraMap K[X] A X))) ^ m → N ∣ m) :
    ∃ I : Ideal A, I ^ N = Ideal.span {f} := by
  classical
  have hf0 : Ideal.span {f} ≠ ⊥ := by simpa using hf
  have : Algebra.FiniteType K A := .trans (S := K[X]) inferInstance inferInstance
  obtain ⟨u, hu⟩ := Multiset.exists_smul_of_dvd_count (normalizedFactors (Ideal.span {f})) (k := N)
    fun P hP => by
      have hP' := prime_of_normalized_factor P hP
      have := (Ideal.isPrime_of_prime hP').isMaximal hP'.ne_zero
      obtain ⟨p, rfl⟩ := OpenOrbit.exists_ker_eq (k := K) P
      obtain ⟨m, g, h, hg, hh, hfg⟩ := exists_mul_eq_mul_pow p hf
      have h1 := emultiplicity_ker_span_singleton hg hh hfg
      rw [emultiplicity_eq_count_normalizedFactors hP'.irreducible hf0, normalize_eq,
        ENat.natCast_inj] at h1
      exact h1 ▸ hN p m g h hg hh hfg
  exact ⟨u.prod, by rw [← Multiset.prod_nsmul, ← hu, Ideal.prod_normalizedFactors_eq_self hf0]⟩

end Order

attribute [local instance] Polynomial.algebra in
/-- **Extension of the constants** of an étale curve over the line. -/
theorem exists_etale_tensorProduct (K K' A : Type*) [Field K] [Field K'] [Algebra K K'] [CommRing A]
    [Algebra K A] [Algebra K[X] A] [IsScalarTower K K[X] A] [Algebra.Etale K[X] A]
    [IsDomain (K' ⊗[K] A)] : ∃ _ : Algebra K'[X] (K' ⊗[K] A), IsScalarTower K' K'[X] (K' ⊗[K] A) ∧
      Algebra.Etale K'[X] (K' ⊗[K] A) ∧ IsDedekindDomain (K' ⊗[K] A) ∧
      algebraMap K'[X] (K' ⊗[K] A) X = 1 ⊗ₜ algebraMap K[X] A X := by
  let e := Algebra.IsPushout.cancelBaseChangeAlg K K' K[X] K'[X] A
  let : Algebra K'[X] (K' ⊗[K] A) :=
    (e.toRingHom.comp (algebraMap K'[X] (K'[X] ⊗[K[X]] A))).toAlgebra
  have : Algebra.Etale K'[X] (K' ⊗[K] A) := .of_equiv { e with commutes' := fun _ => rfl }
  refine ⟨inferInstance, .of_algebraMap_eq fun c => (e.commutes c).symm, inferInstance,
    StatementNotions.EtaleCohomology.isDedekindDomain_of_formallyUnramified K'[X] _, ?_⟩
  have hX : algebraMap K[X] K'[X] X = X := Polynomial.map_X _
  rw [← Algebra.IsPushout.cancelBaseChangeAlg_tmul K K' K[X] K'[X] A, ← hX]
  exact congr_arg e (Algebra.TensorProduct.tmul_one_eq_one_tmul _)

end ComparisonTheorems.GeometricCanonicalBasis
