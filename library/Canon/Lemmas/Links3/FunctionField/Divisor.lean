/-
Divisors of function fields of one variable: their degrees and the principal divisors.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch
import Canon.Lemmas.Links3.FunctionField.Order
import Canon.Published3.FunctionField.Divisor
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Divisors of a function field of one variable

In a function field of one variable the coefficients of the divisor of an element are its orders.
Over an algebraically closed field every place has degree one and every principal divisor has degree
zero. The place of `k(X)` of an irreducible polynomial has the degree of the polynomial.

## Main results

* `Published3.FunctionField.principalDivisor_apply`.
* `Published3.FunctionField.placeDegree_eq_one`.
* `Published3.FunctionField.degree_principalDivisor`.
* `Published3.FunctionField.placeDegree_placeOfPrime`.
-/

open AlgebraicSet CurveField IsDedekindDomain Polynomial

namespace Published3.FunctionField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The coefficients of a principal divisor with finite support. -/
theorem principalDivisor_apply_of_finite {f : K}
    (h : (Function.support fun x : Place k K => x.ord f).Finite) (x : Place k K) :
    principalDivisor f x = x.ord f := by
  rw [principalDivisor, dif_pos h]
  rfl

/-- The coefficients of a principal divisor in a function field of one variable. -/
theorem principalDivisor_apply [IsCurveField k K] (f : K) (x : Place k K) :
    principalDivisor f x = x.ord f :=
  principalDivisor_apply_of_finite (finite_support_ord f) x

/-- The coefficient of a divisor bounds the poles of the elements of its lattice. -/
theorem mem_divisorLattice {D : Place k K →₀ ℤ} {x : Place k K} {f : K} :
    f ∈ divisorLattice D x ↔ f = 0 ∨ -D x ≤ x.ord f :=
  Iff.rfl

/-- The degree is additive. -/
theorem degree_add (D E : Place k K →₀ ℤ) : degree (D + E) = degree D + degree E :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

/-- The degree of a multiple of a place. -/
theorem degree_single (x : Place k K) (n : ℤ) :
    degree (Finsupp.single x n) = n * placeDegree x :=
  Finsupp.sum_single_index (zero_mul _)

/-- A place has degree one if every element of its ring has a value among the constants. -/
theorem placeDegree_eq_one_of_forall (x : Place k K)
    (h : ∀ a : x.ring, ∃ c : k, a - algebraMap k x.ring c ∈ IsLocalRing.maximalIdeal x.ring) :
    placeDegree x = 1 := by
  refine finrank_eq_one (1 : IsLocalRing.ResidueField x.ring) one_ne_zero fun w => ?_
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective w
  obtain ⟨c, hc⟩ := h a
  refine ⟨c, ?_⟩
  rw [← Algebra.algebraMap_eq_smul_one]
  exact ((Ideal.Quotient.eq).2 hc).symm

/-- The places over an algebraically closed field have degree one. -/
theorem placeDegree_eq_one [IsAlgClosed k] [IsCurveField k K] (x : Place k K) :
    placeDegree x = 1 :=
  placeDegree_eq_one_of_forall x (exists_sub_algebraMap_mem_maximalIdeal x)

/-- Over an algebraically closed field the degree is the sum of the coefficients. -/
theorem degree_eq_sum [IsAlgClosed k] [IsCurveField k K] (D : Place k K →₀ ℤ) :
    degree D = D.sum fun _ n => n := by
  simp only [degree, placeDegree_eq_one, Nat.cast_one, mul_one]

/-- **A principal divisor has degree zero.** -/
theorem degree_principalDivisor [IsAlgClosed k] [IsCurveField k K] (f : K) :
    degree (principalDivisor f : Place k K →₀ ℤ) = 0 := by
  have h : (principalDivisor f : Place k K →₀ ℤ) = principal f :=
    Finsupp.ext fun x => principalDivisor_apply f x
  rw [degree_eq_sum, h]
  exact degree_principal f

/-- The degree of the place of `k(X)` of an irreducible polynomial is that of the polynomial. -/
theorem placeDegree_placeOfPrime (u : HeightOneSpectrum k[X]) {p : k[X]}
    (hp : u.asIdeal = Ideal.span {p}) : placeDegree (placeOfPrime u) = p.natDegree := by
  set x := placeOfPrime u
  have hmem : ∀ q : k[X], algebraMap k[X] (RatFunc k) q ∈ x.ring := fun q => u.valuation_le_one q
  let ι : k[X] →ₐ[k] x.ring :=
    { (algebraMap k[X] (RatFunc k)).codRestrict x.ring.toSubring hmem with
      commutes' := fun c => Subtype.ext (IsScalarTower.algebraMap_apply k k[X] (RatFunc k) c).symm }
  let φ : k[X] →ₐ[k] IsLocalRing.ResidueField x.ring :=
    (IsScalarTower.toAlgHom k x.ring (IsLocalRing.ResidueField x.ring)).comp ι
  have hφ : ∀ q, φ q = IsLocalRing.residue x.ring (ι q) := fun q => rfl
  have hker : ∀ q, φ q = 0 ↔ q ∈ u.asIdeal := fun q => by
    rw [hφ, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
      ← u.valuation_lt_one_iff_mem (K := RatFunc k)]
    exact (u.valuation (RatFunc k)).isEquiv_valuation_valuationSubring.symm.lt_one_iff_lt_one
  have hsurj : Function.Surjective φ := fun w => by
    obtain ⟨⟨z, hz⟩, rfl⟩ := IsLocalRing.residue_surjective w
    obtain ⟨a, ⟨b, hb⟩, hab⟩ := u.exists_primeCompl_mul_eq_of_integer z hz
    -- the denominator has an inverse modulo the prime
    obtain ⟨c, y, hy, hc⟩ := u.isMaximal.exists_inv hb
    have hbc : φ b * φ c = 1 := by
      rw [← map_mul, ← map_one φ, ← hc, map_add, (hker y).2 hy, add_zero, mul_comm]
    have hz' : IsLocalRing.residue x.ring ⟨z, hz⟩ * φ b = φ a := by
      rw [hφ, hφ, ← map_mul]
      exact congrArg _ (Subtype.ext hab)
    refine ⟨a * c, ?_⟩
    rw [map_mul, ← hz', mul_assoc, hbc, mul_one]
  have hk : RingHom.ker φ = Ideal.span {p} := by
    rw [← hp]
    exact Ideal.ext hker
  rw [← finrank_quotient_span_eq_natDegree, ← hk]
  exact (Ideal.quotientKerAlgEquivOfSurjective hsurj).toLinearEquiv.finrank_eq.symm

end Published3.FunctionField
