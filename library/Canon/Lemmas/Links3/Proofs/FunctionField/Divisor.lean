import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch
import Canon.Published3.FunctionField.Divisor

/-!
# Divisors of a curve over an algebraically closed field

The proofs about curve fields use divisors over an algebraically closed field, where every place has
the degree one.  They are the official ones.

## Main results

* `Published3.Links.Divisor.placeDegree_eq_one`: every place has the degree one.
* `Published3.Links.Divisor.degree_eq`: the degrees of divisors.
* `Published3.Links.Divisor.principal_eq`: the principal divisors.
* `Published3.Links.Divisor.divisorLattice_eq`: the local lattices of a divisor.
-/

open AlgebraicSet Published3.FunctionField

namespace Published3.Links.Divisor

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The local lattices of a divisor agree. -/
theorem divisorLattice_eq (D : Place k K →₀ ℤ) (x : Place k K) :
    CurveField.divisorLattice D x = divisorLattice D x :=
  rfl

variable [IsAlgClosed k] [CurveField.IsCurveField k K]

/-- Over an algebraically closed field every place has the degree one. -/
theorem placeDegree_eq_one (x : Place k K) : placeDegree x = 1 := by
  refine finrank_eq_one (1 : IsLocalRing.ResidueField x.ring) one_ne_zero fun a => ?_
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
  obtain ⟨c, hc⟩ := CurveField.exists_sub_algebraMap_mem_maximalIdeal x a
  refine ⟨c, ?_⟩
  rw [← Algebra.algebraMap_eq_smul_one]
  exact (Ideal.Quotient.eq.2 hc).symm

/-- The degrees of a divisor agree. -/
theorem degree_eq (D : Place k K →₀ ℤ) : CurveField.degree D = degree D := by
  simp [CurveField.degree, degree, placeDegree_eq_one]

/-- The principal divisors agree. -/
theorem principal_eq (f : K) : CurveField.principal (k := k) f = principalDivisor f :=
  (dif_pos (CurveField.finite_setOf_ord_ne_zero f)).symm

end Published3.Links.Divisor
