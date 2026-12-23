import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Homogeneous components of polynomials

Some rules for the homogeneous components of polynomials whose variables have weights in an
additive group: the component of a product with a homogeneous polynomial, and the behaviour under
substitutions that are compatible with the weights.

## Main results

* `FurtherTheorems.TriplyGraded.weightedHomogeneousComponent_mul`
* `FurtherTheorems.TriplyGraded.isWeightedHomogeneous_aeval`
* `FurtherTheorems.TriplyGraded.weightedHomogeneousComponent_aeval`
-/

open MvPolynomial

namespace FurtherTheorems.TriplyGraded

variable {R ι κ M N : Type*} [CommRing R]

section Product

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The homogeneous component of a product with a homogeneous polynomial is the product with the
component of the complementary degree. -/
theorem weightedHomogeneousComponent_mul [AddCommGroup M] {g : ι → M} {c : MvPolynomial ι R} {e : M}
    (hc : IsWeightedHomogeneous g c e) (d : M) (q : MvPolynomial ι R) :
    weightedHomogeneousComponent g (e + d) (c * q) = c * weightedHomogeneousComponent g d q := by
  classical
  have h := DirectSum.coe_decompose_mul_add_of_left_mem (weightedHomogeneousSubmodule R g)
    (i := e) (j := d) (b := q) (show c ∈ weightedHomogeneousSubmodule R g e from hc)
  rwa [← weightedDecomposition.decompose'_apply, ← weightedDecomposition.decompose'_apply]

end Product

variable [AddCommMonoid M] [AddCommMonoid N] {g : ι → M} {g' : κ → N} {x : ι → MvPolynomial κ R}

/-- The substitution of homogeneous polynomials for the variables maps homogeneous polynomials to
homogeneous polynomials, when it is compatible with the weights. -/
theorem isWeightedHomogeneous_aeval (φ : M →+ N)
    (hx : ∀ i, IsWeightedHomogeneous g' (x i) (φ (g i))) {p : MvPolynomial ι R} {d : M}
    (hp : IsWeightedHomogeneous g p d) : IsWeightedHomogeneous g' (aeval x p) (φ d) := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero =>
    rw [map_zero]
    exact isWeightedHomogeneous_zero _ _ _
  | add p q _ _ hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial s r hs =>
    rw [aeval_monomial, algebraMap_eq]
    refine IsWeightedHomogeneous.C_mul ?_ r
    rw [← hs, Finsupp.weight_apply, Finsupp.sum, map_sum]
    refine IsWeightedHomogeneous.prod _ _ _ fun i _ => ?_
    rw [map_nsmul]
    exact (hx i).pow _

/-- The homogeneous components commute with the substitution of homogeneous polynomials of the same
degrees for the variables. -/
theorem weightedHomogeneousComponent_aeval {g' : κ → M}
    (hx : ∀ i, IsWeightedHomogeneous g' (x i) (g i)) (d : M) (p : MvPolynomial ι R) :
    weightedHomogeneousComponent g' d (aeval x p) =
      aeval x (weightedHomogeneousComponent g d p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial s r =>
    have hs := isWeightedHomogeneous_monomial g s r (m := Finsupp.weight g s) rfl
    rw [weightedHomogeneousComponent_of_mem hs, weightedHomogeneousComponent_of_mem
      (isWeightedHomogeneous_aeval (AddMonoidHom.id M) hx hs)]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rw [map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

end FurtherTheorems.TriplyGraded
