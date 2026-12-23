/-
Homogeneous polynomials over the cohomology of a space, and their value at one.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Parameter

/-!
# Polynomials over the cohomology of a space

A class of degree `n` of the homotopy quotient of a space with the trivial action of the
multiplicative group is a homogeneous polynomial, with the parameter in degree two.  Its value at
one is the sum of its coefficients, and a value whose part of degree zero is a non-zero number can
be cancelled.

## Main definitions

* `GromovWitten.toPolynomial`: the polynomial of a class of the homotopy quotient.
* `GromovWitten.atOne`: the value at one.

## Main results

* `GromovWitten.add_eq_of_coeff_ne_zero`: the polynomial of a class of degree `n` is homogeneous.
* `GromovWitten.eq_zero_of_mul_eq_zero`: cancellation.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon Polynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {B : Type} [TopologicalSpace B]

/-- The isomorphism of a bijective homomorphism. -/
def equivOfBijective {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (h : Function.Bijective f) : R ≃+* S :=
  RingEquiv.ofBijective f h

variable (B) in
/-- The polynomial of a class of the homotopy quotient. -/
def toPolynomial :
    ComplexCohomology (HomotopyQuotient Unit (Still B)) ≃+* (ComplexCohomology B)[X] :=
  (equivOfBijective (ofPolynomial B) (bijective_ofPolynomial B)).symm

@[simp]
theorem ofPolynomial_toPolynomial (x : ComplexCohomology (HomotopyQuotient Unit (Still B))) :
    ofPolynomial B (toPolynomial B x) = x :=
  (equivOfBijective (ofPolynomial B) (bijective_ofPolynomial B)).apply_symm_apply x

@[simp]
theorem toPolynomial_ofPolynomial (f : (ComplexCohomology B)[X]) :
    toPolynomial B (ofPolynomial B f) = f :=
  (equivOfBijective (ofPolynomial B) (bijective_ofPolynomial B)).symm_apply_apply f

/-- **The polynomial of a class of degree `n` is homogeneous**, the parameter having degree two. -/
theorem add_eq_of_coeff_ne_zero {n : ℕ}
    (x : singularCohomologyB ℂ (HomotopyQuotient Unit (Still B)) ℂ n) {i j : ℕ}
    (h : (toPolynomial B (ComplexCohomology.of n x)).coeff j i ≠ 0) : i + 2 * j = n := by
  induction n using Nat.strong_induction_on generalizing i j with
  | _ n ih =>
  have hC : ∀ a : singularCohomologyB ℂ B ℂ n, toPolynomial B (ComplexCohomology.of n
      (singularCohomologyB.map ℂ ℂ n toBase a)) = C (ComplexCohomology.of n a) := fun a => by
    rw [← toPolynomial_ofPolynomial (C _), ofPolynomial_C, ComplexCohomology.of,
      ComplexCohomology.of, DirectSum.lof_eq_of, DirectSum.lof_eq_of]
    exact congrArg _ (singularCohomologyRingMap_of _ _ _ _).symm
  have hC' : ∀ a : singularCohomologyB ℂ B ℂ n,
      (C (ComplexCohomology.of n a)).coeff j i ≠ 0 → i + 2 * j = n := fun a ha => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [coeff_C_zero] at ha
      by_contra hi
      exact ha (DirectSum.of_eq_of_ne _ _ _ (by omega))
    · rw [coeff_C_of_ne_zero hj.ne'] at ha
      exact absurd rfl ha
  rcases lt_or_ge n 2 with hn | hn
  · obtain ⟨a, rfl⟩ := exists_eq_map_toBase hn x
    rw [hC] at h
    exact hC' a h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨a, y, rfl⟩ := exists_eq_add_cup m x
    have hy : toPolynomial B (ComplexCohomology.of (m + 2) (cupProductB (LinearMap.mul ℂ ℂ) y
        (coordinateClass Unit (Still B) ℂ ()))) =
          toPolynomial B (ComplexCohomology.of m y) * X := by
      rw [← toPolynomial_ofPolynomial X, ofPolynomial_X, ← map_mul, parameter,
        StableMappingClass.Moduli.of_mul_of_eq]
    rw [map_add, map_add, hC, hy, coeff_add] at h
    by_cases h' : (C (ComplexCohomology.of (m + 2) a)).coeff j i = 0
    · cases j with
      | zero =>
        refine absurd ?_ h
        rw [mul_coeff_zero, coeff_X_zero, mul_zero, add_zero]
        exact h'
      | succ j =>
        have h2 := ih m (by omega) y (i := i) (j := j) fun h0 => h (by
          rw [coeff_mul_X, DirectSum.add_apply, h', h0, add_zero])
        omega
    · exact hC' a h'

variable (B) in
/-- The polynomial with the parameter multiplied by a number. -/
def stretch (c : ℂ) : (ComplexCohomology B)[X] →+* (ComplexCohomology B)[X] :=
  eval₂RingHom' C (C (c • 1) * X) fun a =>
    ((Commute.one_right a).smul_right c).map C |>.mul_right (commute_X (C a)).symm

variable (B) in
/-- The value of a polynomial at one. -/
def atOne : (ComplexCohomology B)[X] →+* ComplexCohomology B :=
  eval₂RingHom' (RingHom.id _) 1 fun _ => Commute.one_right _

/-- The value at one is the sum of the coefficients. -/
theorem atOne_apply (f : (ComplexCohomology B)[X]) :
    atOne B f = ∑ j ∈ f.support, f.coeff j := by
  refine (eval₂_eq_sum (f := RingHom.id _) (x := 1)).trans ?_
  simp [sum_def]

/-- The parts of the value at one of a homogeneous polynomial are its coefficients. -/
theorem atOne_toPolynomial_apply {n : ℕ}
    (x : singularCohomologyB ℂ (HomotopyQuotient Unit (Still B)) ℂ n) {i j : ℕ}
    (h : i + 2 * j = n) :
    atOne B (toPolynomial B (ComplexCohomology.of n x)) i =
      (toPolynomial B (ComplexCohomology.of n x)).coeff j i := by
  rw [atOne_apply, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_single j (fun k _ hk => ?_) fun hj => ?_
  · by_contra h'
    have := add_eq_of_coeff_ne_zero x h'
    omega
  · rw [notMem_support_iff.1 hj]
    rfl

/-- A part of a product is zero when in each degree one of the factors is. -/
theorem mul_apply_eq_zero {x y : ComplexCohomology B} {n : ℕ}
    (h : ∀ i j, i + j = n → x i = 0 ∨ y j = 0) : (x * y) n = 0 := by
  classical
  rw [DirectSum.mul_eq_sum_support_ghas_mul, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun ij _ => ?_
  rcases eq_or_ne (ij.1 + ij.2) n with hij | hij
  · have h0 : GradedMonoid.GMul.mul (x ij.1) (y ij.2) = (0 : singularCohomologyB ℂ B ℂ _) := by
      rcases h _ _ hij with h | h
      · rw [h]
        exact DirectSum.GNonUnitalNonAssocSemiring.zero_mul _
      · rw [h]
        exact DirectSum.GNonUnitalNonAssocSemiring.mul_zero _
    refine (congrArg (fun a => DirectSum.of (fun k => singularCohomologyB ℂ B ℂ k) _ a n)
      h0).trans ?_
    rw [map_zero]
    rfl
  · exact DirectSum.of_eq_of_ne _ _ _ hij.symm

/-- **Cancellation**: a class whose part of degree zero is a non-zero number is no divisor of
zero. -/
theorem eq_zero_of_mul_eq_zero {x e : ComplexCohomology B} {c : ℂ} (hc : c ≠ 0)
    (he : (e - c • 1) 0 = 0) (h : x * e = 0) : x = 0 := by
  refine DFinsupp.ext fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have h1 : (x * (e - c • 1)) n = 0 := mul_apply_eq_zero fun i j hij => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact Or.inr he
    · exact Or.inl (ih i (by omega))
  rw [mul_sub, h, zero_sub, mul_smul_comm, mul_one, DFinsupp.neg_apply, neg_eq_zero,
    DirectSum.smul_apply] at h1
  exact (smul_eq_zero.1 h1).resolve_left hc

end GromovWitten
