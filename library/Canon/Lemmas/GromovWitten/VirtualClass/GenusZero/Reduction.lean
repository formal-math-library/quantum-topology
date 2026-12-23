/-
Linear forms on the equivariant cohomology of a compact orbifold.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.BorelGysin
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.OpenVanishing

/-!
# Equivariant integration from the values near the fixed points

Let the multiplicative group act on a compact orbifold `M` of complex dimension `D`, and let a power
of the parameter of equivariant cohomology be zero on an invariant open set `V`.  Then the
equivariant classes of degree `2 D` are zero on `V`.  So a linear form over the polynomials in the
parameter is the integral over `M` if it is at the classes of this degree that are zero on `V`.  By
division by the parameter the values up to degree `2 D` determine the form.

## Main results

* `GromovWitten.eq_zero_of_borelParameter_pow_eq_zero`
* `GromovWitten.apply_eq_integral_of_le`
* `GromovWitten.eq_of_apply_eq_of_le`
-/

open AlgebraicTopology LaurentPolynomial Set StableMappingClass.Moduli
open StableMappingClass.Recon Topology

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {M : Type} [TopologicalSpace M] [MulAction (Unit → ℂˣ) M] [ContinuousSMul (Unit → ℂˣ) M]

/-- The products with the powers of the parameter are homogeneous. -/
theorem exists_mul_borelParameter_pow_eq {k : ℕ}
    (a : singularCohomologyB ℂ (HomotopyQuotient Unit M) ℂ k) (m : ℕ) :
    ∃ b, ComplexCohomology.of k a * borelParameter M ^ m = ComplexCohomology.of (k + 2 * m) b := by
  induction m with
  | zero => exact ⟨a, mul_one _⟩
  | succ m ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨_, by rw [pow_succ, ← mul_assoc, hb, borelParameter, of_mul_of_eq]; rfl⟩

variable [T2Space M] [CompactSpace M] {D : ℕ} {weight : M → ℕ} {chart : M → OrbifoldChart D M}

/-- **Classes off the fixed points**: where a power of the parameter is zero, there are no
equivariant classes from the dimension on. -/
theorem eq_zero_of_borelParameter_pow_eq_zero (hM : IsOrbifoldAtlas weight chart)
    {V : SubMulAction (Unit → ℂˣ) M} (hV : IsOpen (V : Set M)) {N : ℕ}
    (hN : borelParameter V ^ N = 0) {k : ℕ} (hk : 2 * D ≤ k)
    (a : singularCohomologyB ℂ (HomotopyQuotient Unit V) ℂ k) : a = 0 := by
  have h : ComplexCohomology.of k a * borelParameter V ^ N = 0 := by rw [hN, mul_zero]
  clear hN
  induction N generalizing k with
  | zero => exact DirectSum.of_injective k ((mul_one _).symm.trans (h.trans (map_zero _).symm))
  | succ N ih =>
    have : Subsingleton (singularCohomologyB ℂ V ℂ (k + 1)) :=
      hM.subsingleton_cohomology hV (by omega)
    refine eq_zero_of_mul_borelParameter_eq_zero ?_
    rw [pow_succ', ← mul_assoc, borelParameter, of_mul_of_eq] at h
    rw [borelParameter, of_mul_of_eq, ih (by omega) _ h, map_zero]

variable {c c' : ComplexCohomology (HomotopyQuotient Unit M) →ₗ[ℂ] ℂ[T;T⁻¹]}
  (hc : ∀ x, c (x * borelParameter M) = T 1 * c x)

include hc

/-- **Integration from the values near the fixed points.**  A linear form over the polynomials in
the parameter is the integral up to the dimension, if it is at the classes that are zero off the
fixed points. -/
theorem apply_eq_integral_of_le (hM : IsOrbifoldAtlas weight chart) {V : SubMulAction (Unit → ℂˣ) M}
    (hV : IsOpen (V : Set M)) {N : ℕ} (hN : borelParameter V ^ N = 0)
    (h : ∀ {k : ℕ} (a : singularCohomologyB ℂ (HomotopyQuotient Unit M) ℂ k),
      k = 2 * D ∨ k = 2 * D + 1 →
      singularCohomologyB.map ℂ ℂ k (homotopyQuotientMap id (subInclusion V)
        (subInclusion_smul V)) a = 0 →
      c (ComplexCohomology.of k a) = LaurentPolynomial.C (hM.integral
        (ComplexCohomology.pullback (atBasic M) (ComplexCohomology.of k a)))) {k : ℕ}
    (hk : k ≤ 2 * D) (a : singularCohomologyB ℂ (HomotopyQuotient Unit M) ℂ k) :
    c (ComplexCohomology.of k a) = LaurentPolynomial.C (hM.integral
      (ComplexCohomology.pullback (atBasic M) (ComplexCohomology.of k a))) := by
  have hpow (x : ComplexCohomology (HomotopyQuotient Unit M)) (m : ℕ) :
      c (x * borelParameter M ^ m) = T 1 ^ m * c x := by
    induction m with
    | zero => rw [pow_zero, pow_zero, mul_one, one_mul]
    | succ m ih => rw [pow_succ, ← mul_assoc, hc, ih, pow_succ', mul_assoc]
  have h0 {k : ℕ} (a : singularCohomologyB ℂ (HomotopyQuotient Unit M) ℂ k)
      (hk : k = 2 * D ∨ k = 2 * D + 1) : c (ComplexCohomology.of k a) = LaurentPolynomial.C
        (hM.integral (ComplexCohomology.pullback (atBasic M) (ComplexCohomology.of k a))) :=
    h a hk (eq_zero_of_borelParameter_pow_eq_zero hM hV hN (by omega) _)
  obtain rfl | hk := hk.eq_or_lt
  · exact h0 a (.inl rfl)
  obtain ⟨b, hb⟩ := exists_mul_borelParameter_pow_eq a ((2 * D + 1 - k) / 2)
  have h1 := h0 b (by omega)
  rw [← hb, hpow, map_mul, map_pow, pullback_atBasic_borelParameter, zero_pow (by omega), mul_zero,
    map_zero, map_zero] at h1
  rw [((isUnit_T 1).pow _).mul_right_eq_zero.1 h1]
  refine ((congrArg LaurentPolynomial.C (Eq.trans ?_ (hM.integral_of_ne hk.ne
    (singularCohomologyB.map ℂ ℂ k (atBasic M) a)))).trans (map_zero _)).symm
  exact congrArg _ (singularCohomologyRingMap_of _ _ _ _)

/-- **The values up to the dimension determine a linear form** over the polynomials in the
parameter. -/
theorem eq_of_apply_eq_of_le (hM : IsOrbifoldAtlas weight chart)
    (hc' : ∀ x, c' (x * borelParameter M) = T 1 * c' x)
    (h : ∀ k ≤ 2 * D, ∀ a : singularCohomologyB ℂ (HomotopyQuotient Unit M) ℂ k,
      c (ComplexCohomology.of k a) = c' (ComplexCohomology.of k a)) : c = c' := by
  refine DirectSum.linearMap_ext _ fun k => LinearMap.ext fun a => ?_
  change c (ComplexCohomology.of k a) = c' (ComplexCohomology.of k a)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k ≤ 2 * D
    · exact h k hk a
    have h1 : singularCohomologyB.map ℂ ℂ k (atBasic M) a = 0 := by
      have := hM.subsingleton_cohomology isOpen_univ (not_le.1 hk)
      exact (singularCohomologyB.bijective_map_of_homotopyEquiv
        (Homeomorph.Set.univ M).toHomotopyEquiv _ rfl _).1 (Subsingleton.elim _ _)
    by_cases hk2 : k < 2
    · rw [eq_zero_of_map_atBasic_eq_zero hk2 h1, map_zero, map_zero, map_zero]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hk2)
    obtain ⟨b, hb⟩ := exists_mul_borelParameter_eq h1
    rw [← hb, hc, hc', ih k (by omega) b]

end GromovWitten
