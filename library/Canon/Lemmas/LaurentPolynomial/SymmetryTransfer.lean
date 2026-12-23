/-
Symmetry of integral Laurent polynomials from rational symmetry, and under `T ↦ T ^ q`.
-/
import Canon.Lemmas.Alexander.RationalModule
import Canon.Lemmas.LaurentPolynomial.ExpandModule
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# Transfer of the symmetry of an order

An integral Laurent polynomial which is symmetric up to a unit over the rationals is symmetric up
to a unit over the integers, since applying the symmetry twice squares the rational factor to
one.  Extension of a module along `T ↦ T ^ q` replaces an order `d` by `d(T ^ q)`, so it keeps
the symmetry of orders.

## Main results

* `LaurentPolynomial.associated_invert_of_mapRingHom`
* `Module.IsOrderB.associated_invert_of_bijective_residueSum`
-/

open scoped LaurentPolynomial

noncomputable section

namespace LaurentPolynomial

/-- The coefficients of the product with a monomial. -/
theorem coeff_mul_C_mul_T {R : Type*} [CommSemiring R] (f : R[T;T⁻¹]) (a : R) (k i : ℤ) :
    (f * (C a * T k)).coeff i = a * f.coeff (i - k) := by
  rw [mul_comm, ← single_eq_C_mul_T]
  exact AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (i - k) fun x _ => by omega

/-- **Symmetry over the rationals is symmetry over the integers.** -/
theorem associated_invert_of_mapRingHom {Δ : ℤ[T;T⁻¹]}
    (h : Associated (invert (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ))
      (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ)) :
    Associated (invert Δ) Δ := by
  rcases eq_or_ne Δ 0 with rfl | h0
  · rw [map_zero]
  obtain ⟨u, hu⟩ := h.symm
  obtain ⟨k, c, -, hc⟩ := isUnit_iff_exists_C_mul_T.1 u.isUnit
  -- the coefficients
  have key : ∀ i : ℤ, (Δ.coeff (-i) : ℚ) = c * Δ.coeff (i - k) := by
    intro i
    have hi := congrArg (fun f : ℚ[T;T⁻¹] => f.coeff i) hu
    simp only [hc, coeff_mul_C_mul_T, invert_apply, AddMonoidAlgebra.coeff_mapRingHom] at hi
    simpa using hi.symm
  obtain ⟨j, hj⟩ : ∃ j, Δ.coeff j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h0 (by ext j; exact hall j)
  have hc2 : c * c = 1 := by
    have h1 := key (-j)
    have h2 := key (k + j)
    rw [neg_neg] at h1
    rw [show k + j - k = j by ring, show -(k + j) = -j - k by ring] at h2
    rw [h2, ← mul_assoc] at h1
    exact (mul_eq_right₀ (Int.cast_ne_zero.2 hj)).1 h1.symm
  obtain ⟨z, hz, hzc⟩ : ∃ z : ℤ, IsUnit z ∧ (z : ℚ) = c := by
    rcases mul_self_eq_one_iff.1 hc2 with rfl | rfl
    · exact ⟨1, isUnit_one, Int.cast_one⟩
    · exact ⟨-1, isUnit_one.neg, by simp⟩
  obtain ⟨v, hv⟩ := (hz.map C).mul (isUnit_T (R := ℤ) k)
  refine Associated.symm ⟨v, ?_⟩
  ext i
  rw [hv, coeff_mul_C_mul_T, invert_apply]
  have h1 := key i
  rw [← hzc] at h1
  exact_mod_cast h1.symm

/-- The substitution `T ↦ T ^ q` commutes with the inversion of the variable. -/
theorem invert_expandHom (q : ℤ) (f : ℤ[T;T⁻¹]) :
    invert (expandHom q f) = expandHom q (invert f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T n a =>
    simp only [eq_intCast, map_mul, map_intCast, invert_T, expandHom_T, mul_neg]

end LaurentPolynomial

namespace Module

open LaurentPolynomial

variable {q : ℕ} {M N : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] [AddCommGroup N]
  [Module ℤ[T;T⁻¹] N] {F : M →ₛₗ[expandHom (q : ℤ)] N}

/-- **Extension keeps symmetric orders.**  If every non-zero order of `M` is symmetric, so is
every non-zero order of its extension along `T ↦ T ^ q`. -/
theorem IsOrderB.associated_invert_of_bijective_residueSum (hq : q ≠ 0)
    (hF : Function.Bijective (residueSum F))
    (hM : ∀ d₀, IsOrderB ℤ[T;T⁻¹] M d₀ → d₀ ≠ 0 → Associated (invert d₀) d₀) {d : ℤ[T;T⁻¹]}
    (hd : IsOrderB ℤ[T;T⁻¹] N d) (hd0 : d ≠ 0) : Associated (invert d) d := by
  have hN : Module.FinitePresentation ℤ[T;T⁻¹] N := by
    by_contra hcon
    exact hd0 (zero_dvd_iff.1 ((isOrder_zero_of_not_finitePresentation hcon).dvd_dvd hd).1)
  have : IsNoetherianRing ℤ[T;T⁻¹] := LaurentPolynomial.isNoetherianRing ℤ
  have := finite_of_bijective_residueSum hq hF
  obtain ⟨s, r, P, hP⟩ :=
    exists_isPresentationMatrix_iff.2 (Module.finitePresentation_of_finite ℤ[T;T⁻¹] M)
  have hP' := hP.map_expandHom_of_bijective_residueSum hq hF
  obtain ⟨d₁, hd₁⟩ := exists_isOrder_laurent_int M
  have hd10 : d₁ ≠ 0 := by
    rintro rfl
    refine hd0 (zero_dvd_iff.1 (hd.2 0 ((dvdMinors_iff_of_isPresentationMatrix _ hP' _).2
      fun c => ?_)))
    have h2 := hd₁.1 s r P hP c
    rw [zero_dvd_iff] at h2
    rw [show ((P.map (expandHom (q : ℤ))).submatrix id c).det =
      expandHom (q : ℤ) (P.submatrix id c).det by rw [RingHom.map_det]; rfl, h2, map_zero]
  have hd' := hP.isOrder_map_expandHom (Int.natCast_ne_zero.2 hq) hd₁ hd10 hP'
  have h1 := hd'.associated hd
  refine ((h1.symm.map (invert (R := ℤ))).trans ?_).trans h1
  rw [invert_expandHom]
  exact (hM d₁ hd₁ hd10).map _

end Module
