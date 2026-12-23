/-
Orders of modules over the Laurent polynomials that are finitely generated abelian groups.
-/
import Canon.Lemmas.LaurentPolynomial.CharmatrixPresentation
import Canon.Lemmas.LaurentPolynomial.OrderCharpoly
import Canon.Lemmas.RingTheory.ModuleOrder

/-!
# Orders of modules that are finitely generated over the integers

Let `M` be a module over the ring `ℤ[T;T⁻¹]` of integral Laurent polynomials whose underlying
abelian group is finitely generated.  By the theorem of Cayley and Hamilton the multiplication
by `T` on `M` is a root of a monic polynomial with integer coefficients, and so is the
multiplication by `T⁻¹`.  An order of `M` divides a power of each element that annihilates `M`,
so it divides a monic polynomial in `T` and a monic polynomial in `T⁻¹`; hence its highest and
its lowest coefficient are units.

## Main results

* `LaurentPolynomial.exists_monic_associated_of_dvd`: a Laurent polynomial that divides a monic
  polynomial in `T` and a monic polynomial in `T⁻¹` is the product of a unit and a monic
  polynomial whose constant coefficient is a unit.
* `LaurentPolynomial.exists_monic_associated_of_isOrder`: the orders of a module over
  `ℤ[T;T⁻¹]` that is finitely generated as an abelian group have this form.
-/

open scoped Polynomial

namespace LaurentPolynomial

/-- The image under `T ↦ T⁻¹` of a polynomial `p` acts on a module over the Laurent polynomial
ring as `p` evaluated at the multiplication by `T⁻¹`. -/
theorem invert_toLaurent_smul_eq_aeval {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V]
    [Module k V] [Module k[T;T⁻¹] V] [IsScalarTower k k[T;T⁻¹] V] (p : k[X]) (v : V) :
    (invert (Polynomial.toLaurent p) : k[T;T⁻¹]) • v =
      Polynomial.aeval (Algebra.lsmul k k V (T (-1) : k[T;T⁻¹])) p v := by
  have h : ((Algebra.lsmul k k V : k[T;T⁻¹] →ₐ[k] Module.End k V).comp
      ((invert : k[T;T⁻¹] ≃ₐ[k] k[T;T⁻¹]).toAlgHom.comp
        (Polynomial.toLaurentAlg : k[X] →ₐ[k] k[T;T⁻¹]))) =
      Polynomial.aeval (Algebra.lsmul k k V (T (-1) : k[T;T⁻¹])) := by
    apply Polynomial.algHom_ext
    simp
  have h2 := congrArg (fun f : k[X] →ₐ[k] Module.End k V => f p v) h
  simpa using h2

/-- **Divisors of monic polynomials.**  A Laurent polynomial `d` over the integers that divides
a monic polynomial, and also the image under `T ↦ T⁻¹` of a monic polynomial, is the product of
a unit and a monic polynomial whose constant coefficient is a unit: the highest and the lowest
coefficient of `d` are `± 1`. -/
theorem exists_monic_associated_of_dvd {d : ℤ[T;T⁻¹]} {A B : ℤ[X]} (hA : A.Monic) (hB : B.Monic)
    (h1 : d ∣ Polynomial.toLaurent A) (h2 : d ∣ invert (Polynomial.toLaurent B)) :
    ∃ f : ℤ[X], f.Monic ∧ IsUnit (f.coeff 0) ∧ Associated d (Polynomial.toLaurent f) := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at h1
    exact hA.ne_zero (Polynomial.toLaurent_injective (by rw [h1, map_zero]))
  obtain ⟨n, f', hf'⟩ := exists_T_pow d
  have hf'0 : f' ≠ 0 := by
    rintro rfl
    rw [map_zero] at hf'
    rcases mul_eq_zero.1 hf'.symm with h | h
    · exact hd0 h
    · exact (isUnit_T (R := ℤ) n).ne_zero h
  -- split off the power of the variable that divides `f'`
  obtain ⟨g, hg, hgX⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f' hf'0 0
  rw [Polynomial.C_0, sub_zero] at hg hgX
  set a := f'.rootMultiplicity 0 with ha
  have hg0 : g.coeff 0 ≠ 0 := fun h => hgX (Polynomial.X_dvd_iff.2 h)
  have hdg : d = T ((a : ℤ) - n) * Polynomial.toLaurent g := by
    have h3 : d * T n = T (a : ℤ) * Polynomial.toLaurent g := by
      rw [← hf', hg, map_mul, Polynomial.toLaurent_X_pow]
    calc d = d * T n * T (-(n : ℤ)) := by rw [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
      _ = T ((a : ℤ) - n) * Polynomial.toLaurent g := by
        rw [h3, mul_right_comm, ← T_add, sub_eq_add_neg]
  have hassoc : Associated d (Polynomial.toLaurent g) := by
    rw [hdg]
    exact (associated_isUnit_mul_left_iff (isUnit_T _)).2 (Associated.refl _)
  -- the leading coefficient of `g` is a unit
  have hlead : IsUnit g.leadingCoeff := by
    obtain ⟨k, e, he⟩ := exists_dvd_X_pow_mul_of_toLaurent_dvd (hassoc.symm.dvd.trans h1)
    have h4 := congrArg Polynomial.leadingCoeff he
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_pow,
      hA.leadingCoeff, mul_one] at h4
    exact IsUnit.of_mul_eq_one _ h4.symm
  -- the constant coefficient of `g` is a unit
  have htrail : IsUnit (g.coeff 0) := by
    have h5 : Polynomial.toLaurent g.reverse ∣
        Polynomial.toLaurent (B * Polynomial.X ^ g.natDegree) := by
      rw [toLaurent_reverse, map_mul, Polynomial.toLaurent_X_pow]
      refine mul_dvd_mul_right ?_ _
      have h6 := map_dvd (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]) (hassoc.symm.dvd.trans h2)
      rwa [involutive_invert] at h6
    obtain ⟨k, e, he⟩ := exists_dvd_X_pow_mul_of_toLaurent_dvd h5
    have h4 := congrArg Polynomial.leadingCoeff he
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_X_pow, Polynomial.leadingCoeff_X_pow,
      hB.leadingCoeff, mul_one, mul_one, Polynomial.reverse_leadingCoeff,
      Polynomial.trailingCoeff,
      Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hg0] at h4
    exact IsUnit.of_mul_eq_one _ h4.symm
  refine ⟨Polynomial.C ((hlead.unit⁻¹ : ℤˣ) : ℤ) * g, ?_, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact hlead.val_inv_mul
  · rw [Polynomial.coeff_C_mul]
    exact (Units.isUnit _).mul htrail
  · rw [map_mul]
    exact hassoc.trans ((associated_isUnit_mul_left_iff
      (((Units.isUnit _).map Polynomial.C).map Polynomial.toLaurent)).2 (Associated.refl _)).symm

/-- **Orders of modules that are finitely generated over the integers.**  Let `M` be a module
over the integral Laurent polynomials that is finitely generated as an abelian group.  Every
order of `M` is the product of a unit and a monic polynomial whose constant coefficient is a
unit: by the theorem of Cayley and Hamilton a monic polynomial in `T`, and a monic polynomial in
`T⁻¹`, annihilate `M`, and an order divides a power of every element that annihilates `M`. -/
theorem exists_monic_associated_of_isOrder {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M]
    [Module.Finite ℤ M] {Δ : ℤ[T;T⁻¹]} (hΔ : Module.IsOrderB ℤ[T;T⁻¹] M Δ) :
    ∃ f : ℤ[X], f.Monic ∧ IsUnit (f.coeff 0) ∧ Associated Δ (Polynomial.toLaurent f) := by
  have hfin : Module.Finite ℤ[T;T⁻¹] M := Module.Finite.of_restrictScalars_finite ℤ ℤ[T;T⁻¹] M
  have hnoeth := LaurentPolynomial.isNoetherianRing ℤ
  have hfp := Module.finitePresentation_of_finite ℤ[T;T⁻¹] M
  obtain ⟨s, r, P, p, hp, hker⟩ := Module.exists_isPresentationMatrix_iff.2 hfp
  obtain ⟨A, hA, hA0⟩ := LinearMap.exists_monic_and_aeval_eq_zero ℤ (mulT ℤ M)
  obtain ⟨B, hB, hB0⟩ := LinearMap.exists_monic_and_aeval_eq_zero ℤ
    (Algebra.lsmul ℤ ℤ M (T (-1) : ℤ[T;T⁻¹]))
  have h1 : Δ ∣ ∏ _i : Fin s, Polynomial.toLaurent A :=
    hΔ.1.dvd_prod_of_smul_eq_zero p hker hp _ fun i => by
      rw [toLaurent_smul_eq_aeval, hA0, LinearMap.zero_apply]
  have h2 : Δ ∣ ∏ _i : Fin s, invert (Polynomial.toLaurent B) :=
    hΔ.1.dvd_prod_of_smul_eq_zero p hker hp _ fun i => by
      rw [invert_toLaurent_smul_eq_aeval, hB0, LinearMap.zero_apply]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_pow] at h1 h2
  rw [← map_pow] at h2
  exact exists_monic_associated_of_dvd (hA.pow s) (hB.pow s) h1 h2

end LaurentPolynomial
