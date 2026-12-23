/-
Orders of modules over the integral Laurent polynomials that are free of finite rank as
abelian groups.
-/
import Canon.Algebra.LaurentBreadth
import Canon.Lemmas.LaurentPolynomial.OrderCharpoly
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-!
# Orders of modules that are free of finite rank over the integers

Let `M` be a module over the ring `ℤ[T;T⁻¹]` of integral Laurent polynomials whose underlying
abelian group is free of finite rank `r`.  The characteristic polynomial of the multiplication
by `T` is an order of `M` (`LaurentPolynomial.isOrder_toLaurent_charpoly_mulT`).  It is monic of
degree `r`, and its constant coefficient is, up to sign, the determinant of the multiplication
by `T`, a unit because `T` is invertible.  So this order is monic with lowest exponent `0` and
highest exponent `r`: its breadth is the rank of `M`.

## Main results

* `TwistedAlexanderB.exists_isOrderB_isMonic_breadth_of_free`: a module over `ℤ[T;T⁻¹]` that is
  free of finite rank `r` as an abelian group has an order that is monic of breadth `r`.
-/

open scoped LaurentPolynomial Polynomial

namespace TwistedAlexanderB

open LaurentPolynomial

/-- The coefficient of a polynomial, read as a Laurent polynomial, at a natural exponent. -/
private theorem coeff_toLaurent_natCast {R : Type*} [Semiring R] (p : R[X]) (n : ℕ) :
    (Polynomial.toLaurent p).coeff (n : ℤ) = p.coeff n := by
  rw [coeff_toLaurent]
  exact Finsupp.mapDomain_apply Nat.cast_injective _ n

/-- The exponents of a polynomial, read as a Laurent polynomial, are natural numbers not
above its degree. -/
private theorem exists_natCast_of_coeff_toLaurent_ne_zero {R : Type*} [Semiring R] (p : R[X])
    {n : ℤ} (hn : (Polynomial.toLaurent p).coeff n ≠ 0) :
    ∃ m : ℕ, n = m ∧ m ≤ p.natDegree := by
  rcases lt_or_ge n 0 with h | h
  · refine absurd ?_ hn
    rw [coeff_toLaurent]
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨m, rfl⟩
    exact absurd h (by simp)
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [coeff_toLaurent_natCast] at hn
    exact ⟨m, rfl, Polynomial.le_natDegree_of_ne_zero hn⟩

/-- A monic polynomial with non-zero constant coefficient is, as a Laurent polynomial, monic of
breadth its degree. -/
private theorem isMonic_and_breadth_toLaurent {R : Type*} [Semiring R] [Nontrivial R] {p : R[X]}
    (hp : p.Monic) (h0 : p.coeff 0 ≠ 0) :
    (Polynomial.toLaurent p).IsMonic ∧
      (Polynomial.toLaurent p).breadth = (p.natDegree : WithBot ℕ) := by
  have hs : (Polynomial.toLaurent p).coeff (p.natDegree : ℤ) ≠ 0 := by
    rw [coeff_toLaurent_natCast, Polynomial.coeff_natDegree, hp.leadingCoeff]
    exact one_ne_zero
  have hr : (Polynomial.toLaurent p).coeff ((0 : ℕ) : ℤ) ≠ 0 := by
    rwa [coeff_toLaurent_natCast]
  have hne : (Polynomial.toLaurent p).coeff.support.Nonempty :=
    ⟨_, Finsupp.mem_support_iff.2 hs⟩
  have hle : ∀ b ∈ (Polynomial.toLaurent p).coeff.support, b ≤ (p.natDegree : ℤ) := by
    intro b hb
    obtain ⟨m, rfl, hm⟩ :=
      exists_natCast_of_coeff_toLaurent_ne_zero p (Finsupp.mem_support_iff.1 hb)
    exact_mod_cast hm
  have hge : ∀ b ∈ (Polynomial.toLaurent p).coeff.support, ((0 : ℕ) : ℤ) ≤ b := by
    intro b hb
    obtain ⟨m, rfl, -⟩ :=
      exists_natCast_of_coeff_toLaurent_ne_zero p (Finsupp.mem_support_iff.1 hb)
    exact_mod_cast Nat.zero_le m
  have hmax : (Polynomial.toLaurent p).coeff.support.max' hne = (p.natDegree : ℤ) :=
    (Finset.max'_eq_iff _ _ _).2 ⟨Finsupp.mem_support_iff.2 hs, hle⟩
  have hmin : (Polynomial.toLaurent p).coeff.support.min' hne = ((0 : ℕ) : ℤ) :=
    (Finset.min'_eq_iff _ _ _).2 ⟨Finsupp.mem_support_iff.2 hr, hge⟩
  refine ⟨⟨p.natDegree, ?_, ?_⟩, ?_⟩
  · rw [LaurentPolynomial.degree, ← Finset.coe_max' hne, hmax]
  · rw [coeff_toLaurent_natCast, Polynomial.coeff_natDegree, hp.leadingCoeff]
    exact isUnit_one
  · rw [LaurentPolynomial.breadth, dif_pos hne, hmax, hmin]
    simp

/-- **The order of a module that is free of finite rank over the integers.**  A module over
`ℤ[T;T⁻¹]` that is free of finite rank `r` as an abelian group has an order that is monic of
breadth `r`: the characteristic polynomial of the multiplication by `T`, whose constant
coefficient is, up to sign, the determinant of this invertible endomorphism. -/
theorem exists_isOrderB_isMonic_breadth_of_free (M : Type) [AddCommGroup M] [Module ℤ[T;T⁻¹] M]
    [Module.Free ℤ M] [Module.Finite ℤ M] :
    ∃ Δ : ℤ[T;T⁻¹], Module.IsOrderB ℤ[T;T⁻¹] M Δ ∧ Δ.IsMonic ∧
      Δ.breadth = (Module.finrank ℤ M : ℕ) := by
  -- the multiplication by `T` is invertible, so its determinant is a unit
  have hcomp : mulT ℤ M ∘ₗ Algebra.lsmul ℤ ℤ M (T (-1) : ℤ[T;T⁻¹]) = LinearMap.id := by
    ext v
    show (T 1 : ℤ[T;T⁻¹]) • (T (-1) : ℤ[T;T⁻¹]) • v = v
    rw [smul_smul, ← T_add, add_neg_cancel, T_zero, one_smul]
  have hdet : IsUnit (LinearMap.det (mulT ℤ M)) := by
    have h := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, LinearMap.det_id] at h
    exact IsUnit.of_mul_eq_one _ h
  have h0 : (mulT ℤ M).charpoly.coeff 0 ≠ 0 := fun h => by
    have h1 := LinearMap.det_eq_sign_charpoly_coeff (mulT ℤ M)
    rw [h, mul_zero] at h1
    exact hdet.ne_zero h1
  obtain ⟨hmonic, hbreadth⟩ := isMonic_and_breadth_toLaurent (mulT ℤ M).charpoly_monic h0
  refine ⟨Polynomial.toLaurent (mulT ℤ M).charpoly, isOrder_toLaurent_charpoly_mulT ℤ M,
    hmonic, ?_⟩
  rw [hbreadth, LinearMap.charpoly_natDegree]

end TwistedAlexanderB
