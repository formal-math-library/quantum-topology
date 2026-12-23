import Canon.Lemmas.GarsideBaxter.FiniteGeneration.GeneralLinear.Coordinate
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The monomial basis of the coordinate algebra of a Frobenius kernel

The monomials in the coordinates with exponents smaller than `p ^ r` form a basis.

## Main definitions

* `GarsideBaxter.FiniteGeneration.GeneralLinear.Coordinate.basis`: the basis.

## Main statements

* `GarsideBaxter.FiniteGeneration.GeneralLinear.Coordinate.basis_apply`: it is the monomials.
* `GarsideBaxter.FiniteGeneration.GeneralLinear.Coordinate.finrank_eq`: the dimension.
-/

noncomputable section

open MvPolynomial

namespace GarsideBaxter.FiniteGeneration.GeneralLinear.Coordinate

universe u

variable (k : Type u) [Field k] (ι : Type) [Fintype ι] (p r : ℕ)

/-- The monomial with given exponents, all smaller than `p ^ r`. -/
def exponent (m : ι × ι → Fin (p ^ r)) : ι × ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun a => (m a : ℕ)

/-- The coefficients of a polynomial at the exponents smaller than `p ^ r`. -/
def coeffs : MvPolynomial (ι × ι) k →ₗ[k] (ι × ι → Fin (p ^ r)) → k :=
  LinearMap.pi fun m => lcoeff k (exponent ι p r m)

/-- The polynomials without such coefficients are the relations. -/
theorem ker_coeffs :
    LinearMap.ker (coeffs k ι p r) = (powerIdeal k ι p r).restrictScalars k := by
  ext f
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, powerIdeal,
    mem_ideal_span_monomial_image, funext_iff]
  simp only [coeffs, LinearMap.pi_apply, lcoeff_apply, Pi.zero_apply, Set.exists_range_iff,
    Finsupp.single_le_iff, mem_support_iff]
  refine ⟨fun h s hs => ?_, fun h m => ?_⟩
  · by_contra! hlt
    refine hs ((congrArg (fun e => coeff e f) ?_).trans (h fun a => ⟨s a, hlt a⟩))
    ext a
    rfl
  · by_contra hm
    obtain ⟨a, ha⟩ := h _ hm
    exact absurd ha (not_le.2 (m a).2)

/-- Every table of coefficients occurs. -/
theorem coeffs_surjective : Function.Surjective (coeffs k ι p r) := fun c => by
  classical
  refine ⟨∑ m, monomial (exponent ι p r m) (c m), funext fun m => ?_⟩
  have hinj : Function.Injective (exponent ι p r) := fun m m' h =>
    funext fun a => Fin.ext (DFunLike.congr_fun h a)
  simp [coeffs, hinj.eq_iff]

/-- The relations are the kernel of the quotient map. -/
theorem ker_mk : LinearMap.ker (mk k ι p r).toLinearMap = LinearMap.ker (coeffs k ι p r) := by
  rw [ker_coeffs]
  ext f
  exact Ideal.Quotient.eq_zero_iff_mem

/-- An element is given by its coefficients at the exponents smaller than `p ^ r`. -/
def coeffEquiv : Coordinate k ι p r ≃ₗ[k] ((ι × ι → Fin (p ^ r)) → k) :=
  ((mk k ι p r).toLinearMap.quotKerEquivOfSurjective (mk_surjective k ι p r)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (ker_mk k ι p r)).trans
      ((coeffs k ι p r).quotKerEquivOfSurjective (coeffs_surjective k ι p r)))

/-- The coefficients of the image of a polynomial. -/
theorem coeffEquiv_mk (f : MvPolynomial (ι × ι) k) :
    coeffEquiv k ι p r (mk k ι p r f) = coeffs k ι p r f := by
  rw [coeffEquiv, LinearEquiv.trans_apply,
    show mk k ι p r f = (mk k ι p r).toLinearMap.quotKerEquivOfSurjective (mk_surjective k ι p r)
      (Submodule.Quotient.mk f) from rfl, LinearEquiv.symm_apply_apply]
  rfl

/-- The basis of the monomials with exponents smaller than `p ^ r`. -/
def basis : Module.Basis (ι × ι → Fin (p ^ r)) k (Coordinate k ι p r) :=
  Module.Basis.ofEquivFun (coeffEquiv k ι p r)

variable {k ι p r}

/-- **The members of the basis are the monomials.** -/
theorem basis_apply (m : ι × ι → Fin (p ^ r)) :
    basis k ι p r m = ∏ a, coord k p r a ^ (m a : ℕ) := by
  classical
  have h : basis k ι p r m = mk k ι p r (monomial (exponent ι p r m) 1) := by
    rw [basis, Module.Basis.coe_ofEquivFun]
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    rw [coeffEquiv_mk]
    ext m'
    have hinj : Function.Injective (exponent ι p r) := fun m m' h =>
      funext fun a => Fin.ext (DFunLike.congr_fun h a)
    simp [coeffs, Pi.single_apply, hinj.eq_iff, eq_comm]
  rw [h, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod]
  simp [exponent, coord]

instance : FiniteDimensional k (Coordinate k ι p r) :=
  Module.Finite.of_basis (basis k ι p r)

/-- The dimension of the coordinate algebra. -/
theorem finrank_eq :
    Module.finrank k (Coordinate k ι p r) = (p ^ r) ^ Fintype.card (ι × ι) := by
  classical
  rw [Module.finrank_eq_card_basis (basis k ι p r), Fintype.card_fun, Fintype.card_fin]

end GarsideBaxter.FiniteGeneration.GeneralLinear.Coordinate
