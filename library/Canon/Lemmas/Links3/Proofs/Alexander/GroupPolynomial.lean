import Canon.Bridge.Proofs.Alexander.ModuleOrder
import Canon.Lemmas.Links3.Proofs.Alexander.GroupModule
import Canon.Lemmas.RingTheory.ModuleOrderTransport
import Canon.Published3.Alexander.GroupPolynomial
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The Alexander polynomials of groups

`Canon.IsGroupAlexanderPolynomial t` speaks of a group with a chosen element `t`, the official
`Published3.IsGroupAlexanderPolynomial φ` of a group with a surjection `φ` onto the integers.  The
two have the same Alexander polynomials for the groups of knots, where the kernel of `φ` is the
commutator subgroup and `t` is a meridian; for any other `G` and `t` the polynomials of `t` are
official ones of another group.

## Main results

* `Published3.Links.AlexanderModule.isGroupAlexanderPolynomial_iff`: the Alexander polynomials agree
  when the kernel of `φ` is the commutator subgroup and `t` lies over `1`.
* `Published3.Links.AlexanderModule.isGroupAlexanderPolynomial_iff_semidirectProduct`: the
  polynomials of any element `t` of any group are official.
-/

open scoped LaurentPolynomial

namespace Published3.Links.AlexanderModule

variable {G : Type*} [Group G]

/-- Isomorphic modules have the same orders, in both definitions. -/
theorem isModuleOrder_iff_isOrderB_of_equiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ[T;T⁻¹] M] [Module ℤ[T;T⁻¹] N] (f : M ≃ₗ[ℤ[T;T⁻¹]] N) (Δ : ℤ[T;T⁻¹]) :
    Canon.IsModuleOrder ℤ[T;T⁻¹] N Δ ↔ Module.IsOrderB ℤ[T;T⁻¹] M Δ :=
  have : IsNoetherianRing ℤ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℤ)) _ inferInstance
  (Canon.isModuleOrder_iff_isOrderB N Δ).trans
    ⟨fun h => h.map_linearEquiv f.symm, fun h => h.map_linearEquiv f⟩

/-- **The Alexander polynomials agree.**  Let `φ` be a surjection of `G` onto the integers whose
kernel is the commutator subgroup, and `t` an element over `1`, such as a meridian of a knot group.
A Laurent polynomial is an Alexander polynomial of `G` with the element `t` exactly when it is an
official Alexander polynomial of `G` for `φ`. -/
theorem isGroupAlexanderPolynomial_iff (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    (hker : φ.ker = commutator G) (t : G) (ht : φ t = Multiplicative.ofAdd 1) (Δ : ℤ[T;T⁻¹]) :
    Canon.IsGroupAlexanderPolynomial t Δ ↔ Published3.IsGroupAlexanderPolynomial φ hφ Δ :=
  have ⟨f, _⟩ := exists_linearEquiv φ hφ hker t ht
  isModuleOrder_iff_isOrderB_of_equiv f Δ

/-- **The Alexander polynomials of an element are official.**  The Alexander polynomials of an
element `t` of any group `G` are the official ones of the semidirect product of the commutator
subgroup and the integers, in which the generator acts as conjugation by `t`, for its projection
onto the integers. -/
theorem isGroupAlexanderPolynomial_iff_semidirectProduct (t : G) (Δ : ℤ[T;T⁻¹]) :
    Canon.IsGroupAlexanderPolynomial t Δ ↔ Published3.IsGroupAlexanderPolynomial
      (SemidirectProduct.rightHom (φ := conjHom t)) SemidirectProduct.rightHom_surjective Δ :=
  have ⟨f, _⟩ := exists_linearEquiv_semidirectProduct t
  isModuleOrder_iff_isOrderB_of_equiv f Δ

end Published3.Links.AlexanderModule
