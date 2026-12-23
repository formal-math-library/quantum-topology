import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Subquotients of a module

For two submodules `Z` and `B` of a module `M`, `Submodule.Subquotient Z B` is the quotient of
`Z` by the part of `B` lying in `Z`.  With `Z` the cocycles and `B` the coboundaries of a cochain
complex it is the cohomology; the point of the definition is that statements about
representatives, which are elements of `M`, translate at once into statements about classes.

## Main definitions

* `Submodule.Subquotient Z B`: the quotient of `Z` by `B ⊓ Z`.
* `Submodule.Subquotient.mk hx`: the class of an element `x` of `Z`.
* `Submodule.Subquotient.map f hZ hB`: the map induced by a linear map `f` that sends `Z` into
  `Z'` and `B ⊓ Z` into `B'`.
* `Submodule.Subquotient.ofRel r …`: the linear map induced by an additive and homogeneous
  relation `r` between the elements of two modules which relates every element of `Z` to some
  element of `Z'` and the elements of `B ⊓ Z` only to elements of `B'`.
-/

namespace FurtherProofs.DInvariant.Submodule

variable {R : Type*} [Ring R] {M M' M'' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [AddCommGroup M''] [Module R M'']

/-- The **subquotient** of a module given by two submodules `Z` and `B`: the quotient of `Z` by
the part of `B` that lies in `Z`. -/
@[reducible] def Subquotient (Z B : Submodule R M) : Type _ :=
  ↥Z ⧸ B.submoduleOf Z

namespace Subquotient

variable {Z B : Submodule R M}

/-- The class in the subquotient of an element of `Z`. -/
def mk {x : M} (hx : x ∈ Z) : Subquotient Z B :=
  Submodule.Quotient.mk ⟨x, hx⟩

/-- Every element of the subquotient is the class of an element of `Z`. -/
theorem exists_mk (c : Subquotient Z B) : ∃ (x : M) (hx : x ∈ Z), mk hx = c := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨x, hx, rfl⟩

/-- The class of an element of `Z` vanishes exactly if the element lies in `B`. -/
theorem mk_eq_zero_iff {x : M} (hx : x ∈ Z) : (mk hx : Subquotient Z B) = 0 ↔ x ∈ B :=
  Submodule.Quotient.mk_eq_zero _

end Subquotient

end FurtherProofs.DInvariant.Submodule
