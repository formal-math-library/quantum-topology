import Canon.KTheory.GradedK0
import Canon.Lemmas.GradedModule.BoundedBelow
import Canon.Lemmas.GradedModule.LocalEnd
import Canon.Lemmas.KTheory.KrullSchmidtBasis

/-!
# The graded Krull–Schmidt theorem and the Grothendieck group of a graded algebra

Let `A` be an algebra over a field `k` with a `ℤ`-grading `𝒜` that is bounded below and has
finite-dimensional pieces.  The category of finitely generated graded projective `A`-modules
is then a Krull–Schmidt category with a free action of the grading shift: every object is a
finite direct sum of objects with local endomorphism rings
(`GradedModuleCatB.exists_iso_biproduct_isLocalRing_end`), and a nonzero object is not
isomorphic to a proper shift of itself
(`GradedModuleCatB.eq_zero_of_iso_shift_of_isFGProjective`).  This file draws the consequence
from the general statement on split Grothendieck groups of such categories.

## Main statement

* `GradedModuleCatB.free_gradedK0`: the Grothendieck group `KTheory.GradedK0 𝒜` is a free module
  over the Laurent polynomials `ℤ[T;T⁻¹]`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

universe u v

open CategoryTheory CategoryTheory.Limits

namespace GradedModuleCatB

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- Over a graded algebra that is bounded below, a finitely generated graded projective module
with local endomorphism ring is not isomorphic to a proper shift of itself. -/
theorem eq_zero_of_iso_shift_of_isLocalRing (hbdd : ∃ m₀ : ℤ, ∀ m < m₀, 𝒜 m = ⊥)
    (X : (isFGProjective 𝒜).FullSubcategory) (s : ℤ) (hX : IsLocalRing (End X))
    (e : Nonempty (X ≅ X⟦s⟧)) : s = 0 :=
  e.elim fun e => eq_zero_of_iso_shift_of_isFGProjective hbdd X (not_isZero_of_isLocalRing_end hX) e

/-- **The Grothendieck group of a graded algebra is free over the Laurent polynomials.** For a
graded algebra over a field that is bounded below with finite-dimensional pieces, the split
Grothendieck group of the finitely generated graded projective modules is a free module over
`ℤ[T;T⁻¹]`, where `T` acts by the grading shift. -/
theorem free_gradedK0 (hbdd : ∃ m₀ : ℤ, ∀ m < m₀, 𝒜 m = ⊥) (hfin : ∀ m, Module.Finite k (𝒜 m)) :
    Module.Free (LaurentPolynomial ℤ) (KTheory.GradedK0 𝒜) :=
  KTheory.SplitK0.free_laurent_of_isLocalRing
    (exists_iso_biproduct_isLocalRing_end hfin) (eq_zero_of_iso_shift_of_isLocalRing hbdd)

end GradedModuleCatB
