/-
Quotients of a free module by the span of a set of relators: relations and linear maps.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Quotients of a free module by the span of relators

Let `S` be a set of elements of the free module `ι →₀ R` over a commutative ring `R`.  The file
has the two facts about the quotient `(ι →₀ R) ⧸ Submodule.span R S` that are used to compare
modules presented by generators and relations: a relator with three terms is a relation between
the classes of the generators, and a function on the generators that satisfies the relations of
the relators extends to the quotient.

## Main results

* `Homfly.smul_mk_single_sub_eq_zero`: if `a • i - b • j - c • k` is a relator, the classes of the
  generators satisfy `a • [i] - b • [j] - c • [k] = 0`.
* `Homfly.exists_addMonoidHom_quotient_span`: a function `g` on the generators with values in a
  commutative ring `A`, read through a ring homomorphism `ev : R → A`, that satisfies the
  relations of the relators gives an additive map `φ` on the quotient with the value `g i` on the
  class of the generator `i` and with `φ (c • x) = ev c * φ x`.
-/

namespace Homfly

variable {ι R : Type*} [CommRing R]

/-- A relator with three terms gives a relation between the classes of three generators in the
quotient of the free module by the span of the relators. -/
theorem smul_mk_single_sub_eq_zero (S : Set (ι →₀ R)) {a b c : R} {i j k : ι}
    (h : a • Finsupp.single i (1 : R) - b • Finsupp.single j 1 - c • Finsupp.single k 1 ∈ S) :
    a • (Submodule.Quotient.mk (Finsupp.single i (1 : R)) : (ι →₀ R) ⧸ Submodule.span R S) -
        b • Submodule.Quotient.mk (Finsupp.single j 1) -
      c • Submodule.Quotient.mk (Finsupp.single k 1) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)

/-- A function `g` on the generators of a free module over `R` with values in a commutative ring
`A`, read through a ring homomorphism `ev : R → A`, extends to an additive map on the quotient by
the span of a set of relators with three terms as soon as it satisfies the relations: the map
sends the class of the generator `i` to `g i` and the multiple `c • x` to `ev c * φ x`. -/
theorem exists_addMonoidHom_quotient_span {A : Type*} [CommRing A] (S : Set (ι →₀ R))
    (ev : R →+* A) (g : ι → A)
    (h : ∀ x ∈ S, ∃ (a b c : R) (i j k : ι),
      x = a • Finsupp.single i 1 - b • Finsupp.single j 1 - c • Finsupp.single k 1 ∧
        ev a * g i - ev b * g j - ev c * g k = 0) :
    ∃ φ : ((ι →₀ R) ⧸ Submodule.span R S) →+ A,
      (∀ (c : R) (x : (ι →₀ R) ⧸ Submodule.span R S), φ (c • x) = ev c * φ x) ∧
        ∀ i, φ (Submodule.Quotient.mk (Finsupp.single i 1)) = g i := by
  let ψ : (ι →₀ R) →ₛₗ[ev] A :=
    (Finsupp.linearCombination A g).comp (Finsupp.mapRange.linearMap ev.toSemilinearMap)
  have hψ : ∀ (i : ι) (c : R), ψ (Finsupp.single i c) = ev c * g i := fun i c => by
    rw [LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      Finsupp.linearCombination_single, RingHom.coe_toSemilinearMap, smul_eq_mul]
  have hle : Submodule.span R S ≤ LinearMap.ker ψ := by
    refine Submodule.span_le.2 fun x hx => LinearMap.mem_ker.2 ?_
    obtain ⟨a, b, c, i, j, k, rfl, e⟩ := h x hx
    rw [map_sub, map_sub, map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, hψ, hψ, hψ, map_one, one_mul,
      one_mul, one_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    exact e
  refine ⟨((Submodule.span R S).liftQ ψ hle).toAddMonoidHom, fun c x => ?_, fun i => ?_⟩
  · exact map_smulₛₗ ((Submodule.span R S).liftQ ψ hle) c x
  · exact (hψ i 1).trans (by rw [map_one, one_mul])

end Homfly
