/-
The Alexander module as first homology: the map induced by the inclusion of the kernel.
-/
import Canon.Lemmas.Alexander.Homology
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# The Alexander module as first homology

The proofs identify the Alexander module of `φ : G → ℤ`, the abelianised kernel, with the first
homology of `G` with coefficients in a representation of rank one over the Laurent polynomials.
This is the isomorphism of Shapiro's lemma: an element of the abelianised kernel is a class in the
first homology of the kernel with trivial coefficients, and the inclusion of the kernel in `G`
carries it to the first homology of `G`.

## Main results

* `Published2.Links.Alexander.moduleAddEquivH1_apply`
-/

noncomputable section

open groupHomology LaurentPolynomial TensorProduct

namespace Published2.Links.Alexander

variable {G : Type} [Group G] (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)
  (A : Rep ℤ[T;T⁻¹] G)
  (hA : ∀ (g : G) (a : A), A.ρ g a = (T (Multiplicative.toAdd (φ g)) : ℤ[T;T⁻¹]) • a)

/-- The isomorphism of the coefficients with the Laurent polynomials, as a map of representations of
the kernel, which acts trivially. -/
def coefficients (ε : A ≃ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) :
    Rep.trivial ℤ[T;T⁻¹] φ.ker ℤ[T;T⁻¹] ⟶ Rep.res φ.ker.subtype A :=
  Rep.ofHom ⟨ε.symm.toLinearMap, fun k => LinearMap.ext fun p =>
    (Alexander.ρ_apply_of_mem_ker φ A hA k.2 (ε.symm p)).symm⟩

/-- **The Alexander module as first homology.**  The isomorphism of the proofs is induced by the
inclusion of the kernel in the group. -/
theorem moduleAddEquivH1_apply (ε : A ≃ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) (x : Alexander.Module φ hφ) :
    Alexander.moduleAddEquivH1 φ hφ A hA ε x =
      groupHomology.map φ.ker.subtype (coefficients φ A hA ε) 1
        ((H1AddEquivOfIsTrivial (Rep.trivial ℤ[T;T⁻¹] φ.ker ℤ[T;T⁻¹])).symm
          (x ⊗ₜ (1 : ℤ[T;T⁻¹]))) := by
  induction x using Alexander.Module.induction_on with
  | h k =>
    change H1π A _ = groupHomology.map φ.ker.subtype (coefficients φ A hA ε) 1
      (H1π _ ((cycles₁IsoOfIsTrivial _).inv (Finsupp.single k 1)))
    rw [H1π_comp_map_apply]
    congr 1
    refine Subtype.ext ?_
    rw [coe_mapCycles₁]
    change Finsupp.single (k : G) (ε.symm 1) = chainsMap₁ _ _ (Finsupp.single k 1)
    simp [chainsMap₁, coefficients]

end Published2.Links.Alexander
