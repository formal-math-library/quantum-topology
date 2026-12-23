/-
Decorations of a single facet.
-/
import Canon.LinkPoly.FoamEvaluation.Degree
import Canon.LinkPoly.FoamEvaluation.Evaluation
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Decorations of a single facet

A symmetric polynomial in as many variables as a facet is thick decorates that facet, the others
carrying one.

* `GlFoam.Foam.facetDecoration`: these decorations.
* `GlFoam.Foam.numerator_facetDecoration`: their numerators.
* `GlFoam.Foam.isHomogeneous_facetDecoration`, `GlFoam.Foam.sum_totalDegree_facetDecoration`:
  their degrees.
-/

namespace GlFoam

open Triangulation

namespace Foam

variable {α : Type} [DecidableEq α] (F : Foam α) {m N : ℕ} {f₀ : Facet F.vertex}
  (hm : F.thickness f₀ = m) (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)

open Classical in
/-- The foam with `D` on one facet and one on the others. -/
noncomputable def facetDecoration : DecoratedFoam α where
  toFoam := F
  decoration f := if hf : f = f₀ then (hf ▸ hm).symm ▸ D else 1

/-- The facet carries the given polynomial. -/
theorem decoration_facetDecoration :
    (F.facetDecoration hm D).decoration f₀ = hm.symm ▸ D := by
  simp [facetDecoration]

/-- The other facets carry one. -/
theorem decoration_facetDecoration_of_ne {f : Facet F.vertex} (hf : f ≠ f₀) :
    (F.facetDecoration hm D).decoration f = 1 :=
  dif_neg hf

/-- The numerator is the decoration at the pigments of the facet. -/
theorem numerator_facetDecoration (c : Colouring N F) :
    (F.facetDecoration hm D).numerator c =
      MvPolynomial.rename ((c.1 f₀).orderEmbOfFin ((c.2.1 f₀).trans hm)) D.1 := by
  subst hm
  unfold DecoratedFoam.numerator
  refine (Finset.prod_eq_single (M := MvPolynomial (Fin N) ℤ) f₀ (fun f _ hf => ?_)
    fun hmem => absurd (@Finset.mem_univ _ (_) f₀) hmem).trans ?_
  · show MvPolynomial.rename _ ((F.facetDecoration rfl D).decoration f).1 = 1
    rw [decoration_facetDecoration_of_ne _ _ _ hf]
    exact map_one _
  · show MvPolynomial.rename _ ((F.facetDecoration rfl D).decoration f₀).1 = _
    rw [decoration_facetDecoration]
    rfl

/-- A homogeneous polynomial gives a homogeneous decoration. -/
theorem isHomogeneous_facetDecoration {d : ℕ} (hD : D.1.IsHomogeneous d) :
    (F.facetDecoration hm D).IsHomogeneous := by
  subst hm
  refine fun (f : Facet F.vertex) => ?_
  show ∃ d, ((F.facetDecoration rfl D).decoration f).1.IsHomogeneous d
  by_cases hf : f = f₀
  · subst hf
    exact ⟨d, by rwa [decoration_facetDecoration]⟩
  · exact ⟨0, by rw [decoration_facetDecoration_of_ne _ _ _ hf]
                 exact MvPolynomial.isHomogeneous_one _ _⟩

/-- The degrees of the decorations add up to that of the polynomial. -/
theorem sum_totalDegree_facetDecoration :
    ∑ᶠ f, ((F.facetDecoration hm D).decoration f).1.totalDegree = D.1.totalDegree := by
  subst hm
  refine (finsum_eq_single _ f₀ fun f hf => ?_).trans ?_
  · rw [decoration_facetDecoration_of_ne _ _ _ hf]
    exact MvPolynomial.totalDegree_one
  · rw [decoration_facetDecoration]
    rfl

end Foam

end GlFoam
