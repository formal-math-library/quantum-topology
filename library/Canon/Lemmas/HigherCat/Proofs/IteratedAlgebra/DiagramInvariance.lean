import Canon.Lemmas.ComplementaryLemmas.CartesianStructure.Products
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.MonoidDiagram
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction

/-!
# Monoid diagrams up to equivalence

Being a monoid in each direction is a property of a diagram up to equivalence.

## Main result

* `InfinityCat.IsMonoidDiagram.of_areNaturallyEquivalent`.
-/

universe u

open CategoryTheory Limits SSet Simplicial

namespace InfinityCat

variable {n : ℕ} {D : SSet.{u}} {M M' : NDelta.{u} n ⟶ D}

/-- A diagram equivalent to a monoid diagram is a monoid diagram. -/
theorem IsMonoidDiagram.of_areNaturallyEquivalent [Quasicategory D] (hM : IsMonoidDiagram M)
    (h : AreNaturallyEquivalent M M') : IsMonoidDiagram M' := by
  obtain ⟨h, h₀, h₁, hh⟩ := h
  let C : QCat.{u} := ⟨NDelta.{u} n, inferInstanceAs (Quasicategory (nerve _))⟩
  let E : QCat.{u} := ⟨D, inferInstance⟩
  let f : C ⟶ E := ObjectProperty.homMk M
  let g : C ⟶ E := ObjectProperty.homMk M'
  have hi := (TwoCells.isInvertibleTransformation_iff_isIso (f := f) (g := g) h h₀ h₁).1 hh
  let e (x : (NDelta.{u} n) _⦋0⦌) : hoObj (M.app _ x) ≅ hoObj (M'.app _ x) :=
    @asIso _ _ _ _ _ (hi x)
  intro I
  refine ComplementaryLemmas.CartesianStructure.isProductCone_fan_of_iso (e _).symm (fun _ => e _)
    (fun c => ?_) (hM I)
  exact (Iso.eq_inv_comp _).2
    (HoCat.component_natural (f := f) (g := g) h h₀ h₁ (NDelta.cellEdge I c)).symm

end InfinityCat
