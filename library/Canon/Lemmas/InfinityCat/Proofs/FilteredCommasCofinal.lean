import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.TheoremA
import Canon.InfinityCat.LeftCofinal
import Canon.Lemmas.InfinityCat.CofinalIso
import Canon.Lemmas.SSet.CofilteredNerve
import Canon.Lemmas.SSet.NerveOppositeCategory
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Functors with filtered commas are right cofinal

If for a functor `J : U ⥤ C` the arrows from values of `J` to each object form a filtered category,
the nerve of `J` is right cofinal.

## Main results

* `InfinityCat.isRightCofinal_nerveMap_of_isFiltered_costructuredArrow`
-/

universe v w

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace InfinityCat

/-- **A functor with filtered commas has a right cofinal nerve.** -/
theorem isRightCofinal_nerveMap_of_isFiltered_costructuredArrow {U C : Type (v + 1)}
    [Category.{v} U] [Category.{v} C] (J : U ⥤ C)
    (h : ∀ c, IsFiltered (CostructuredArrow J c)) : IsRightCofinal (nerveMap J) := by
  have hc : InfinityCat.IsCofinal (nerveMap J.op) :=
    isCofinal_nerveMap_of_isContractible.{v, v + 1} _ fun d => by
      have := h d.unop
      have : IsCofiltered (StructuredArrow d J.op) :=
        IsCofiltered.of_equivalence (costructuredArrowOpEquivalence J d.unop)
      exact isContractible_nerve_of_isCofiltered.{v, v + 1}
  have h' : InfinityCat.IsCofinal (nerveMap J.op ≫ (SSet.nerveOppositeIso _).hom) := hc.comp_iso _
  rw [show nerveMap J.op ≫ (SSet.nerveOppositeIso _).hom =
    (SSet.nerveOppositeIso _).hom ≫ opFunctor.map (nerveMap J) from rfl] at h'
  exact (isCofinal_iso_comp_iff _ _).1 h'

end InfinityCat
