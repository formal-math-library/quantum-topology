import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.SectionsPrism

/-!
# Isomorphic coCartesian sections

The components of the prism of a morphism of coCartesian sections are its values, so the maps of
isomorphic coCartesian sections are naturally equivalent over the base.

## Main results

* `InfinityCat.areNaturallyEquivalentOver_of_vertexIso`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {P X S : SSet.{u}} {q : X ⟶ S} {g : P ⊗ Δ[0] ⟶ S}

/-- The component at a vertex of the prism of a simplex is its value there. -/
theorem yonedaEquiv_sectionPrism {n : ℕ} (x : (coCartesianSections q g : SSet.{u}) _⦋n⦌)
    (v : P _⦋0⦌) : SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[n]) ≫ sectionPrism x) =
      (coCartesianSectionsEval q g v).app _ x := by
  have h : lift (SSet.const v) (𝟙 (Δ[n] : SSet.{u})) ≫ sectionPrism x =
      SSet.yonedaEquiv.symm x ≫ coCartesianSectionsEval q g v := by
    rw [sectionPrism, familyOf, MonoidalClosed.uncurry_natural_left, coCartesianSectionsEval,
      lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc, SSet.comp_const, Category.comp_id]
  rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]

/-- **The maps of isomorphic coCartesian sections are naturally equivalent over the base.** -/
theorem areNaturallyEquivalentOver_of_vertexIso [InnerFibration q]
    [Quasicategory (coCartesianSections q g : SSet.{u})] {M : P ⟶ S} (hg : g = fst _ _ ≫ M)
    {x y : (coCartesianSections q g : SSet.{u}) _⦋0⦌}
    (h : (coCartesianSections q g : SSet.{u}).VertexIso x y) :
    AreNaturallyEquivalentOver q (sectionMap x) (sectionMap y) := by
  obtain ⟨i⟩ := h
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
  exact areNaturallyEquivalentOver_of_transformation (sectionPrism e.edge) (ι₀_sectionPrism e)
    (ι₁_sectionPrism e)
    ((sectionPrism_comp hg _).trans (congrArg (_ ≫ ·) (sectionMap_comp hg x).symm))
    fun v => isInvertibleEdge_of_edge_eq (f := e.map (coCartesianSectionsEval q g v))
      (yonedaEquiv_sectionPrism e.edge v).symm (he.map _)

end InfinityCat
