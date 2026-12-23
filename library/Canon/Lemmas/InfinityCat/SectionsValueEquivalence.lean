import Canon.Lemmas.InfinityCat.CartesianBaseChange
import Canon.Lemmas.InfinityCat.StableSections.SectionsOverValues

/-!
# Isomorphic sections have naturally equivalent values

Sections over a map to the base which are isomorphic in the homotopy category are naturally
equivalent as maps to the total space, so they have the same Cartesian edges.

## Main results

* `InfinityCat.sectionsAt.areNaturallyEquivalent_value`;
* `InfinityCat.MarkedPair.isCartesianEdge_value_of_iso`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {K B E T : SSet.{u}} {q : E ⟶ B} {G : K ⊗ T ⟶ B} {t : T _⦋0⦌}

/-- The cylinder of an invertible morphism of sections is a natural equivalence of the values. -/
theorem sectionsAt.areNaturallyEquivalent_value [Quasicategory E]
    {a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌}
    (e : Edge a b) (he : (sectionsAt q G t : SSet.{u}).IsInvertibleEdge e.edge) :
    AreNaturallyEquivalent (sectionsAt.value q G t a) (sectionsAt.value q G t b) := by
  refine ⟨sectionsAt.cylinder e, sectionsAt.ι₀_cylinder e, sectionsAt.ι₁_cylinder e, fun k => ?_⟩
  have h : lift (SSet.const k) (𝟙 Δ[1]) ≫ sectionsAt.cylinder e =
      SSet.yonedaEquiv.symm e.edge ≫ lift (SSet.const k) (𝟙 _) ≫ sectionsAt.family q G t := by
    rw [sectionsAt.cylinder, lift_whiskerLeft_assoc, Category.id_comp,
      comp_lift_assoc, comp_const, Category.comp_id]
  refine (isInvertibleEdge_iff_edge _).2 ?_
  change E.IsInvertibleEdge
    (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ sectionsAt.cylinder e))
  rw [h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact LocalizationExistence.isInvertibleEdge_app _ he

namespace MarkedPair

variable {v : K ⟶ B}

/-- Isomorphic sections have the same Cartesian edges. -/
theorem isCartesianEdge_value_of_iso [Quasicategory B] (hq : InnerFibration q)
    [Quasicategory (sectionsOver q v : SSet.{u})] {a b : (sectionsOver q v : SSet.{u}) _⦋0⦌}
    (i : hoObj a ≅ hoObj b) {e : K _⦋1⦌}
    (he : SSet.IsCartesianEdge q
      ((sectionsAt.value q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0) a).app _ e)) :
    SSet.IsCartesianEdge q
      ((sectionsAt.value q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0) b).app _ e) := by
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq i.hom
  have := hq
  have : Quasicategory E := quasicategory_of_innerFibration q
  have hfi : (sectionsOver q v : SSet.{u}).IsInvertibleEdge f.edge :=
    (isInvertibleEdge_iff_isIso_homMk f).2 (hf ▸ i.isIso_hom)
  exact IsCartesianEdge.of_areNaturallyEquivalent hq
    (sectionsAt.areNaturallyEquivalent_value f hfi) he

end MarkedPair

end InfinityCat

end
