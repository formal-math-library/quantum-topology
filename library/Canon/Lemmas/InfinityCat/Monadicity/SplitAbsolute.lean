import Canon.InfinityCat.SplitSimplicialObject
import Canon.Lemmas.InfinityCat.ConservativeReflection
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Colimits of split simplicial objects are absolute

Two colimit cocones on one diagram differ by an invertible edge, so a map that carries one to a
colimit cocone carries the other to one.  Hence every map of quasicategories preserves every
colimit cocone on a split simplicial object.

## Main results

* `InfinityCat.IsColimitCocone.comp_of_comp`: preservation does not depend on the cocone.
* `InfinityCat.IsColimitCocone.comp_of_isSplit`: colimits of split objects are absolute.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {K C D : SSet.{u}} [Quasicategory C] [Quasicategory D]

/-- A map that carries one colimit cocone on a diagram to a colimit cocone carries every one to a
colimit cocone. -/
theorem IsColimitCocone.comp_of_comp {G : C ⟶ D} {h c : K ⊗ Δ[1] ⟶ C} {a b : C _⦋0⦌}
    (hh : IsColimitCocone h a) (hhG : IsColimitCocone (h ≫ G) (G.app _ a))
    (hc : ι₀ ≫ c = ι₀ ≫ h) (hcol : IsColimitCocone c b) :
    IsColimitCocone (c ≫ G) (G.app _ b) := by
  obtain ⟨hb, -⟩ := id hcol
  obtain ⟨ha, ⟨e⟩⟩ := hh.exists_edge_coconeVertexOf hc hb
  have ha' : ι₁ ≫ h ≫ G = SSet.const (G.app _ a) := ι₁_comp_comp_eq_const G ha
  have hb' : ι₁ ≫ c ≫ G = SSet.const (G.app _ b) := ι₁_comp_comp_eq_const G hb
  have hc' : ι₀ ≫ c ≫ G = ι₀ ≫ h ≫ G := by rw [← Category.assoc, hc, Category.assoc]
  have ea : (altSlice.postcomp G (Category.assoc ι₀ h G)).app _ (altSlice.coconeVertex h a ha) =
      altSlice.coconeVertex (h ≫ G) (G.app _ a) ha' :=
    altSlice.postcomp_app_coconeVertex G h a ha ha'
  have eb : (altSlice.postcomp G (Category.assoc ι₀ h G)).app _
      (altSlice.coconeVertexOf c b hc hb) =
      altSlice.coconeVertexOf (c ≫ G) (G.app _ b) hc' hb' :=
    Subtype.ext (Prod.ext (Category.assoc _ _ _) (const_comp b G))
  let e' : Edge (altSlice.coconeVertex (h ≫ G) (G.app _ a) ha')
      (altSlice.coconeVertexOf (c ≫ G) (G.app _ b) hc' hb') :=
    Edge.mk (e.map (altSlice.postcomp G (Category.assoc ι₀ h G))).edge
      (((e.map _).src_eq).trans ea) (((e.map _).tgt_eq).trans eb)
  rw [hhG.iff_isInvertibleEdge ha' hc' hb' e']
  have hi := ((hh.iff_isInvertibleEdge ha hc hb e).1 hcol).map G
  refine isInvertibleEdge_of_edge_eq ?_ hi
  exact (yonedaEquiv_comp e.edge.1.2 G).symm

/-- **Colimits of split simplicial objects are absolute.**  Every map of quasicategories carries
every colimit cocone on a split simplicial object to a colimit cocone. -/
theorem IsColimitCocone.comp_of_isSplit {h : NDelta.{u} 1 ⊗ Δ[1] ⟶ C} {a : C _⦋0⦌}
    (hh : IsColimitCocone h a) (hU : IsSplitSimplicialObject (ι₀ ≫ h)) (G : C ⟶ D) :
    IsColimitCocone (h ≫ G) (G.app _ a) := by
  obtain ⟨W, hW⟩ := hU
  obtain ⟨g, hg₀, hg, hgG⟩ := exists_isColimitCocone_of_split _ W hW
  exact hg.comp_of_comp (hgG D G) hg₀.symm hh

end InfinityCat
