import Canon.InfinityCat.Conservative
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.OverSliceColimit
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# A conservative functor detects the colimits that it preserves

If a conservative functor preserves one colimit of a diagram, then the cocones on the diagram that
it carries to colimits are colimits.

* `InfinityCat.IsConservative.isColimitCocone`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {K X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] {G : X ⟶ Y} {p : K ⟶ X}

/-- **A conservative functor that preserves a colimit of a diagram** carries no other cocones on
the diagram to colimits than colimits. -/
theorem IsConservative.isColimitCocone (hG : IsConservative G) {h c : (coconeSpace p) _⦋0⦌}
    (hh : SSet.IsColimitCocone h) (hhG : MapsToColimit G h) (hc : MapsToColimit G c) :
    SSet.IsColimitCocone c := by
  rw [mapsToColimit_iff_isColimitCocone] at hhG hc
  have hh' := isColimitCocone_of_sset hh
  have hc₀ : ι₀ ≫ coconeCylinder c = ι₀ ≫ coconeCylinder h := by
    rw [ι₀_coconeCylinder, ι₀_coconeCylinder]
  obtain ⟨ha, ⟨e⟩⟩ := hh'.exists_edge_coconeVertexOf hc₀ (ι₁_coconeCylinder c)
  have ha' := ι₁_comp_comp_eq_const G ha
  have hb' := ι₁_comp_comp_eq_const G (ι₁_coconeCylinder c)
  have hc' : ι₀ ≫ coconeCylinder c ≫ G = ι₀ ≫ coconeCylinder h ≫ G := by
    rw [← Category.assoc, hc₀, Category.assoc]
  let q := altSlice.postcomp G (Category.assoc ι₀ (coconeCylinder h) G)
  let e' : Edge (altSlice.coconeVertex (coconeCylinder h ≫ G) (G.app _ (coconeApex h)) ha')
      (altSlice.coconeVertexOf (coconeCylinder c ≫ G) (G.app _ (coconeApex c)) hc' hb') :=
    Edge.mk (e.map q).edge
      (((e.map q).src_eq).trans (altSlice.postcomp_app_coconeVertex G _ _ ha ha'))
      (((e.map q).tgt_eq).trans (Subtype.ext (Prod.ext (Category.assoc _ _ _) (const_comp _ G))))
  refine IsColimitCocone.sset ((hh'.iff_isInvertibleEdge ha hc₀ (ι₁_coconeCylinder c) e).2
    (hG _ (isInvertibleEdge_of_edge_eq ?_ ((hhG.iff_isInvertibleEdge ha' hc' hb' e').1 hc))))
  exact yonedaEquiv_comp e.edge.1.2 G

end InfinityCat
