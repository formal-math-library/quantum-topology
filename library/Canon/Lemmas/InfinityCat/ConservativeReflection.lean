import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.OverSliceColimit
import Canon.Lemmas.InfinityCat.SplitAugmented

/-!
# Reflection of colimits

A map of quasicategories that reflects invertible edges and carries a colimit cocone to a colimit
cocone detects the colimit cocones on the same diagram.  With split simplicial objects this is
the criterion by which an object is the realisation of a resolution that splits after forgetting.

See more: Lurie, *Higher algebra*, Remark 4.7.3.7.

## Main results

* `InfinityCat.IsColimitCocone.of_comp_of_reflects`
* `InfinityCat.IsColimitCocone.iff_comp_of_reflects`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {K C D : SSet.{u}} [SSet.Quasicategory C] [SSet.Quasicategory D] {G : C ⟶ D}

/-- If `G` reflects invertible edges and carries the colimit cocone `h` to a colimit cocone, a
cocone on the same diagram with image a colimit cocone is a colimit cocone. -/
theorem IsColimitCocone.of_comp_of_reflects
    (hG : ∀ {x y : C _⦋0⦌} (e : Edge x y), IsInvertibleEdge (e.map G) → IsInvertibleEdge e)
    {h c : K ⊗ Δ[1] ⟶ C} {a b : C _⦋0⦌} (hh : IsColimitCocone h a)
    (hhG : IsColimitCocone (h ≫ G) (G.app _ a)) (hc : ι₀ ≫ c = ι₀ ≫ h)
    (hb : ι₁ ≫ c = SSet.const b) (hcG : IsColimitCocone (c ≫ G) (G.app _ b)) :
    IsColimitCocone c b := by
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
  rw [hh.iff_isInvertibleEdge ha hc hb e]
  have hi : IsInvertibleEdge (e'.map (altSlice.forget (ι₀ ≫ h ≫ G))) :=
    (hhG.iff_isInvertibleEdge ha' hc' hb' e').1 hcG
  refine hG _ (isInvertibleEdge_of_edge_eq ?_ hi)
  exact yonedaEquiv_comp e.edge.1.2 G

/-- If `G` reflects invertible edges and carries one colimit cocone of a diagram to a colimit
cocone, it detects the colimit cocones of that diagram. -/
theorem IsColimitCocone.iff_comp_of_reflects
    (hG : ∀ {x y : C _⦋0⦌} (e : Edge x y), IsInvertibleEdge (e.map G) → IsInvertibleEdge e)
    {h c : K ⊗ Δ[1] ⟶ C} {a b : C _⦋0⦌} (hh : IsColimitCocone h a)
    (hpres : ∀ (k : K ⊗ Δ[1] ⟶ C) (z : C _⦋0⦌), ι₀ ≫ k = ι₀ ≫ h → IsColimitCocone k z →
      IsColimitCocone (k ≫ G) (G.app _ z))
    (hc : ι₀ ≫ c = ι₀ ≫ h) (hb : ι₁ ≫ c = SSet.const b) :
    IsColimitCocone c b ↔ IsColimitCocone (c ≫ G) (G.app _ b) :=
  ⟨hpres c b hc, hh.of_comp_of_reflects hG (hpres h a rfl hh) hc hb⟩

/-- If `G` reflects invertible edges and preserves the colimits of diagrams that split after `G`,
a cocone under a simplicial object whose image is the restriction of a split augmented object is a
colimit cocone: this is how a resolution that splits after forgetting exhibits its augmentation
as realisation. -/
theorem isColimitCocone_of_comp_split
    (hG : ∀ {x y : C _⦋0⦌} (e : Edge x y), IsInvertibleEdge (e.map G) → IsInvertibleEdge e)
    {h c : NDelta.{u} 1 ⊗ Δ[1] ⟶ C} {a b : C _⦋0⦌} (hh : IsColimitCocone h a)
    (hhG : IsColimitCocone (h ≫ G) (G.app _ a)) (hc : ι₀ ≫ c = ι₀ ≫ h)
    (hb : ι₁ ≫ c = SSet.const b) (S : nerve BotDelta.{u}ᵒᵖ ⟶ D)
    (hS : c ≫ G =
      nerveMap BotDelta.addBot.{u}.op ▷ Δ[1] ≫ nerveHomotopy BotDelta.toAugmentation ≫ S)
    (hSb : S.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (Opposite.op BotDelta.augmentation)) = G.app _ b) :
    IsColimitCocone c b :=
  hh.of_comp_of_reflects hG hhG hc hb (by rw [hS, ← hSb]; exact isColimitCocone_splitAugmented S)

end InfinityCat
