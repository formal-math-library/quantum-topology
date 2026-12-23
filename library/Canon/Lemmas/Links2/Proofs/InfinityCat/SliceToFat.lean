import Canon.InfinityFoundations.MappingSpace.Proofs
import Canon.Lemmas.Links2.Proofs.InfinityCat.FatSliceFibre
import Canon.Lemmas.Links2.Proofs.Quasicategory.OverVertex

/-!
# The slice and the fat slice over a vertex

The map `InfinityCat.altSliceOver.ofSlim` from the slice over a vertex to the fat slice is defined
by the cylinder that collapses the slice onto its vertex.  It is the official map
`InfinityFoundations.sliceOverToFat`, which composes a simplex with the collapse of a prism.

## Main results

* `Published2.Links.InfinityCat.overVertexIso_comp_sliceOverToFat`: the two maps are equal.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace Published2.Links.InfinityCat

open _root_.InfinityCat InfinityFoundations

variable {W Z : SSet.{u}}

/-- A map to the fat slice over a vertex is determined by its simplices of arrows and by its
composite with the projection. -/
theorem hom_ext_fatSliceOverArrow {t : Δ[0] ⟶ W} {f g : Z ⟶ altSliceOver t}
    (h : f ≫ fatSliceOverArrow t = g ≫ fatSliceOverArrow t)
    (h' : f ≫ altSliceOver.forget t = g ≫ altSliceOver.forget t) : f = g := by
  refine altSliceOver.hom_ext ?_ h'
  rw [comp_fatSliceOverArrow, comp_fatSliceOverArrow] at h
  have e : lift (snd (Z ⊗ Δ[0]) Δ[1]) (fst _ _ ≫ fst _ _) ≫
      lift (lift (snd Δ[1] Z) (stdSimplex.isTerminalObj₀.from _)) (fst _ _) = 𝟙 ((Z ⊗ Δ[0]) ⊗ Δ[1]) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_
      (stdSimplex.isTerminalObj₀.hom_ext _ _)) ?_
    · simp
    · simp
  have h1 := congrArg (lift (snd (Z ⊗ Δ[0]) Δ[1]) (fst _ _ ≫ fst _ _) ≫ ·) (curry_injective h)
  simpa only [← Category.assoc, e, Category.id_comp] using h1

/-- **The map from the slice to the fat slice** over a vertex is the official one, in the
identification of the two slices. -/
theorem overVertexIso_comp_sliceOverToFat (y : W _⦋0⦌) :
    (Quasicategory.overVertexIso y).hom ≫ sliceOverToFat y =
      altSliceOver.ofSlim y ≫ eqToHom (congrArg altSliceOver (yonedaEquiv_symm_vertex y)) := by
  refine hom_ext_fatSliceOverArrow ?_ ?_
  · have e1 : (β_ (overVertex y) Δ[1]).hom ≫
        uncurry (((Quasicategory.overVertexIso y).hom ≫ sliceOverToFat y) ≫ fatSliceOverArrow _) =
          altSliceOver.slimCocone y := by
      rw [Category.assoc, uncurry_natural_left, ← BraidedCategory.braiding_naturality_left_assoc,
        braiding_uncurry_sliceOverToFat, ← comp_whiskerRight_assoc]
      refine (congrArg (fun f => f ▷ Δ[1] ≫ _) (Export.SliceOverVertexBridge.iso y).inv_hom_id).trans ?_
      rw [id_whiskerRight, Category.id_comp]
    have e2 : (β_ (overVertex y) Δ[1]).hom ≫
        uncurry (altSliceOver.ofSlim y ≫ fatSliceOverArrow _) = altSliceOver.slimCocone y := by
      rw [comp_fatSliceOverArrow, uncurry_curry, ← altSliceOver.whiskerRight_comp_cocone,
        altSliceOver.ofSlim_cocone, ← Category.assoc, ← Category.assoc]
      refine (congrArg (· ≫ altSliceOver.slimCocone y)
        (CartesianMonoidalCategory.hom_ext _ (𝟙 _) ?_ ?_)).trans (Category.id_comp _)
      · simp
      · simp
    rw [Category.assoc (altSliceOver.ofSlim y), eqToHom_fatSliceOverArrow (yonedaEquiv_symm_vertex y)]
    exact uncurry_injective ((cancel_epi _).1 (e1.trans e2.symm))
  · rw [Category.assoc, Category.assoc, sliceOverToFat_forget, eqToHom_forget (yonedaEquiv_symm_vertex y),
      Quasicategory.overVertexIso_hom_forget, altSliceOver.ofSlim_forget]

end Published2.Links.InfinityCat
