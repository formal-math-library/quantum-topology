import Canon.Lemmas.InfinityCat.ColimitSkeleta.Finite
import Canon.FurtherNotions.ColimitSlice.Proofs

/-!
# Colimits of a shape in the slice of maps out of a join

A colimit of a diagram `p : K ⟶ C` in an infinity-category is an initial object of the slice
`C_{p/}`, whose `n`-simplices are the maps `K ⋆ Δ[n] ⟶ C` that are `p` on `K` (Lurie, *Higher topos
theory*, Definition 1.2.13.4).  The library defines colimits of a shape, and the functors that
preserve them, by colimit cocones `K × Δ[1] ⟶ C`.  The two agree.

## Main definitions and results

* `SSet.sliceUnder.postcomp`: the map between the slices given by a functor.
* `InfinityCat.hasColimitsOfShape_iff_isColimitVertex`
* `InfinityCat.preservesColimitsOfShape_iff_isColimitVertex`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite ComparisonTheorems.ColimitSlice
open AugmentedSimplexCategory (equivAugmentedSimplicialObject)

variable {K C D : SSet.{u}}

/-- The map of slices `C_{p/} ⟶ D_{F ∘ p/}` given by a map `F : C ⟶ D`: a simplex, which is a map
`K ⋆ Δ[n] ⟶ C`, is composed with `F`. -/
noncomputable def SSet.sliceUnder.postcomp (F : C ⟶ D) (p : K ⟶ C) :
    sliceUnder p ⟶ sliceUnder (p ≫ F) where
  app n := ↾fun η ↦ ⟨η.1 ≫ Functor.whiskerLeft _ (equivAugmentedSimplicialObject.inverse.map
    ((SimplicialObject.trivAugmentation _).map F)), fun b σ ↦ by
      have h := η.2 b σ
      refine (NatTrans.naturality_apply (equivAugmentedSimplicialObject.inverse.map
        ((SimplicialObject.trivAugmentation _).map F)) _ _).symm.trans ?_
      refine (congrArg _ h).trans ?_
      rw [Functor.map_comp, Functor.map_comp]
      rfl⟩
  naturality _ _ θ := by
    refine ConcreteCategory.hom_ext _ _ fun η ↦ Subtype.ext ?_
    refine NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
    exact NatTrans.naturality_apply (equivAugmentedSimplicialObject.inverse.map
      ((SimplicialObject.trivAugmentation _).map F)) _ _

namespace InfinityCat

/-- A functor carries the comparison of the slices to that of its target. -/
theorem comparison_comp_postcomp (F : C ⟶ D) (p : K ⟶ C) :
    comparison p ≫ altSlice.postcomp F rfl = sliceUnder.postcomp F p ≫ comparison (p ≫ F) := by
  ext n η
  refine Subtype.ext (Prod.ext ?_ ?_)
  · ext m z
    exact NatTrans.naturality_apply F _ _
  · exact (yonedaEquiv_symm_comp _ _)

variable [Quasicategory C]

/-- **Colimits of a shape are initial objects of slices.**  An infinity-category has colimits of
shape `K` exactly when the slice under every diagram `K ⟶ C` has an initial object. -/
theorem hasColimitsOfShape_iff_isColimitVertex :
    HasColimitsOfShape K C ↔ ∀ p : K ⟶ C, ∃ c : (sliceUnder p) _⦋0⦌, IsColimitVertex c := by
  refine ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
  · obtain ⟨g, x, hg⟩ := h p
    obtain ⟨c, hc, -⟩ := (exists_isColimitVertex_iff p x).2 ⟨g, hg⟩
    exact ⟨c, hc⟩
  · obtain ⟨c, hc⟩ := h p
    obtain ⟨g, hg⟩ := (exists_isColimitVertex_iff p _).1 ⟨c, hc, rfl⟩
    exact ⟨g, _, hg⟩

/-- **A functor preserves colimits of a shape exactly when it carries initial objects of the slices
under diagrams to initial objects.** -/
theorem preservesColimitsOfShape_iff_isColimitVertex [Quasicategory D] (F : C ⟶ D) :
    PreservesColimitsOfShape K F ↔ ∀ (p : K ⟶ C) (c : (sliceUnder p) _⦋0⦌), IsColimitVertex c →
      IsColimitVertex ((sliceUnder.postcomp F p).app _ c) := by
  have e {p : K ⟶ C} (c : (sliceUnder p) _⦋0⦌) :
      (altSlice.postcomp F rfl).app _ ((comparison p).app _ c) =
        (comparison (p ≫ F)).app _ ((sliceUnder.postcomp F p).app _ c) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (comparison_comp_postcomp F p) _) c
  rw [preservesColimitsOfShape_iff_postcomp]
  refine forall_congr' fun p ↦ ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
  · rw [isColimitVertex_iff_comparison, ← e]
    exact h _ ((isColimitVertex_iff_comparison c).1 hc)
  · obtain ⟨s, hs, -, i, ⟨I⟩, -⟩ := (isStronglyInitial_iff_exists_isColimitVertex rfl).1 hc
    have h' := (isColimitVertex_iff_comparison _).1 (h s hs)
    rw [← e] at h'
    exact h'.of_invStruct (I.map (altSlice.postcomp F rfl))

end InfinityCat
