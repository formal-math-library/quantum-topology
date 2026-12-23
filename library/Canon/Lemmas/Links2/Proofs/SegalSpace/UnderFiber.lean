import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.UnderSliceArrow
import Canon.Lemmas.Links2.Proofs.SegalSpace.UnderSlice
import Canon.Published2.SegalSpace.UnderFiber

/-!
# The points near an arrow out of a point

A proof about pointed Morita categories sends the points of the under-slice that come with a path to
a given one `r` to the space of arrows from `x` to the end of `r`.  Such a point lies in the fibre
of the projection over the end of `r`, and the map is the official isomorphism of this fibre with
the space of arrows.

## Main results

* `Published2.Links.SegalSpace.toMapSpace_eq`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published2.Links.SegalSpace

variable {X : SimplicialObject SSet.{u}} {x : (X _⦋0⦌) _⦋0⦌}

/-- The points of the under-slice with a path to `r`, as points of the fibre of the projection over
the end of `r`. -/
noncomputable def toFiber (r : ((Published2.SegalSpace.under X x) _⦋0⦌) _⦋0⦌) :
    hoPullback (𝟙 ((Published2.SegalSpace.under X x) _⦋0⦌)) (SSet.const r : Δ[0] ⟶ _) ⟶
      hoFiber ((Published2.SegalSpace.under.proj X x).app (op ⦋0⦌)) (underSlice.target r) :=
  hoPullback.map (𝟙 _) (𝟙 _) ((Published2.SegalSpace.under.proj X x).app (op ⦋0⦌)) rfl
    ((SSet.const_comp _ _).trans (Category.id_comp _).symm)

/-- **The arrow of a point of the under-slice**: the map of the proof to the space of arrows from
`x` to the end of `r` is the official isomorphism of the fibre of the projection with the space of
arrows, for every simplicial space and every point `r` of the under-slice. -/
theorem toMapSpace_eq (r : ((Published2.SegalSpace.under X x) _⦋0⦌) _⦋0⦌) :
    underSlice.toMapSpace r =
      toFiber r ≫ (Published2.SegalSpace.under.fiberIso X x (underSlice.target r)).hom := by
  have h₀ := hoPullback.map_fst (𝟙 ((Published2.SegalSpace.under X x) _⦋0⦌)) (𝟙 Δ[0])
    ((Published2.SegalSpace.under.proj X x).app (op ⦋0⦌)) (f := 𝟙 _) rfl
    ((SSet.const_comp r _).trans (Category.id_comp _).symm)
  refine hoPullback.hom_ext ?_ SSet.stdSimplex.ext₀ ?_
  · refine (hoPullback.mk_fst _ _ _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (toFiber r ≫ ·) (Published2.SegalSpace.fiberInStages_hom_fst
      (t := X.map (SimplexCategory.δ 0).op) _ _ _)).symm
    refine Eq.trans ?_ ((congrArg (· ≫ _) (h₀.trans (Category.comp_id _))).symm.trans
      (Category.assoc _ _ _))
    rfl
  · refine (hoPullback.mk_path _ _ _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (toFiber r ≫ ·) (Published2.SegalSpace.fiberInStages_hom_path
      (t := X.map (SimplexCategory.δ 0).op) _ _ _)).symm
    refine Eq.trans ?_ (pathSpace.comp_pair _ _ _).symm
    refine congrArg₂ pathSpace.pair ?_ (hoPullback.map_path _ _ _ _ _).symm
    exact (congrArg (· ≫ _) (h₀.trans (Category.comp_id _))).symm.trans (Category.assoc _ _ _)

end Published2.Links.SegalSpace
