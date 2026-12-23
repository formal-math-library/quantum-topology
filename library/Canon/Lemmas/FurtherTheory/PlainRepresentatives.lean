/-
Decorated cobordisms without ribbons.
-/
import Canon.Lemmas.FurtherTheory.GraphFunctorRestriction

/-!
# Cobordisms without ribbons

* `FurtherTheory.figure_of_nhd_eq_empty`: a graph on no part of the cube draws nothing.
* `FurtherTheory.isDiffeomorphic_of_figure_eq_empty`: two cobordisms without ribbons on one
  bordism, of one weight, are diffeomorphic.
* `FurtherTheory.isMappingCylinder_plain_sum`: the cylinder over a union of surfaces without marked
  points is an identity cylinder.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A graph on no part of the cube draws nothing. -/
theorem figure_of_nhd_eq_empty {S T : DecoratedSurface C} {W : BordismB S.surface T.surface}
    (G : CobordismGraph (S := S) (S' := T) W) (h : G.nhd = ∅) : G.figure = (∅, ∅) := by
  have : IsEmpty G.nhd.Nonempty := ⟨fun hn => Set.not_nonempty_empty (h ▸ hn)⟩
  exact iSup_of_empty _

/-- Two cobordisms without ribbons on one bordism, of one weight, are diffeomorphic. -/
theorem isDiffeomorphic_of_figure_eq_empty {S T : DecoratedSurface C}
    {M M' : DecoratedCobordism S T} (hW : M.toBordismB = M'.toBordismB)
    (hn : M.weight = M'.weight) (hM : M.graph.figure = (∅, ∅)) (hM' : M'.graph.figure = (∅, ∅)) :
    M.IsDiffeomorphic M' := by
  obtain ⟨W, G, n⟩ := M
  obtain ⟨W', G', n'⟩ := M'
  obtain rfl : W = W' := hW
  refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, ?_, hn⟩
  rw [hM, hM']
  exact Prod.ext (Set.image_empty _) (Set.image_empty _)

/-- The cylinder over a union of surfaces without marked points is an identity cylinder. -/
theorem isMappingCylinder_plain_sum (S S' : ExtendedSurface)
    (h : ((DecoratedSurface.ofExtended (C := C) S).sum (.ofExtended S')).marks = ∅) :
    (DecoratedCobordism.plain (S' := .ofExtended (S.sum S')) h rfl
      (BordismB.cylinder (S.sum S').surface) 0).IsMappingCylinder
        (Diffeomorph.refl _ (S.sum S').surface.carrier _) :=
  ⟨cylinderDiffeomorph _, CGP.isCylinderMap_cylinder _,
    (CobordismGraph.figure_withoutRibbons h rfl _).trans
      (GraphRestriction.verticalFigure_eq_empty rfl _).symm, rfl⟩

end FurtherTheory

end
