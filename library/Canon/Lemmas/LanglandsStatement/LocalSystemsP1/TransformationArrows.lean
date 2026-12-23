import Canon.Lemmas.DerivedGeometry.MappingPrestack.BaseChangeVertices
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartSectionsInitial

/-!
# The arrows of a natural transformation

The values of a natural transformation are arrows of a mapping object, and a triple of points is
initial over its base if its edges are.

## Main results

* `InfinityCat.mappingFibration.transformationArrows`
* `InfinityCat.LeftLocalization.pointTriples.isInitialOver_of_edges`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.mappingFibration

variable {J C : Type (u + 1)} [Category.{u} J] [Category.{u} C] {F G : J ⥤ C} {S : SSet.{u + 1}}
  (w : nerve C ⟶ S) (η : F ⟶ G)

/-- The arrows of a natural transformation, read in `S`. -/
def transformationArrows : nerve J ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj S :=
  toArrows (nerveHomotopy η ≫ w)

/-- The edge of the arrow at an object is the image of the component. -/
theorem ihomEdge_transformationArrows (j : J) :
    ihomEdge ((transformationArrows w η).app _ (nerveEquiv.symm j)) =
      w.app (op ⦋1⦌) (ComposableArrows.mk₁ (η.app j)) := by
  refine (ihomEdge_app _ _).trans ?_
  rw [transformationArrows, toArrows, MonoidalClosed.uncurry_curry,
    ← component_nerveHomotopy η j,
    ← SSet.yonedaEquiv_comp]
  refine congrArg SSet.yonedaEquiv ?_
  simp only [← Category.assoc]
  congr 2

end InfinityCat.mappingFibration

namespace InfinityCat.LeftLocalization.pointTriples

variable {S : SSet.{u}} [SSet.Quasicategory S] (s : S _⦋0⦌)

/-- A triple whose two arrows are given edges out of `s` and out of `a` with a common end, and
which present a coproduct, is initial over its point. -/
theorem isInitialOver_of_edges
    (hsum : ∀ a : S _⦋0⦌, ∃ u : (underObjects (sliceEnd s) a) _⦋0⦌, IsStronglyInitial u)
    {v : (pointTriples s (Over.mk (𝟙 S))) _⦋0⦌} {a x : S _⦋0⦌} (l : SSet.Edge s x)
    (r : SSet.Edge a x) (hl : ihomEdge ((leftArrow s).app _ v) = l.edge)
    (hr : ihomEdge ((rightArrow s).app _ v) = r.edge)
    (hu : ∀ {y : S _⦋0⦌}
      (f : HomotopyCategory.mk (V := (SSet.truncation 2).obj S) s ⟶ HomotopyCategory.mk y)
      (g : HomotopyCategory.mk (V := (SSet.truncation 2).obj S) a ⟶ HomotopyCategory.mk y),
      ∃! u, HomotopyCategory.homMk l.toTruncated ≫ u = f ∧
        HomotopyCategory.homMk r.toTruncated ≫ u = g) :
    IsInitialOver (point s) v := by
  have ha : (point s).app _ v = a := by
    rw [← r.src_eq, ← hr, ihomEdge, δ_one_yonedaEquiv, evalAt_app_eq]
    exact (rightArrow_source_app s v).symm
  have hx : (hom s (Over.mk (𝟙 S))).app _ v = x := by
    rw [← l.tgt_eq, ← hl, ihomEdge, δ_zero_yonedaEquiv, evalAt_app_eq]
    exact (leftArrow_target_app s v).symm
  subst ha hx
  obtain ⟨m, hm, hinit⟩ :=
    exists_isInitialOver_base s (Over.mk (𝟙 S)) hsum ((point s).app _ v)
  refine isInitialOver_of_existsUnique_desc s ⟨m, hm, hinit⟩ fun f g ↦ ?_
  rw [leftHom, rightHom, homOfArrow_eq_homMk _ _ _ l hl, homOfArrow_eq_homMk _ _ _ r hr]
  exact hu f g

end InfinityCat.LeftLocalization.pointTriples

end
