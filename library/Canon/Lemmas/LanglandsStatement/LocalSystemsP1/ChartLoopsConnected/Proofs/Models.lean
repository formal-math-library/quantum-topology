import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.CorepresentedMaps
import Canon.Lemmas.InfinityCat.Proofs.StrictArrowSections
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartSectionsTensor

/-!
# Tensor products of resolved models and of the models

For a diagram of dg algebras the tensor products of resolutions of algebras of finite type with
its resolved values map to the tensor products of the algebras with the values, and the maps out
of an algebra into either form diagrams of simplicial sets.

## Main definitions

* `DerivedGeometry.resolvedModels`, `DerivedGeometry.discreteTensorModels`.
* `DerivedGeometry.tensorResolutionProj`: the projection.
* `DerivedGeometry.mapsDiagram`: the maps out of an algebra, in the universe of a coherent nerve.
-/

universe u

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace DerivedGeometry

open CommDGAlgCat
open RanContractible (Algebras discreteDG)

variable {k : Type u} [CommRing k]

section

variable {J : Type (u + 1)} [SmallCategory J]

/-- The maps out of an algebra into the values of a diagram. -/
def mapsDiagram (R : CommDGAlgCat.{u} k) (F : J ⥤ CommDGAlgCat.{u} k) : J ⥤ SSet.{u + 1} :=
  F ⋙ mapsFunctor R ⋙ SSet.uliftFunctor.{u + 1, u}

/-- A map of diagrams gives one of their maps out of an algebra. -/
def mapsDiagramMap (R : CommDGAlgCat.{u} k) {F G : J ⥤ CommDGAlgCat.{u} k} (α : F ⟶ G) :
    mapsDiagram R F ⟶ mapsDiagram R G :=
  Functor.whiskerRight α (mapsFunctor R ⋙ SSet.uliftFunctor.{u + 1, u})

end

variable [Algebra ℚ k] {D : Type (u + 1)} [Category.{u} D] (Q : D ⥤ CommDGAlgCat.{u} k)

/-- The resolved values of a diagram. -/
def resolvedModels : D ⥤ CommDGAlgCat.{u} k where
  obj d := semifreeResolution (Q.obj d)
  map f := resolutionMap (Q.map f)
  map_id d := (congrArg resolutionMap (Q.map_id d)).trans (resolutionMap_id _)
  map_comp f g := (congrArg resolutionMap (Q.map_comp f g)).trans (resolutionMap_comp _ _)

/-- The resolved values are semifree. -/
theorem isSemifree_resolvedModels (d : D) : IsSemifree ((resolvedModels Q).obj d) :=
  isSemifree_semifreeResolution _

/-- The tensor products of the algebras of finite type with the values. -/
def discreteTensorModels : D × Algebras k ⥤ CommDGAlgCat.{u} k where
  obj p := tensor (discreteDG p.2) (Q.obj p.1)
  map φ := tensorMap ((CommDGAlgCat.ofAlgebraFunctor k).map φ.2.hom) (Q.map φ.1)
  map_id p := by
    rw [prod_id]
    exact (congrArg₂ tensorMap ((CommDGAlgCat.ofAlgebraFunctor k).map_id p.2.obj)
      (Q.map_id p.1)).trans tensorMap_id
  map_comp φ ψ := by
    rw [prod_comp]
    exact (congrArg₂ tensorMap ((CommDGAlgCat.ofAlgebraFunctor k).map_comp φ.2.hom ψ.2.hom)
      (Q.map_comp φ.1 ψ.1)).trans (tensorMap_comp _ _ _ _)

/-- The projection of the resolutions, on the tensor products. -/
def tensorResolutionProj : tensorModels (resolvedModels Q) ⟶ discreteTensorModels Q where
  app _ := tensorMap (resolutionProj _) (resolutionProj _)
  naturality _ _ _ := (tensorMap_comp _ _ _ _).symm.trans
    ((congrArg₂ tensorMap (resolutionMap_proj _) (resolutionMap_proj _)).trans
      (tensorMap_comp _ _ _ _))

end DerivedGeometry

end
