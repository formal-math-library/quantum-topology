import Canon.Bridge.Proofs.Export.Higher.QuasicategoryEdges
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Other.Proofs.HigherCategory.Quasicategory.HigherMonoidal
import Canon.Published3.InfinityCategory.CoconeSlice
import Canon.Published3.InfinityCategory.CoreMap

/-!
# Cocones under a diagram and maps of cores

Some proofs about infinity-categories use a simplicial set `SSet.coconeSpace_o F` of cocones under
a diagram `F` and a core `SSet.core X` of their own.  The isomorphism
`InfinityCat.altSlice.isoCoconeSpace F` identifies the official slice under `F` with the former.
This file shows that it respects the cone points, the cocones of natural transformations and the
composition with a map, and that the maps of cores agree.

## Main results

* `Published3.Links.CoconeSlice.exists_simplexEquiv`: the simplices of the slice are the cocone
  simplices.
* `Published3.Links.CoconeSlice.isoCoconeSpace_apex`, `isoCoconeSpace_ofHomotopy`,
  `isoCoconeSpace_map`, `simplexEquiv_map`.
* `Published3.Links.CoconeSlice.coreMap_eq`: the maps of cores agree for infinity-categories.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace Published3.Links.CoconeSlice

variable {K X Y : SSet.{u}}

/-- **Simplices of the slice.** The simplices of the official slice under `F` correspond to the
cocone simplices: the map from the cylinder is the same, and the map from the simplex to `X` is the
one that the simplex at the cone point classifies. -/
theorem exists_simplexEquiv (F : K ⟶ X) (m : SimplexCategoryᵒᵖ) :
    ∃ e : (altSlice F).obj m ≃ SSet.CoconeSimplex F m,
      ∀ s, (e s).hom = s.1.1 ∧ SSet.yonedaEquiv.symm (e s).apex = s.1.2 :=
  ⟨altSlice.simplexEquiv F m, fun _ => ⟨rfl, SSet.yonedaEquiv.symm_apply_apply _⟩⟩

/-- **Cone points.** The isomorphism of the two slices respects the projections to the cone
point. -/
theorem isoCoconeSpace_apex (F : K ⟶ X) :
    (altSlice.isoCoconeSpace F).hom ≫ SSet.coconeSpace_o.apex F =
      Published3.CoconeSlice.apex F :=
  rfl

/-- **Cocones of natural transformations.** The isomorphism of the two slices sends the official
cocone of a natural transformation to a constant diagram to the cocone of the proofs. -/
theorem isoCoconeSpace_ofHomotopy {F : K ⟶ X} {x : X _⦋0⦌}
    (H : SSet.Homotopy F (SSet.const x)) :
    (altSlice.isoCoconeSpace F).hom.app _ (Published3.CoconeSlice.ofHomotopy H) =
      SSet.coconeSpace_o.ofHomotopy H :=
  SSet.CoconeSimplex.ext (SSet.yonedaEquiv_const x) rfl

/-- **Composition of cocone simplices.** The composition of a simplex of the slice with a map `G`
is the same for the official slice and for the cocone simplices. -/
theorem simplexEquiv_map (F : K ⟶ X) (G : X ⟶ Y) (m : SimplexCategoryᵒᵖ)
    (s : (altSlice F).obj m) :
    altSlice.simplexEquiv (F ≫ G) m ((Published3.CoconeSlice.map G F).app m s) =
      (altSlice.simplexEquiv F m s).postcomp G :=
  SSet.CoconeSimplex.ext (SSet.yonedaEquiv_comp _ _) rfl

/-- **Functoriality in the target.** The isomorphisms of the slices respect the maps that
composition with `G` induces. -/
theorem isoCoconeSpace_map (F : K ⟶ X) (G : X ⟶ Y) :
    Published3.CoconeSlice.map G F ≫ (altSlice.isoCoconeSpace (F ≫ G)).hom =
      (altSlice.isoCoconeSpace F).hom ≫ SSet.coconeSpace_o.map F G :=
  SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s => simplexEquiv_map F G m s

/-- **Maps of cores.** The cores of two infinity-categories are those of the proofs, and the map of
cores that a map of infinity-categories induces is the same. -/
theorem coreMap_eq [SSet.Quasicategory X] [SSet.Quasicategory Y] (φ : X ⟶ Y) :
    (SSet.Subcomplex.eqToIso (Export.Higher.core_eq X)).hom ≫ SSet.coreMap φ =
      Published3.InfinityCore.map φ ≫
        (SSet.Subcomplex.eqToIso (Export.Higher.core_eq Y)).hom :=
  rfl

end Published3.Links.CoconeSlice
