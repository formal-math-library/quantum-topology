import Canon.Lemmas.HigherFusion.Ribbon.Cells.Basic
import Canon.Lemmas.HigherFusion.Ribbon.Strata.ConstantBundles
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Identities
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Nerve

/-!
# The bundles over the simplex of chains of framed maps of cells

The stratified spaces of the cells are the fibres of a simplicial space of solidly framed
constructible bundles.  A chain of framed maps of cells gives a bundle over the simplex, and this is
natural in the simplex and in the parameters.

## Main definitions

* `HigherFusion.cellRegions`: the stratified spaces of the cells, as labels of the fibres.
* `HigherFusion.thinToRigid`: the bundles of chains of framed maps.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

open Region

open ParameterSpace (simplex)

/-- The simplicial set of the cells over simplices. -/
def cellLabels : SSet.{0} where
  obj L := SimplexCell L.unop.len
  map α := TypeCat.ofHom (SimplexCell.restrict α.unop.toOrderHom)
  map_id _ := by
    ext J : 3
    exact J.restrict_id
  map_comp α β := by
    ext J : 3
    exact J.restrict_comp α.unop.toOrderHom β.unop.toOrderHom

/-- The stratified spaces of the cells, as labels of the fibres of bundles. -/
def cellRegions : cellLabels ⟶ regions where
  app _ := TypeCat.ofHom fun J => Cell.region (SimplexCell.cell J)
  naturality _ _ _ := rfl

variable {m n q : ℕ}

/-- The bundle over the simplex of a chain of framed maps. -/
def chainBundle (x : ComposableArrows (RegionCell Cell.region q) n) :
    SimplexBundle (simplex q) n :=
  .ofMaps (fun j => Cell.region (RegionCell.cell (x.obj j))) (fun _ _ h => x.map (homOfLE h))
    x.map_id fun _ _ _ h h' => (x.map_comp (homOfLE h) (homOfLE h')).symm

/-- The bundle of a chain is natural in the simplex. -/
theorem chainBundle_reindex (x : ComposableArrows (RegionCell Cell.region q) n)
    (θ : Fin (m + 1) →o Fin (n + 1)) :
    (chainBundle x).reindex θ = chainBundle (θ.monotone.functor ⋙ x) :=
  SimplexBundle.ofMaps_reindex (hid := x.map_id) θ

/-- The bundles of chains of framed maps. -/
def thinToRigid : levelNerve thinCells ⟶
    rigidBundles cellRegions ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{0}).obj (op ⦋0⦌) where
  app N :=
    { app := fun L => TypeCat.ofHom
        fun x : ComposableArrows (RegionCell Cell.region L.unop.len) N.unop.len =>
          (⟨⟨fun _ j => x.obj j, (chainBundle x).idChain 0, fun _ _ => rfl⟩,
            fun _ _ => rfl, (chainBundle x).isRigid_idChain 0⟩ : Subtype _)
      naturality := fun L L' α => by
        ext x : 3
        exact Subtype.ext (LabelledChain.ext rfl rfl) }
  naturality N N' θ := by
    ext L x : 5
    exact Subtype.ext (LabelledChain.ext rfl ((congrArg (SimplexBundle.idChain · 0)
      (chainBundle_reindex x θ.unop.toOrderHom).symm).trans
        ((chainBundle x).idChain_reindex 0 _).symm))

end HigherFusion

end
