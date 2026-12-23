/-
The décalage of a map at the unit is the map of the undercategories of the unit.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.DecalageMap
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.UnderCartesian
import Canon.Lemmas.Links2.Proofs.Undercategory.Decalage

/-!
# The décalage of a map at the unit

The proofs about field theories take the décalage at the unit also of a map between functors from
Segal's category to bisimplicial spaces.  The décalages of the functors are parts of the
undercategories of their units, and the décalage of the map is the map of these parts that it gives.

## Main result

* `decalageMap_comp_decalageIso`: the two maps agree.
-/

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory
open FusionFieldTheory.Codiagonal

noncomputable section

namespace Published2.Links.Undercategory

section Levels

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (F : C ⟶ C')

/-- The maps out of the value at `⟨0⟩` are natural in the functor. -/
def unitArrowsMap (m : SegalGamma) : (unitArrows C).obj m ⟶ (unitArrows C').obj m :=
  Arrow.homMk ((splitFirst 1).map (F.app (0 : ℕ))) ((splitFirst 1).map (F.app m)) (by
    change (splitFirst 1).map _ ≫ (splitFirst 1).map _ = (splitFirst 1).map _ ≫ (splitFirst 1).map _
    rw [← Functor.map_comp, ← Functor.map_comp, F.naturality])

/-- A map with the identities of the two indices. -/
abbrev indexMap {X Y : Arrow Spaces} (f : X ⟶ Y) (a : SimplexCategoryᵒᵖ)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) : ((X, a), k) ⟶ ((Y, a), k) :=
  Prod.mkHom (Prod.mkHom f (𝟙 a)) (𝟙 k)

theorem cells_map (D : Arrow Spaces ⥤ Spaces) {X Y : Arrow Spaces} (f : X ⟶ Y)
    (a : SimplexCategoryᵒᵖ) (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (cells D).map (indexMap f a k) = ((D.map f).app a).app k := by
  simp

/-- The map of undercategories at a level. -/
theorem unitUnder_map_app (m : SegalGamma) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (((atUnit 1 (productUnder 1)).map F).app m).app q =
      (hoPullbackFunctor vertexLeg degenerateLeg).map
        (indexMap (unitArrowsMap F m) (op (q.unop 0)) (op (tail q.unop))) :=
  rfl

/-- The isomorphism of the two at a level. -/
theorem decalageProductIso_hom_app (m : SegalGamma) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    ((decalageProductIso C).hom.app m).app q =
      hoPullback.map ((shiftedCells C).hom.app (m, q)) ((sourceCells C).hom.app (m, q))
        ((targetCells C).hom.app (m, q)) (NatTrans.congr_app (decalageLeg_comp C) (m, q))
        (NatTrans.congr_app (unitLeg_comp C) (m, q)) :=
  (Category.comp_id _).trans (Category.comp_id _)

/-- The map of décalages at a level. -/
theorem decalageMap_app (m : SegalGamma) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    ((decalageMap F).app m).app q =
      hoPullback.map ((cellsOf F shiftLevels).app (m, q))
        ((pairOf (cellsOf F rowLevels) (unitOf F)).app (m, q))
        ((pairOf (cellsOf F (𝟭 _)) (cellsOf F colLevels)).app (m, q))
        (NatTrans.congr_app (decalageLeg_cellsOf F) (m, q))
        (NatTrans.congr_app (unitLeg_cellsOf F) (m, q)) :=
  rfl

end Levels

/-- The isomorphism with one homotopy fibre product over a product is natural. -/
theorem decalageMap_comp_decalageProductIso {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (F : C ⟶ C') : decalageMap F ≫ (decalageProductIso C').hom =
      (decalageProductIso C).hom ≫ (atUnit 1 (productUnder 1)).map F := by
  refine NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun q ↦ ?_))
  refine (congrArg₂ (· ≫ ·) (decalageMap_app F m q) (decalageProductIso_hom_app m q)).trans
    (Eq.trans ?_
      (congrArg₂ (· ≫ ·) (decalageProductIso_hom_app m q) (unitUnder_map_app F m q)).symm)
  have hv := vertexLeg.naturality (indexMap (unitArrowsMap F m) (op (q.unop 0)) (op (tail q.unop)))
  have hd :=
    degenerateLeg.naturality (indexMap (unitArrowsMap F m) (op (q.unop 0)) (op (tail q.unop)))
  have h D := (cells_map D (unitArrowsMap F m) (op (q.unop 0)) (op (tail q.unop))).symm
  refine hoPullback_map_square _ _ _ _ _ _ hv.symm hd.symm ?_ ?_ ?_
  · exact ((F.app m).naturality _).symm.trans
      (congrArg (_ ≫ ·) (h (Arrow.rightFunc ⋙ Decalage.dec _)))
  · refine (tensorHom_comp_tensorHom _ _ _ _).trans
      (Eq.trans (congrArg₂ (fun f g ↦ f ⊗ₘ g) ?_ ?_) (tensorHom_comp_tensorHom _ _ _ _).symm)
    · exact ((F.app m).naturality _).symm.trans (congrArg (_ ≫ ·) (h rows))
    · exact ((F.app (0 : ℕ)).naturality _).symm.trans (congrArg (_ ≫ ·) (h points))
  · refine (tensorHom_comp_tensorHom _ _ _ _).trans
      (Eq.trans (congrArg₂ (fun f g ↦ f ⊗ₘ g) ?_ ?_) (tensorHom_comp_tensorHom _ _ _ _).symm)
    · exact ((F.app m).naturality _).symm.trans (congrArg (_ ≫ ·) (h (Arrow.rightFunc ⋙ 𝟭 _)))
    · exact ((F.app m).naturality _).symm.trans (congrArg (_ ≫ ·) (h columns))

/-- **The décalage of a map.** The isomorphism of the décalage at the unit with the cells of the
undercategory of the unit with degenerate rows is natural: it takes the décalage of a map `F` of
functors from Segal's category to bisimplicial spaces to the map of these cells given by `F`. -/
theorem decalageMap_comp_decalageIso {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (F : C ⟶ C') : decalageMap F ≫ (decalageIso C').hom =
      (decalageIso C).hom ≫ (atUnit 1 (degenerateUnder 1)).map F := by
  rw [decalageIso, decalageIso, Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
    decalageMap_comp_decalageProductIso, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((atUnitIso 1).hom.naturality F)

end Published2.Links.Undercategory
