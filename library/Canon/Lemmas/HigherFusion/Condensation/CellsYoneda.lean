import Canon.HigherCat.InftyNCat
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherFusion.Condensation.CellShapeLocal
import Canon.Lemmas.HigherFusion.Condensation.DiscreteMappingSpace

/-!
# The Yoneda lemma for the maps out of the cells

The space of homotopy coherent maps out of the cell of shape `K` into an n-uple simplicial space
`C` is equivalent to the level `K` of `C`, by the strict maps that the simplices classify. For a
complete n-fold Segal space so is that out of the free category on the cell.

## Main results

* `HigherFusion.Condensation.isWeakEquivalence_toMapsFromCells`
* `HigherFusion.Condensation.isWeakEquivalence_precomp_cellsUnit`
* `HigherFusion.Condensation.levelwiseWeakEquivalences_cellsUnit`
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat

namespace HigherFusion.Condensation

variable {N n : ℕ}

/-- The generator of a representable, as a universal element. -/
def representableUniversalElement (a : Fin N → SimplexCategory) :
    UniversalElement (representablePresheaf.{u} a) (op a) where
  elt := ULift.up (𝟙 a)
  arrow p := p.down.op
  map_arrow p := ULift.ext _ _ (show p.down ≫ 𝟙 a = p.down from Category.comp_id _)
  arrow_map f := congrArg Quiver.Hom.op (Category.comp_id f.unop)

/-- The maps classified by the simplices are equivalences of the levels of `C` with the spaces of
maps out of the cells. -/
theorem isWeakEquivalence_toMapsFromCells (C : NUpleSimplicialSpace.{u} N)
    (K : (Fin N → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((toMapsFromCells C).app K) :=
  IsWeakEquivalence.of_comp_right
    ((representableUniversalElement K.unop).isWeakEquivalence_evalAt C)
    ((toMapsFromCells_evalAt C K).symm ▸ isWeakEquivalence_id _)

/-- Restriction to the cells from the free categories on them is an equivalence. -/
theorem isWeakEquivalence_precomp_cellsUnit {C : NUpleSimplicialSpace.{u} (n + 1)}
    (hC : IsCompleteNFoldSegal C) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((mapsFromPrecomp
      (pushout.inl (vertexFacesι.{u} n) (vertexFacesCollapse.{u} n) ≫
          walkingCellsUnit.{u} n) C).app K) := by
  change IsWeakEquivalence (coherentNat.precomp ((pushout.inl (vertexFacesι.{u} n)
    (vertexFacesCollapse.{u} n)).app K.unop ≫ (walkingCellsUnit.{u} n).app K.unop) C)
  erw [coherentNat.precomp_comp]
  exact ((isFreeOn_walkingCellsUnit K.unop).2 C hC).comp (isWeakEquivalence_precomp_cellShape_inl
      K.unop hC)

/-- The spaces of maps into a diagram of Kan complexes are Kan complexes. -/
theorem kanComplex_mapsFrom (A : (Fin N → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} N)
    {C : NUpleSimplicialSpace.{u} N} (kC : ∀ K, SSet.KanComplex (C.obj K))
    (K : (Fin N → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((mapsFrom A C).obj K) :=
  coherentNat.kanComplex_of_kanComplex kC

/-- The maps out of the cells into a complete n-fold Segal space form one. -/
theorem isCompleteNFoldSegal_mapsFrom_representable {C : NUpleSimplicialSpace.{u} N}
    (hC : IsCompleteNFoldSegal C) :
    IsCompleteNFoldSegal (mapsFrom (representableFunctor.{u} N) C) :=
  (isCompleteNFoldSegal_iff_of_isWeakEquivalence (toMapsFromCells C)
    (isWeakEquivalence_toMapsFromCells C) (fun K => hC.2.1 K.unop)
    (kanComplex_mapsFrom _ fun K => hC.2.1 K.unop)).1 hC

/-- The functors out of the free cells form a complete n-fold Segal space. -/
theorem isCompleteNFoldSegal_mapsFrom_cells {C : NUpleSimplicialSpace.{u} (n + 1)}
    (hC : IsCompleteNFoldSegal C) : IsCompleteNFoldSegal (mapsFrom (walkingCells.{u} n) C) :=
  (isCompleteNFoldSegal_iff_of_isWeakEquivalence _ (isWeakEquivalence_precomp_cellsUnit hC)
    (kanComplex_mapsFrom _ fun K => hC.2.1 K.unop) (kanComplex_mapsFrom _ fun K => hC.2.1 K.unop)).2
    (isCompleteNFoldSegal_mapsFrom_representable hC)

/-- The restriction from the free cells, as an equivalence of (∞,n+1)-categories. -/
theorem levelwiseWeakEquivalences_cellsUnit (C : InftyNCat.{u} (n + 1)) :
    levelwiseWeakEquivalences (n + 1)
      (ObjectProperty.homMk (mapsFromPrecomp
          (pushout.inl (vertexFacesι.{u} n) (vertexFacesCollapse.{u} n) ≫
              walkingCellsUnit.{u} n) C.space) :
        (⟨_, isCompleteNFoldSegal_mapsFrom_cells C.property⟩ : InftyNCat.{u} (n + 1)) ⟶
          ⟨_, isCompleteNFoldSegal_mapsFrom_representable C.property⟩) :=
  fun k => isWeakEquivalence_precomp_cellsUnit C.property (op k)

end HigherFusion.Condensation
