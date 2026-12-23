/-
The homotopy bicategory of the cells of an n-fold Segal space and the official homotopy 2-category.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.MarkedLevels
import Canon.CobordismLurie.HomotopyBicategory.Proofs.Comparison

/-!
# The homotopy bicategory of an n-fold Segal space

The proofs on duals of braided fusion categories read adjoints in the bicategory
`BraidedDualizability.levelHomotopyBicat`, which is made from the bisimplicial space of 1- and
2-morphisms: its 1-morphisms are edges whose ends are marked by objects. For a 2-fold Segal space it
is called `BraidedDualizability.levelHomotopyBicatTwo`. The official homotopy 2-category
`CobordismLurie.HomotopyBicategory` is made from the homotopy fibres `X(a, b)`. For every n-fold
Segal space with `n ≥ 2` the two are biequivalent.

## Main definitions and statements

* `Published2.Links.HigherCat.levelComparison`: the pseudofunctor from the official homotopy
  2-category.
* `Published2.Links.HigherCat.bijective_obj_levelComparison`,
  `Published2.Links.HigherCat.isEquivalence_mapFunctor_levelComparison`: it is bijective on objects
  and an equivalence on each category of morphisms.
* `Published2.Links.HigherCat.exists_biequivalence_levelHomotopyBicatTwo`: the case `n = 2`.
-/

universe u

open CategoryTheory HigherCat HigherCat.Bridge BraidedDualizability CobordismLurie
open CobordismLow.DimensionTwo.DualPart

namespace Published2.Links.HigherCat

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X)

/-- The pseudofunctor from the official homotopy 2-category of an n-fold Segal space to the
homotopy bicategory of its 1- and 2-morphisms. -/
noncomputable def levelComparison :
    Pseudofunctor (HomotopyBicategory X hX) (levelHomotopyBicat hX.1) :=
  (HomotopyBicategory.cellsComparison hX).pseudofunctor

/-- The comparison takes an object to the same object. -/
theorem levelComparison_obj (a : HomotopyBicategory X hX) :
    (levelComparison hX).obj a = ⟨levelObject a.obj⟩ :=
  rfl

/-- The comparison is bijective on objects. -/
theorem bijective_obj_levelComparison : Function.Bijective (levelComparison hX).obj :=
  ⟨fun _ _ h => congrArg HomotopyBicategory.mk
    ((HomotopyBicategory.cellMark_bijective X).1 (congrArg MarkedBicat.mark h)),
    HomotopyBicategory.surjective_obj_cellsComparison hX⟩

/-- The comparison is an equivalence on each category of morphisms. -/
instance isEquivalence_mapFunctor_levelComparison (a b : HomotopyBicategory X hX) :
    ((levelComparison hX).mapFunctor a b).IsEquivalence :=
  HomotopyBicategory.isEquivalence_hom_cellsComparison hX a b

/-- The comparison keeps the 1-morphism of the n-fold Segal space that underlies a 1-morphism. -/
theorem mapPoint_levelComparison_map {a b : HomotopyBicategory X hX} (f : a ⟶ b) :
    mapPoint (pinnedι (X.cells 1)) (MarkedArr.edge ((levelComparison hX).map f)) =
      HomotopyBicategory.edge f :=
  HomotopyBicategory.mapPoint_pinnedι_cellsComparison hX f

/-- **The homotopy bicategory of a 2-fold Segal space in the proofs is biequivalent to the official
homotopy 2-category.** The pseudofunctor is the identity on objects and keeps the underlying
1-morphisms. -/
theorem exists_biequivalence_levelHomotopyBicatTwo {X : NUpleSimplicialSpace.{u} 2}
    (hX : IsNFoldSegal X) :
    ∃ F : Pseudofunctor (HomotopyBicategory X hX) (levelHomotopyBicatTwo hX.1),
      (∀ a, F.obj a = ⟨levelObjectTwo a.obj⟩) ∧ Function.Bijective F.obj ∧
        ∀ a b, (F.mapFunctor a b).IsEquivalence ∧ ∀ f : a ⟶ b,
          mapPoint (pinnedι (X.cells 1)) (MarkedArr.edge (F.map f)) = HomotopyBicategory.edge f :=
  ⟨levelComparison hX, levelComparison_obj hX, bijective_obj_levelComparison hX, fun _ _ =>
    ⟨inferInstance, mapPoint_levelComparison_map hX⟩⟩

end Published2.Links.HigherCat
