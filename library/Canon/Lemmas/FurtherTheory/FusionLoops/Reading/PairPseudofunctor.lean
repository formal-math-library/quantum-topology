import Canon.Lemmas.CobordismLow.DimensionTwo.LocalSection
import Canon.Lemmas.FurtherTheory.FusionLoops.Marked.Product
import Canon.Lemmas.FurtherTheory.FusionLoops.Reading.PairSpan

/-!
# Homotopy bicategories along pair spans

* `levelObject`: an object as a point of the objects of the bisimplicial space of 1-cells.
* `levelHomotopyBicat`: the homotopy bicategory of 1- and 2-morphisms of an n-fold Segal space.
* `cellsPseudofunctor`: the pseudofunctor of a map of fold Segal spaces between homotopy
  bicategories of 1-cells.
* `isEquivalence_cells`: the pseudofunctor to pairs of a pair span is an equivalence on
  1-morphisms.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability

open _root_.HigherCat HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace

open CobordismLow.DimensionTwo.DualPart

open scoped Bicategory

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}

/-- An object as a point of the objects of the bisimplicial space of 1-cells. -/
noncomputable def levelObject (x : X.Obj) : levelPoint (X.cells 1) 0 :=
  (X.map (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))).op).app (op ⦋0⦌) x

/-- The pinned cells of 1- and 2-morphisms of an n-fold Segal space form a marked space. -/
theorem isMarked_levelCells (hX : IsNUpleSegal X) : IsMarked (pinnedMark (X.cells 1)) :=
  isMarked_pinned (fun a => hX.isSegalSpace_cells_row (by omega) a)
    (fun b => hX.isSegalSpace_cells_column one_pos (by omega) b)

/-- The homotopy bicategory of 1- and 2-morphisms of an n-fold Segal space. -/
abbrev levelHomotopyBicat (hX : IsNUpleSegal X) : Type u :=
  MarkedBicat (isMarked_levelCells hX)

end BraidedDualizability

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

noncomputable section

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory _root_.HigherCat
  HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace SSet.modelCategoryQuillen

open CobordismLow.DimensionTwo.DualPart

open scoped Bicategory CategoryTheory.Prod

namespace BraidedDualizability.Reading

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{v} (n + 2)}

/-- The rows of the 1-cells of an n-uple Segal space are Segal spaces. -/
theorem isSegalSpace_oneCells_row (hX : IsNUpleSegal X) (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((X.cells 1).obj a) :=
  hX.isSegalSpace_cells_row (by omega) a

/-- The columns of the 1-cells of an n-uple Segal space are Segal spaces. -/
theorem isSegalSpace_oneCells_column (hX : IsNUpleSegal X) (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace (X.cells 1 ⋙ (evaluation _ _).obj b) :=
  hX.isSegalSpace_cells_column one_pos (by omega) b

/-- The pseudofunctor of a map of fold Segal spaces between homotopy bicategories of 1-cells. -/
def cellsPseudofunctor (hX : IsNUpleSegal X) (hX' : IsNUpleSegal X') (φ : X ⟶ X') :
    levelHomotopyBicat hX ⥤ᵖ levelHomotopyBicat hX' :=
  (pinnedMarkMap (cellsMap 1 φ) (isSegalSpace_oneCells_row hX)
    (isSegalSpace_oneCells_column hX)
    (isSegalSpace_oneCells_row hX')
    (isSegalSpace_oneCells_column hX')).pseudofunctor

variable {P A B : NUpleSimplicialSpace.{v} (n + 2)} {α : P ⟶ A} {β : P ⟶ B}

/-- The pseudofunctor to pairs of a pair span. -/
abbrev IsPairSpan.cellsPairing (h : IsPairSpan α β) :
    levelHomotopyBicat h.segal.1 ⥤ᵖ
      levelHomotopyBicat h.fst_complete.1.1 ×
        levelHomotopyBicat h.snd_complete.1.1 :=
  (cellsPseudofunctor h.segal.1 h.fst_complete.1.1 α).pairing
    (cellsPseudofunctor h.segal.1 h.snd_complete.1.1 β)

/-- The pseudofunctor to pairs of a pair span is an equivalence on 1-morphisms. -/
theorem IsPairSpan.isEquivalence_cells (h : IsPairSpan α β)
    (a a' : levelHomotopyBicat h.segal.1) :
    (h.cellsPairing.mapFunctor a a').IsEquivalence :=
  CobordismLow.DimensionTwo.DualPart.isEquivalence_pairFunctor (cellsMap 1 α) (cellsMap 1 β)
    (isSegalSpace_oneCells_row h.segal.1)
    (isSegalSpace_oneCells_column h.segal.1)
    (isSegalSpace_oneCells_row h.fst_complete.1.1)
    (isSegalSpace_oneCells_column h.fst_complete.1.1)
    (isSegalSpace_oneCells_row h.snd_complete.1.1)
    (isSegalSpace_oneCells_column h.snd_complete.1.1)
    (fun a b => h.weak (op ((cellIndexFunctor 1 (n + 2)).obj (a.unop, b.unop)))) a a'

end BraidedDualizability.Reading

end

end FurtherTheory.FusionLoops
