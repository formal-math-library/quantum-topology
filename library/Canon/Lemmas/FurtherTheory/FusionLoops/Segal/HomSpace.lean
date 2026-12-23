import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.CellsPlace
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.Pinned
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Pinned edges along a map that is an equivalence on spaces of arrows

* `isIso_endsMap`: a pair of ends is a pair of levels of objects.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

open _root_.HigherCat HigherCat HigherCat.Bridge NUpleSimplicialSpace

namespace CobordismGeneral.Algebras

section Points

variable {Y' Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- The marks of the vertices of a level, as a discrete simplicial set over the vertices of the
points of that level. -/
noncomputable abbrev markFamily (Y : SimplicialObject (SimplicialObject SSet.{u}))
    (a b : SimplexCategoryᵒᵖ) :
    discrete.obj (Fin (a.unop.len + 1) → levelPoint Y 0) ⟶
      ((vertexRows (Y _⦋0⦌)).obj a).obj b :=
  ((markLeg Y).app a).app b

end Points

section Cells

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2))

/-- A multi-index has one map to the index of the marks. -/
theorem markIndex_hom_ext {k : Fin (n + 2) → SimplexCategory}
    (f g : k ⟶ (cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌)) : f = g := by
  rw [← cancel_mono (cellPlaceIso (n := n) ⦋0⦌ ⦋0⦌).inv]
  funext i
  induction i using Fin.cases with
  | zero => exact SimplexCategory.isTerminalZero.hom_ext _ _
  | succ j => induction j using Fin.cases <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The map between the zero index and the index of the marks. -/
def markIndexHom (n : ℕ) :
    zeroIndex (n + 2) ⟶ (cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌) :=
  fun _ => SimplexCategory.const _ _ 0

/-- The object of a mark. -/
abbrev markObj (j : levelPoint (X.cells 1) 0) : X.Obj :=
  (X.map (markIndexHom n).op).app (op ⦋0⦌) j

/-- The index of a level of the cells, after the first. -/
abbrev placeIndex (n : ℕ) (b : SimplexCategoryᵒᵖ) : (Fin (n + 1) → SimplexCategory)ᵒᵖ :=
  op ((onePlace n).obj b.unop)

/-- A level of the cells is a level of the space split in the first direction. -/
noncomputable abbrev placeMap (a b : SimplexCategoryᵒᵖ) :
    ((X.cells 1).obj a).obj b ⟶ (X.curry.obj a).obj (placeIndex n b) :=
  (X.mapIso (cellPlaceIso (n := n) a.unop b.unop).op).hom

/-- A degenerate mark is the degenerate object of the mark. -/
theorem const_comp_placeMap (j : levelPoint (X.cells 1) 0) (b : SimplexCategoryᵒᵖ) :
    SSet.const ((((pointsMap ((X.cells 1) _⦋0⦌)).app b).app (op ⦋0⦌)) j) ≫
        placeMap X (op ⦋0⦌) b =
      (X.objPoint (markObj X j)).app (placeIndex n b) := by
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  have e : ((pointsMap ((X.cells 1) _⦋0⦌)).app b).app (op ⦋0⦌) j =
      (X.map ((cellIndexFunctor 1 (n + 2)).map (X := (⦋0⦌, b.unop)) (Y := (⦋0⦌, ⦋0⦌))
        (𝟙 _, SimplexCategory.const b.unop ⦋0⦌ 0)).op).app (op ⦋0⦌) j :=
    congrArg _ (discreteVertexMap_app_zero _ _)
  rw [e]
  change (X.map (cellPlaceHom ⦋0⦌ b.unop).op).app (op ⦋0⦌) _ =
    (X.map (toZero _).op).app (op ⦋0⦌) ((X.map (markIndexHom n).op).app (op ⦋0⦌) j)
  have key : ∀ {p q r : Fin (n + 2) → SimplexCategory} (u : p ⟶ q) (v : q ⟶ r)
      (z : (X.obj (op r)) _⦋0⦌), (X.map u.op).app (op ⦋0⦌) ((X.map v.op).app (op ⦋0⦌) z) =
        (X.map (u ≫ v).op).app (op ⦋0⦌) z := fun u v z => by
    rw [op_comp, X.map_comp]
    rfl
  refine (key _ _ j).trans (Eq.trans ?_ (key _ _ j).symm)
  exact congrArg (fun t : (consFunctor (n + 1)).obj (⦋0⦌, (onePlace n).obj b.unop) ⟶
    (cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌) => (X.map t.op).app (op ⦋0⦌) j)
    (markIndex_hom_ext _ _)

/-- The two ends of an edge of the cells, as levels of objects. -/
noncomputable abbrev endsMap (b : SimplexCategoryᵒᵖ) :
    ((vertexRows ((X.cells 1) _⦋0⦌)).obj (op ⦋1⦌)).obj b ⟶
      (X.curry.obj (op ⦋0⦌)).obj (placeIndex n b) ⊗ (X.curry.obj (op ⦋0⦌)).obj (placeIndex n b) :=
  lift (vertexPower.π (op ⦋1⦌) _ (0 : Fin 2) ≫ placeMap X (op ⦋0⦌) b)
    (vertexPower.π (op ⦋1⦌) _ (1 : Fin 2) ≫ placeMap X (op ⦋0⦌) b)

/-- A pair of ends is a pair of levels of objects. -/
theorem isIso_endsMap (b : SimplexCategoryᵒᵖ) : IsIso (endsMap X b) := by
  let P : (X.curry.obj (op ⦋0⦌)).obj (placeIndex n b) ⟶ ((X.cells 1).obj (op ⦋0⦌)).obj b :=
    (X.mapIso (cellPlaceIso (n := n) ⦋0⦌ b.unop).op).inv
  have h₁ : placeMap X (op ⦋0⦌) b ≫ P = 𝟙 _ :=
    (X.mapIso (cellPlaceIso (n := n) ⦋0⦌ b.unop).op).hom_inv_id
  have h₂ : P ≫ placeMap X (op ⦋0⦌) b = 𝟙 _ :=
    (X.mapIso (cellPlaceIso (n := n) ⦋0⦌ b.unop).op).inv_hom_id
  refine ⟨vertexPower.lift (op ⦋1⦌) fun v : Fin 2 => ![fst _ _ ≫ P, snd _ _ ≫ P] v,
    vertexPower.hom_ext fun (v : Fin 2) => ?_, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · fin_cases v
    · exact ((Category.assoc (vertexPower.π (op ⦋1⦌) _ (0 : Fin 2)) _ P).trans
        (congrArg (vertexPower.π (op ⦋1⦌) _ (0 : Fin 2) ≫ ·) h₁)).trans (Category.comp_id _)
    · exact ((Category.assoc (vertexPower.π (op ⦋1⦌) _ (1 : Fin 2)) _ P).trans
        (congrArg (vertexPower.π (op ⦋1⦌) _ (1 : Fin 2) ≫ ·) h₁)).trans (Category.comp_id _)
  · exact ((Category.assoc (fst _ _) P _).trans (congrArg (fst _ _ ≫ ·) h₂)).trans
      (Category.comp_id _)
  · exact ((Category.assoc (snd _ _) P _).trans (congrArg (snd _ _ ≫ ·) h₂)).trans
      (Category.comp_id _)

end Cells

end CobordismGeneral.Algebras

end FurtherTheory.FusionLoops
