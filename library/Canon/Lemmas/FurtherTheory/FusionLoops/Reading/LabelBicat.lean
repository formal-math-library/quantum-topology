import Canon.Lemmas.BraidedDualizability.TransportedBicategory
import Canon.Lemmas.FurtherTheory.FusionLoops.Marked.PinnedSquares
import Canon.Lemmas.FurtherTheory.FusionLoops.Reading.PinnedComposition
import Canon.Lemmas.FurtherTheory.FusionLoops.Reading.WitnessCells

/-!
# Bicategories of labelled cells

* `Comparison`: a bicategory that receives the objects, arrows and arrows between arrows of `V`.
* `Labels`: the image of an object.
* `Bicat`: the bicategory of labels.
* `mapPoint_pinnedι_markedHom`: the 1-morphism of an arrow lies over the 1-cell of the arrow.
* `isInvertible_markedHom_idHom`: the 1-morphism of an identity arrow is invertible.
* `nonempty_iso_id_markedHom_idHom`: the 1-morphism of an identity arrow is isomorphic to the
  identity.
* `markedComparison`: the comparison of a complete space with its homotopy bicategory.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.BraidedDualizability

noncomputable section

universe v w w' u' a b

open CategoryTheory Bicategory _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.Reading

variable {n : ℕ} {V : NUpleSimplicialSpace.{v} (n + 2)} (hV : IsCompleteNFoldSegal V)

/-- A bicategory that receives the objects, arrows and arrows between arrows of `V`. -/
structure Comparison (B : Type u') [Bicategory.{w, w'} B] where
  /-- The image of an object. -/
  obj : V.Obj → B
  /-- The images of arrows and of arrows between arrows. -/
  hom : ∀ x y : V.Obj, hoCat (V.homSpace x y) ⥤ (obj x ⟶ obj y)
  /-- Arrows between arrows are all reached. -/
  full : ∀ x y, (hom x y).Full
  /-- Arrows between arrows are told apart. -/
  faithful : ∀ x y, (hom x y).Faithful
  /-- The identity arrow goes to the identity. -/
  idIso : ∀ x, (hom x x).obj (hoCat.mk (V.idHom x)) ≅ 𝟙 (obj x)
  /-- Composition goes to composition. -/
  compIso : ∀ {x y z : V.Obj} (p : hoCat (V.homSpace x y)) (q : hoCat (V.homSpace y z)),
    (hom x z).obj ((compFunctor hV x y z).obj (p, q)) ≅ (hom x y).obj p ≫ (hom y z).obj q
  /-- The comparison of composites is natural. -/
  compIso_natural : ∀ {x y z : V.Obj} {p p' : hoCat (V.homSpace x y)}
    {q q' : hoCat (V.homSpace y z)} (φ : p ⟶ p') (ψ : q ⟶ q'),
    (hom x z).map ((compFunctor hV x y z).map (Prod.mkHom φ ψ)) ≫ (compIso p' q').hom =
      (compIso p q).hom ≫ (hom x y).map φ ▷ (hom y z).obj q ≫ (hom x y).obj p' ◁ (hom y z).map ψ

/-- Labels of objects and arrows of `V` with chosen identities and composites. -/
structure Labels (I : Type a) where
  /-- The object of a label. -/
  obj : I → V.Obj
  /-- The labels of arrows. -/
  Arr : I → I → Type b
  /-- The arrow of a label. -/
  arr : ∀ {i j}, Arr i j → (V.homSpace (obj i) (obj j)).Obj
  /-- The label of the identity. -/
  id : ∀ i, Arr i i
  /-- It labels the identity. -/
  idIso : ∀ i, hoCat.mk (arr (id i)) ≅ hoCat.mk (V.idHom (obj i))
  /-- The label of a composite. -/
  comp : ∀ {i j l}, Arr i j → Arr j l → Arr i l
  /-- It labels the composite. -/
  compIso : ∀ {i j l} (f : Arr i j) (g : Arr j l),
    (compFunctor hV (obj i) (obj j) (obj l)).obj (hoCat.mk (arr f), hoCat.mk (arr g)) ≅
      hoCat.mk (arr (comp f g))

namespace Labels

variable {hV} {B : Type u'} [Bicategory.{w, w'} B] {I : Type a}
  (L : Labels.{v, a, b} hV I) (C : Comparison hV B)

attribute [local instance] Comparison.full Comparison.faithful

/-- The labels, read in the target of a comparison. -/
def transportData : TransportData B I where
  obj i := C.obj (L.obj i)
  Hom i j := InducedCategory (hoCat (V.homSpace (L.obj i) (L.obj j)))
    fun f : L.Arr i j => hoCat.mk (L.arr f)
  category _ _ := inferInstance
  toHom _ _ := inducedFunctor _ ⋙ C.hom _ _
  full _ _ := inferInstance
  faithful _ _ := inferInstance
  id i := L.id i
  idIso i := (C.hom _ _).mapIso (L.idIso i) ≪≫ C.idIso _
  comp f g := L.comp f g
  compIso f g := (C.hom _ _).mapIso (L.compIso f g).symm ≪≫ C.compIso _ _

/-- The bicategory of labels. -/
abbrev Bicat : Type a :=
  (L.transportData C).Index

end Labels

end BraidedDualizability.Reading

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.BraidedDualizability

noncomputable section

universe v

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace

open _root_.CobordismLow.DimensionTwo.DualPart CobordismLow.DimensionTwo.DualPart

open CobordismGeneral.Algebras

open _root_.TensorCat.TCPresentation (homSpaceArrow)

namespace BraidedDualizability.Reading

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)}

/-- The 1-morphism of an arrow lies over the 1-cell of the arrow. -/
theorem mapPoint_pinnedι_markedHom (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    (g : (X.homSpace x y).Obj) :
    mapPoint (pinnedι (X.cells 1)) ((markedHom hX x y).obj (hoCat.mk g)).edge =
      cellOfArrow g := by
  refine (congrArg (fun t => t.app (op ⦋0⦌) ((X.homSpace x y).objZero g))
    (hoPullback.map_fst ((cellsLevel X (op ⦋1⦌)).app (op ⦋0⦌))
      ((marksPoint X (a := 1) ![levelObject x, levelObject y]).app (op ⦋0⦌))
      ((endsBack X).app (op ⦋0⦌))
      (congrArg (fun t => t.app (op ⦋0⦌)) (ends_comp_endsBack X))
      (congrArg (fun t => t.app (op ⦋0⦌)) (objPoints_comp_endsBack X x y)))).trans ?_
  refine (congrArg (((cellsLevel X (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))
    (congrArg (fun t => t.app (op ⦋0⦌) g)
      ((homSpaceArrow X x y).naturality
        (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op))).trans ?_
  refine (map_app_map_app X _ _ (objMap (X := X.homSpace x y) (homSpaceArrow X x y) g)).trans ?_
  refine congrArg (fun t : (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌) ⟶
      (consFunctor (n + 1)).obj (⦋1⦌, zeroIndex (n + 1)) => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌)
    (objMap (X := X.homSpace x y) (homSpaceArrow X x y) g)) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Category.id_comp (𝟙 (⦋1⦌ : SimplexCategory))
  · exact (SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm

/-- The 1-morphism of an identity arrow is invertible. -/
theorem isInvertible_markedHom_idHom (hX : IsCompleteNFoldSegal X) (x : X.Obj) :
    IsInvertible ((markedHom hX x x).obj (hoCat.mk (X.idHom x))) := by
  obtain ⟨w, hw⟩ := cellOfArrow_idHom x
  exact isInvertible_of_π₀_eq_degenerate (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) _ w
    (congrArg SSet.π₀.mk ((mapPoint_pinnedι_markedHom hX (X.idHom x)).trans hw))

end BraidedDualizability.Reading

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.BraidedDualizability

noncomputable section

universe v

open CategoryTheory _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace

open _root_.CobordismLow.DimensionTwo.DualPart CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.Reading

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)} (hX : IsCompleteNFoldSegal X)

/-- The 1-morphism of an identity arrow is isomorphic to the identity. -/
theorem nonempty_iso_id_markedHom_idHom (x : X.Obj) :
    Nonempty ((markedHom hX x x).obj (hoCat.mk (X.idHom x)) ≅ 𝟙 (markedObj hX x)) := by
  refine nonempty_iso_id_of_idempotent (isInvertible_markedHom_idHom hX x)
    ((markedCompIsoApp hX _ _).symm ≪≫ (markedHom hX x x).mapIso ?_)
  have e₁ : (hoCat.map (X.compFirst x x x)).obj (hoCat.mk (X.idComp x)) = hoCat.mk (X.idHom x) :=
    congrArg hoCat.mk (compFirst_idComp X x)
  have e₂ : (hoCat.map (X.compSecond x x x)).obj (hoCat.mk (X.idComp x)) = hoCat.mk (X.idHom x) :=
    congrArg hoCat.mk (compSecond_idComp X x)
  have e₃ : (hoCat.map (X.compComposite x x x)).obj (hoCat.mk (X.idComp x)) =
      hoCat.mk (X.idHom x) :=
    congrArg hoCat.mk (compComposite_idComp X x)
  exact (compFunctor hX x x x).mapIso ((eqToIso e₁.symm).prod (eqToIso e₂.symm)) ≪≫
    (compFunctorIso hX x x x).app (hoCat.mk (X.idComp x)) ≪≫ eqToIso e₃

/-- The comparison of a complete space with its homotopy bicategory. -/
def markedComparison : Comparison hX (levelHomotopyBicat hX.1.1) where
  obj := markedObj hX
  hom := markedHom hX
  full := full_markedHom hX
  faithful := faithful_markedHom hX
  idIso x := (nonempty_iso_id_markedHom_idHom hX x).some
  compIso := markedCompIsoApp hX
  compIso_natural := markedCompIso_natural hX

end BraidedDualizability.Reading

end

end FurtherTheory.FusionLoops
