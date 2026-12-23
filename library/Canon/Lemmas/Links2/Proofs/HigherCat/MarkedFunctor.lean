import Canon.Lemmas.Links2.Proofs.HigherCat.MarkedArr
import Canon.Lemmas.Links2.Proofs.HigherCat.MarkedReading

/-!
# The pseudofunctor of a map of marked spaces

In the proofs a bisimplicial space whose objects carry marks has a bicategory, with the marks as
objects and the edges between them as 1-morphisms, and a map of such spaces has a pseudofunctor.
Officially such a space is a 2-fold Segal space, it has a homotopy 2-category, and a map has the
pseudofunctor `StatementNotions.homotopyBicategoryMap`. The two bicategories are biequivalent, and the
two pseudofunctors agree.

## Main definitions and statements

* `Published2.Links.HigherCat.twofoldComparison`: the comparison of the two bicategories.
* `Published2.Links.HigherCat.surjective_obj_twofoldComparison`,
  `Published2.Links.HigherCat.isEquivalence_mapFunctor_twofoldComparison`: it is a biequivalence.
* `Published2.Links.HigherCat.homotopyBicategoryMap_comp_twofoldComparison`: the two pseudofunctors
  agree.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLurie StatementNotions CobordismLow.DimensionTwo.DualPart

namespace Published2.Links.HigherCat

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S S' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}

/-- A marked bisimplicial space is a 2-fold Segal space. -/
theorem isNFoldSegal_twofold (h : IsMarked σ) : IsNFoldSegal (twofold W) := by
  refine ⟨Fin.forall_fin_two.2 ⟨fun k => ?_, fun k => ?_⟩,
    Fin.forall_fin_two.2 ⟨fun k l => ?_, fun k l => ?_⟩⟩
  · let e : W ⋙ (evaluation _ _).obj (op (k 1)) ≅ (twofold W).slice 0 k :=
      NatIso.ofComponents (fun a => Iso.refl _) fun {a b} f => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact ((congrArg ((W.map f).app (op (k 1)) ≫ ·) ((W.obj b).map_id _)).trans
          (Category.comp_id _)).symm
    exact (h.column _).of_iso e
  · let e : W.obj (op (k 0)) ≅ (twofold W).slice 1 k :=
      NatIso.ofComponents (fun a => Iso.refl _) fun {a b} f => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact ((congrArg (fun t => t.app a ≫ (W.obj (op (k 0))).map f) (W.map_id _)).trans
          (Category.id_comp _)).symm
    exact (h.row _).of_iso e
  · have e : ((freezeFunctor 0 k).op ⋙ twofold W).map (toZero l).op =
        (W _⦋0⦌).map ((l 1).const ⦋0⦌ 0).op := by
      refine (congrArg (fun t => t.app (op ⦋0⦌) ≫ (W _⦋0⦌).map ((l 1).const ⦋0⦌ 0).op)
        (W.map_id _)).trans (Category.id_comp _)
    rw [e]
    exact .of_comp_right (h.mark _)
      ((σ.naturality ((l 1).const ⦋0⦌ 0).op).symm ▸ (h.mark _).comp (isWeakEquivalence_id _))
  · have e : ((freezeFunctor 1 k).op ⋙ twofold W).map (toZero l).op = 𝟙 _ :=
      (congrArg₂ (fun t v => t.app (op ⦋0⦌) ≫ v) (W.map_id _) ((W.obj _).map_id _)).trans
        (Category.id_comp _)
    exact e ▸ isWeakEquivalence_id _

variable (W) in
/-- The 1- and 2-morphisms of `W` as a 2-fold space are `W`. -/
def cellsTwofold : (twofold W).cells 1 ⟶ W where
  app a :=
    { app := fun b => 𝟙 ((W.obj a).obj b)
      naturality := fun b c f => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact (congrArg (fun t => t.app b ≫ (W.obj a).map f) (W.map_id _)).trans
          (Category.id_comp _) }
  naturality a c f := NatTrans.ext (funext fun b => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (congrArg ((W.map f).app b ≫ ·) ((W.obj c).map_id _)).trans (Category.comp_id _))

/-- A map of bisimplicial spaces as a map of 2-fold spaces. -/
def twofoldMap (F : W ⟶ W') : twofold W ⟶ twofold W' :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _ (Functor.uncurry.map F))

/-- The comparison of the homotopy 2-category of `W`, as a 2-fold Segal space, with the bicategory
of edges between marks. -/
noncomputable def twofoldComparison (h : IsMarked σ) :
    Pseudofunctor (HomotopyBicategory (twofold W) (isNFoldSegal_twofold h)) (MarkedBicat h) :=
  markedComparison (n := 0) (isNFoldSegal_twofold h) (cellsTwofold W) h

/-- The comparison is surjective on objects. -/
theorem surjective_obj_twofoldComparison (h : IsMarked σ) :
    Function.Surjective (twofoldComparison h).obj :=
  surjective_obj_markedComparison (n := 0) _ (fun _ _ => isWeakEquivalence_id _) h

/-- The comparison is an equivalence on each category of morphisms. -/
theorem isEquivalence_mapFunctor_twofoldComparison (h : IsMarked σ)
    (a b : HomotopyBicategory (twofold W) (isNFoldSegal_twofold h)) :
    ((twofoldComparison h).mapFunctor a b).IsEquivalence :=
  isEquivalence_mapFunctor_markedComparison (n := 0) _ (fun _ _ => isWeakEquivalence_id _) h a b

/-- **The pseudofunctor of a map of marked spaces is the official one.** Under the comparison it is
the pseudofunctor of the map of 2-fold Segal spaces. -/
theorem homotopyBicategoryMap_comp_twofoldComparison {h : IsMarked σ} {h' : IsMarked σ'}
    (F : MarkMap h h') :
    (homotopyBicategoryMap (n := 0) (twofoldMap F.space)).comp (twofoldComparison h') =
      (twofoldComparison h).comp F.pseudofunctor :=
  homotopyBicategoryMap_comp_markedComparison (n := 0) _ _ _ _ _ F <|
    NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm))

end Published2.Links.HigherCat
