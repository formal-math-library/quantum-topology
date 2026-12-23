import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CentralContexts
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.ContextCells
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Identified

/-!
# The contexts on one linear Gray category

Let a linear Gray category be a string of Witt equivalences over some symmetric multifusion
category.  It is one over every symmetric multifusion category that is identified with its centre.

## Main definitions

* `FurtherNotions.MugerFibre.identifiedFunctor`: these strings, as a functor of the identification.
-/

open CategoryTheory Opposite HigherFusion TensorCat
open FurtherProofs FurtherProofs.MultifusionClassification
open FurtherProofs.Cells (mapFun)

namespace FurtherNotions.MugerFibre

variable {k : Type 1} [Field k] {n : ℕ} {A : SymmetricMultifusion k}
  (X : ContextOver.{1, 1, 1, 1} k A.carrier n)

/-- The linear Gray category of a context over its centre. -/
def centreContext : ContextOver.{1, 1, 1, 1} k (centre X).carrier n := centralContext X

/-- The context that an identification with the centre makes of a linear Gray category. -/
def identified (B : Identified (centre X)) : Grothendieck (contexts k n) :=
  ⟨op B.source, (restrictContexts B.map.functor n).obj (centreContext X)⟩

/-- A morphism of identifications gives the identity functor. -/
def identifiedMap {A B : Identified (centre X)} (m : A ⟶ B) : identified X A ⟶ identified X B where
  base := m.map.op
  fiber :=
    have := m.isMonoidal
    eqToHom (Functor.congr_obj (restrictContexts_comp (k := k) m.map.functor A.map.functor n)
      (centreContext X)).symm ≫ (restrictContextsMap (k := k) m.iso n).app (centreContext X)

/-- The functor is the identity. -/
theorem functorOf_identifiedMap {A B : Identified (centre X)} (m : A ⟶ B) :
    functorOf (identifiedMap X m) = 𝟙 X.1.toGrayCat := by
  have := m.isMonoidal
  exact eq_of_heq (functor_eqToHom_comp (Functor.congr_obj
    (restrictContexts_comp (k := k) m.map.functor A.map.functor n) (centreContext X)).symm
      ((restrictContextsMap (k := k) m.iso n).app (centreContext X)))

/-- The cells are those of the isomorphism of identifications. -/
theorem cellOf_identifiedMap {A B : Identified (centre X)} (m : A ⟶ B) (i : Fin (n + 1))
    (e : B.source.carrier) : cellOf (identifiedMap X m) i e = Cells.cell
      ((m.iso.hom.app e : _ ⟶ (B.map.functor.obj e : X.1.toGrayCat.CentralEnd)).app i) := by
  have := m.isMonoidal
  refine (contextCell_eqToHom_comp (Functor.congr_obj
    (restrictContexts_comp (k := k) m.map.functor A.map.functor n) (centreContext X)).symm
      ((restrictContextsMap (k := k) m.iso n).app (centreContext X)) i e).trans ?_
  exact congrArg Cells.cell (changeIso_app m.iso (centreContext X).1 i e)

/-- The functor does not change cells. -/
theorem mapFun_identifiedMap {A B : Identified (centre X)} (m : A ⟶ B) (i : Fin (n + 1)) (c) :
    mapFun ((functorOf (identifiedMap X m)).fn i i) c = c :=
  (congrArg (fun F : X.1.toGrayCat ⟶ X.1.toGrayCat => mapFun (F.fn i i) c)
    (functorOf_identifiedMap X m)).trans (DFunLike.congr_fun
      (Cells.hom_ext fun _ => rfl : mapFun (LinearTwoFun.id _) = MonoidHom.id _) c)

/-- The contexts on a linear Gray category, as a functor. -/
def identifiedFunctor : Identified (centre X) ⥤ Grothendieck (contexts k n) where
  obj := identified X
  map := identifiedMap X
  map_id A := hom_ext rfl ((functorOf_identifiedMap X (𝟙 A)).trans
    (functorOf_id (identified X A)).symm)
    fun i e => (cellOf_identifiedMap X (𝟙 A) i e).trans
      (Eq.trans (Cells.cell_id _) (cellOf_id (identified X A) i e).symm)
  map_comp {A B C} m m' := hom_ext rfl
    ((functorOf_identifiedMap X (m ≫ m')).trans (((functorOf_comp _ _).trans
      (congrArg₂ (· ≫ ·) (functorOf_identifiedMap X m) (functorOf_identifiedMap X m'))).trans
        (Category.comp_id (𝟙 X.1.toGrayCat))).symm) fun i e => by
    refine (cellOf_identifiedMap X (m ≫ m') i e).trans (Eq.trans ?_
      (((cellOf_comp (identifiedMap X m) (identifiedMap X m') i e).trans
        (congrArg (· * _) (mapFun_identifiedMap X m' i _))).trans
          (congrArg₂ (· * ·) (cellOf_identifiedMap X m i _)
            (cellOf_identifiedMap X m' i e))).symm)
    exact Cells.cell_comp
      ((m.iso.hom.app (m'.map.functor.obj e) :
        _ ⟶ (B.map.functor.obj (m'.map.functor.obj e) : X.1.toGrayCat.CentralEnd)).app i)
      ((m'.iso.hom.app e : _ ⟶ (C.map.functor.obj e : X.1.toGrayCat.CentralEnd)).app i)

end FurtherNotions.MugerFibre
