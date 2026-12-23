import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.Monadicity.Comonadic
import Canon.Lemmas.InfinityCat.Monadicity.ForgetModulesConservative
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Monads

/-!
# Comonads of adjunctions and on the nerve of a category

An adjunction `F ⊣ G` gives a comonad with endofunctor the composite of `G` and `F`, and the
source of `F` maps to its comodules over `F`.  Conversely the comodules over a comonad have a
forgetful functor that is conservative and left adjoint to the cofree comodules.  On the nerve of a
category the comonads are the ordinary comonads, and comodules are coalgebras.

## Main results

* `InfinityCat.OrdinaryMonads.exists_comonad_of_adjunction`
* `InfinityCat.OrdinaryMonads.exists_cofree`
* `InfinityCat.OrdinaryMonads.exists_comonad_of_ordinary`
* `InfinityCat.OrdinaryMonads.exists_ordinaryComonad`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat.OrdinaryMonads

section Adjunctions

/-- Reversing a map twice gives the map back. -/
theorem inv_comp_doubleOp_comp_hom {X Y : SSet.{u}} (f : X ⟶ Y) :
    (opFunctorCompOpFunctorIso.app X).inv ≫ opFunctor.map (opFunctor.map f) ≫
      (opFunctorCompOpFunctorIso.app Y).hom = f := by
  rw [map_map_doubleOp, Iso.inv_hom_id_assoc]

/-- A monad on the opposite of `D` gives a comonad on `D`, with the opposite of its endofunctor
and of every map to its modules. -/
theorem exists_comonad_of_monad {X D : SSet.{u}} {T : (monads D.op) _⦋0⦌} {E : D ⟶ D}
    (hE : monadEndofunctor D.op T = opFunctor.map E) {K : X.op ⟶ monadModules D.op T} {F : X ⟶ D}
    (hF : K ≫ monadModulesForget D.op T = opFunctor.map F) :
    ∃ (T' : (comonads D) _⦋0⦌) (K' : X ⟶ comonadComodules D T'),
      comonadEndofunctor D T' = E ∧ K' ≫ comonadComodulesForget D T' = F := by
  refine ⟨opObjEquiv.symm T, (opFunctorCompOpFunctorIso.app X).inv ≫ opFunctor.map K, ?_, ?_⟩
  · refine Eq.trans ?_ (inv_comp_doubleOp_comp_hom E)
    exact congrArg (fun f => (opFunctorCompOpFunctorIso.app D).inv ≫ opFunctor.map f ≫
      (opFunctorCompOpFunctorIso.app D).hom) hE
  · refine Eq.trans ?_ (inv_comp_doubleOp_comp_hom F)
    rw [← hF, opFunctor.map_comp, Category.assoc, Category.assoc]
    rfl

variable {C D : SSet.QCat.{u}}

/-- An adjunction `F ⊣ G` gives a comonad with endofunctor the composite of `G` and `F`, over which
the source of `F` maps to the comodules. -/
theorem exists_comonad_of_adjunction {F : C ⟶ D} {G : D ⟶ C} (a : InfinityCat.Adjunction F G) :
    ∃ (T : (comonads D.obj) _⦋0⦌) (K : C.obj ⟶ comonadComodules D.obj T),
      comonadEndofunctor D.obj T = G.hom ≫ F.hom ∧
        K ≫ comonadComodulesForget D.obj T = F.hom :=
  exists_comonad_of_monad (a.op.monadEndofunctor_monad.trans (opFunctor.map_comp _ _).symm)
    a.op.comparison_forget

/-- The comodules over a comonad on a quasicategory form a quasicategory. -/
theorem quasicategory_comonadComodules (T : (comonads D.obj) _⦋0⦌) :
    Quasicategory (comonadComodules D.obj T) :=
  have : Quasicategory D.obj.op := (qcatOp D).property
  have := quasicategory_monadModules (X := D.obj.op) (opObjEquiv T)
  SSet.JoyalHorn.quasicategory_op

/-- Every object has a cofree comodule over a comonad: the forgetful functor has a right adjoint,
and the composite with it is the endofunctor of the comonad. -/
theorem exists_cofree (T : (comonads D.obj) _⦋0⦌) :
    ∃ cofree : D ⟶ ⟨comonadComodules D.obj T, quasicategory_comonadComodules T⟩,
      Nonempty (InfinityCat.Adjunction
        (ObjectProperty.homMk (comonadComodulesForget D.obj T) : _ ⟶ D) cofree) ∧
      AreNaturallyEquivalent (cofree.hom ≫ comonadComodulesForget D.obj T)
        (comonadEndofunctor D.obj T) := by
  have hD : Quasicategory D.obj.op := (qcatOp D).property
  have hD' := (qcatOp D).property
  obtain ⟨free, ⟨a⟩, h⟩ := Monadicity.exists_freeAdjunction (C := qcatOp D) (T := opObjEquiv T)
    (quasicategory_monadModules (X := D.obj.op) (opObjEquiv T))
    (Monadicity.exists_freeModule (C := D.obj.op) (opObjEquiv T))
  let i := opFunctorCompOpFunctorIso.app D.obj
  obtain ⟨b⟩ := a.op.nonempty_comp (InfinityCat.Adjunction.ofIso
    (ObjectProperty.homMk i.hom : qcatOp (qcatOp D) ⟶ D)
    (ObjectProperty.homMk i.inv : D ⟶ qcatOp (qcatOp D))
    i.hom_inv_id i.inv_hom_id)
  refine ⟨(ObjectProperty.homMk i.inv : D ⟶ qcatOp (qcatOp D)) ≫ qcatOpMap free, ⟨b⟩, ?_⟩
  have h' := (h.symm.op.comp_left i.inv).comp_right i.hom
  rw [opFunctor.map_comp] at h'
  exact h'

/-- A morphism of comodules is invertible as soon as the morphism of objects is. -/
theorem isConservative_comonadComodulesForget (T : (comonads D.obj) _⦋0⦌) :
    IsConservative (comonadComodulesForget D.obj T) := by
  have hD : Quasicategory D.obj.op := (qcatOp D).property
  have h := (Monadicity.isConservative_monadModulesForget D.obj.op (opObjEquiv T)).op
  exact Monadicity.isConservative_comp_inv h (opFunctorCompOpFunctorIso.app D.obj).symm

end Adjunctions

variable {C : Type (max u v)} [Category.{v} C]

/-- An ordinary comonad gives a comonad on the nerve, over which its coalgebras are comodules. -/
theorem exists_comonad_of_ordinary (W : CategoryTheory.Comonad C) :
    ∃ (T : (comonads (nerve C)) _⦋0⦌) (K : nerve W.Coalgebra ⟶ comonadComodules (nerve C) T),
      comonadEndofunctor (nerve C) T = nerveMap W.toFunctor ∧
        K ≫ comonadComodulesForget (nerve C) T = nerveMap W.forget := by
  obtain ⟨T, K, h₁, h₂⟩ := exists_comonad_of_adjunction (nerveQCatAdjunction W.adj)
  exact ⟨T, K, h₁, h₂⟩

/-- Coalgebras of a comonad as coalgebras of a transport of it. -/
def transportCoalgebra (W : CategoryTheory.Comonad C) {F : C ⥤ C} (i : W.toFunctor ≅ F) :
    W.Coalgebra ⥤ (W.transport i).Coalgebra where
  obj A :=
    { A := A.A
      a := A.a ≫ i.hom.app A.A
      counit := by
        have h := A.counit
        simpa [Comonad.transport] using h
      coassoc := by
        have h := A.coassoc
        have h' := i.hom.naturality (A.a ≫ i.hom.app A.A)
        simp only [Comonad.transport, NatTrans.comp_app, NatTrans.hcomp_app, Category.assoc,
          Iso.hom_inv_id_app_assoc]
        rw [← h', reassoc_of% h]
        simp }
  map f :=
    { f := f.f
      h := by
        have h := f.h
        have h' := i.hom.naturality f.f
        simp only [Comonad.transport, Category.assoc]
        rw [← h', reassoc_of% h] }

/-- Over a comonad on the nerve of a category there are cofree comodules, with the endofunctor of
the comonad as underlying functor up to isomorphism. -/
theorem exists_nerve_cofree (T : (comonads (nerve C)) _⦋0⦌) :
    ∃ (cofree : nerveQCat C ⟶ ⟨comonadComodules (nerve C) T,
        quasicategory_comonadComodules (D := nerveQCat C) T⟩) (F' F : C ⥤ C) (_ : F' ≅ F),
      cofree.hom ≫ comonadComodulesForget (nerve C) T = nerveMap F' ∧
        comonadEndofunctor (nerve C) T = nerveMap F ∧
          Nonempty (InfinityCat.Adjunction
            (ObjectProperty.homMk (comonadComodulesForget (nerve C) T) : _ ⟶ nerveQCat C)
            cofree) := by
  obtain ⟨cofree, a, h⟩ := exists_cofree (D := nerveQCat C) T
  obtain ⟨F', F, α, hF', hF⟩ := exists_iso_of_areNaturallyEquivalent h
  exact ⟨cofree, F', F, α, hF', hF, a⟩

/-- **Every comonad on the nerve of a category is an ordinary comonad**, whose coalgebras its
comodules are. -/
theorem exists_ordinaryComonad (T : (comonads (nerve C)) _⦋0⦌) :
    ∃ (W : CategoryTheory.Comonad C) (L : comonadComodules (nerve C) T ⟶ nerve W.Coalgebra),
      comonadEndofunctor (nerve C) T = nerveMap W.toFunctor ∧
        L ≫ nerveMap W.forget = comonadComodulesForget (nerve C) T := by
  obtain ⟨cofree, F', F, α, hF', hF, ⟨adj⟩⟩ := exists_nerve_cofree T
  let a := leftIndexAdjunction adj
  let i : a.toComonad.toFunctor ≅ F :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft nerveToHo
      (eqToIso ((mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hF'))) ≪≫
        eqToIso (nerveToHo_comp_indexFunctor_nerveMap F') ≪≫ α
  obtain ⟨L, -, hL⟩ :=
    exists_map_of_functor (C := C) (Comonad.comparison a ⋙ transportCoalgebra a.toComonad i)
  exact ⟨a.toComonad.transport i, L, hF, hL _ _ rfl⟩

end InfinityCat.OrdinaryMonads
