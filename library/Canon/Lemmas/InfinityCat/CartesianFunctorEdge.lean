import Canon.Lemmas.InfinityCat.CoCartesianFunctorEdge
import Canon.Lemmas.InfinityCat.MappingSpaces.OppositeHomSpace

/-!
# Pointwise Cartesian edges of functor categories

An edge of `Fun(L, X)` whose values at the vertices of `L` are Cartesian is Cartesian over
`Fun(L, S)`, Cartesian edges being the edges whose opposites are coCartesian: the opposite of a
simplicial set of maps is the simplicial set of maps between the opposites.

## Main results

* `InfinityCat.isCoCartesianEdge_op_ihom_map`: pointwise Cartesian edges are Cartesian.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- An edge of `Fun(L, X)` with Cartesian values at the vertices of `L` is Cartesian over
`Fun(L, S)`. -/
theorem isCoCartesianEdge_op_ihom_map [Quasicategory S] (hp : InnerFibration (opFunctor.map p))
    {L : SSet.{u}} (e : ((ihom L).obj X) _⦋1⦌)
    (he : ∀ l : L _⦋0⦌, IsCoCartesianEdge (opFunctor.map p)
      (opObjEquiv.symm (((ihom.ev L).app X).app _ (L.σ 0 l, e)))) :
    IsCoCartesianEdge (opFunctor.map ((ihom L).map p)) (opObjEquiv.symm e) := by
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  let θ := (expComparison opFunctor.{u} L).natTrans
  have w : θ.app X ≫ (ihom L.op).map (opFunctor.map p) =
      opFunctor.map ((ihom L).map p) ≫ θ.app S := (θ.naturality p).symm
  have hev : L.op ◁ θ.app X ≫ (ihom.ev L.op).app X.op =
      opTensor L ((ihom L).obj X) ≫ opFunctor.map ((ihom.ev L).app X) := by
    rw [← inv_prodComparison_opFunctor]
    exact expComparison_ev opFunctor L X
  have : IsIso (θ.app X) := inferInstance
  have : IsIso (θ.app S) := inferInstance
  clear_value θ
  have key : IsCoCartesianEdge ((ihom L.op).map (opFunctor.map p))
      ((θ.app X).app _ (opObjEquiv.symm e)) := by
    refine isCoCartesianEdge_ihom_map hp _ fun l => ?_
    obtain ⟨l, rfl⟩ := opObjEquiv.symm.surjective l
    refine cast (congrArg (IsCoCartesianEdge (opFunctor.map p)) ?_) (he l)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hev _)
      ((L.op.σ 0 (opObjEquiv.symm l), opObjEquiv.symm e) :
        (L.op ⊗ ((ihom L).obj X).op : SSet.{u}) _⦋1⦌)).symm
    have aux : ∀ (Y : SSet.{u}) (f : L ⊗ Y ⟶ X) (y : Y _⦋1⦌),
        opObjEquiv.symm (f.app _ (L.σ 0 l, y)) = (opTensor L Y ≫ opFunctor.map f).app _
          ((L.op.σ 0 (opObjEquiv.symm l), opObjEquiv.symm y) :
            (L.op ⊗ Y.op : SSet.{u}) _⦋1⦌) := fun Y f y => by
      refine congrArg (fun z => opObjEquiv.symm (f.app _ z)) (Prod.ext ?_ rfl)
      change L.σ 0 l = opObjEquiv (L.op.σ 0 (opObjEquiv.symm l))
      rw [op_σ]
      rfl
    exact aux _ _ e
  intro n σ₀ τ h h₁
  obtain ⟨σ, hσ, hσp⟩ := key n (σ₀ ≫ θ.app X) (τ ≫ θ.app S)
    (by rw [Category.assoc, w, ← Category.assoc, h, Category.assoc])
    (congrArg (fun z => (θ.app X).app _ z) h₁)
  refine ⟨σ ≫ inv (θ.app X), ?_, ?_⟩
  · rw [← Category.assoc, hσ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · rw [← cancel_mono (θ.app S), Category.assoc, Category.assoc, ← w, IsIso.inv_hom_id_assoc,
      hσp]

end InfinityCat
