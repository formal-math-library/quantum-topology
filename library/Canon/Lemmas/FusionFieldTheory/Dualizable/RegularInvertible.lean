/-
A bimodule category that is free of rank one on both sides is invertible.
-/
import Canon.Lemmas.CategoryTheory.DualEquivalence
import Canon.Lemmas.FusionFieldTheory.Dualizable.FreeZigzag
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.Lemmas.TensorCat.Dual.SemisimpleAdjoint
import Canon.Lemmas.TensorCat.InducedFunctorExistence
import Canon.Lemmas.TensorCat.OneSidedInverse

/-!
# Bimodule categories that are regular on both sides

A bimodule category whose composites with the regular module categories on either side are free
of rank one is itself free of rank one on each side, and on one object for both. Its dual is then an
inverse: the two internal Hom pairings induce equivalences with the identity bimodule categories.

* `FusionFieldTheory.Dualizable.exists_free_left_of_composite`,
  `FusionFieldTheory.Dualizable.exists_free_right_of_composite`: descent of freeness.
* `FusionFieldTheory.Dualizable.isEquivalence_actionLeft_of_free`: one object for both sides.
* `FusionFieldTheory.Dualizable.exists_inverse_of_free`: the inverse.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory MonoidalCategory Opposite TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k} {Z : FinBimodCat k A B}

/-- A bimodule category is free on the right when its composite with the regular module category
on the left is. -/
theorem exists_free_right_of_composite {Q : FinBimodCat k (FinTensorCat.vect k) B}
    (c : Composite (vectRegular A) Z Q) (q : Q.carrier)
    [(MonoidalRightAction.actionLeft B.carrier q).IsEquivalence] :
    ∃ z : Z.carrier, (MonoidalRightAction.actionLeft B.carrier z).IsEquivalence := by
  let o : (vectRegular A).carrier := 𝟙_ A.carrier
  have : (MonoidalRightAction.actionLeft A.carrier o).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (leftUnitorNatIso A.carrier).symm
      (Functor.isEquivalence_refl (C := A.carrier))
  let F := c.functor.functor.obj o
  have : F.IsEquivalence := isEquivalence_obj_of_free c.isRelativeDeligneProduct
    Z.isFiniteAbelian.abelian (vectRegular A).rightAction_bilinear Z.leftAction_bilinear o
  refine ⟨F.objPreimage q, ?_⟩
  have : (MonoidalRightAction.actionLeft B.carrier (F.obj (F.objPreimage q))).IsEquivalence :=
    Functor.isEquivalence_of_iso
      ((MonoidalRightAction.curriedAction B.carrier Q.carrier).flip.mapIso
        (F.objObjPreimageIso q).symm)
  have : (MonoidalRightAction.actionLeft B.carrier (F.objPreimage q) ⋙ F).IsEquivalence :=
    Functor.isEquivalence_of_iso (actionLeftImageIso F (F.objPreimage q))
  exact Functor.isEquivalence_of_comp_right _ F

/-- A bimodule category is free on the left when its composite with the regular module category
on the right is. -/
theorem exists_free_left_of_composite {Q : FinBimodCat k A (FinTensorCat.vect k)}
    (c : Composite Z (regularVect B) Q) (q : Q.carrier)
    [(MonoidalLeftAction.actionRight A.carrier q).IsEquivalence] :
    ∃ z : Z.carrier, (MonoidalLeftAction.actionRight A.carrier z).IsEquivalence := by
  let o : (regularVect B).carrier := 𝟙_ B.carrier
  have : (MonoidalLeftAction.actionRight B.carrier o).IsEquivalence :=
    FusionFieldTheory.isEquivalence_actionRight_regularVect B
  let F := c.functor.functor.flip.obj o
  have : F.IsEquivalence := isEquivalence_flip_obj_of_free c.isRelativeDeligneProduct
    Z.isFiniteAbelian.abelian Z.rightAction_bilinear (regularVect B).leftAction_bilinear o
  refine ⟨F.objPreimage q, ?_⟩
  have : (MonoidalLeftAction.actionRight A.carrier (F.obj (F.objPreimage q))).IsEquivalence :=
    Functor.isEquivalence_of_iso
      ((MonoidalLeftAction.curriedAction A.carrier Q.carrier).flip.mapIso
        (F.objObjPreimageIso q).symm)
  have : (MonoidalLeftAction.actionRight A.carrier (F.objPreimage q) ⋙ F).IsEquivalence :=
    Functor.isEquivalence_of_iso (actionRightImageIso F (F.objPreimage q))
  exact Functor.isEquivalence_of_comp_right _ F

attribute [local instance] FinTensorCat.rigidCategory

set_option backward.isDefEq.respectTransparency false in
/-- A generator on the left of a bimodule category that is free on the right is a generator on the
right. -/
theorem isEquivalence_actionLeft_of_free (g g' : Z.carrier)
    [(MonoidalRightAction.actionLeft B.carrier g).IsEquivalence]
    [(MonoidalLeftAction.actionRight A.carrier g').IsEquivalence] :
    (MonoidalRightAction.actionLeft B.carrier g').IsEquivalence := by
  let R := MonoidalRightAction.actionLeft B.carrier g
  let L := MonoidalLeftAction.actionRight A.carrier g'
  -- `g' = g ⊙ b` and `g = a ⊙ g'`
  let a := L.objPreimage g
  let b := R.objPreimage g'
  let i : g ⊙ᵣ b ≅ g' := R.objObjPreimageIso g'
  let j : a ⊙ₗ g' ≅ g := L.objObjPreimageIso g
  let p := R.objPreimage (a ⊙ₗ g)
  let r : g ⊙ᵣ p ≅ a ⊙ₗ g := R.objObjPreimageIso _
  let t : p ⊗ b ≅ 𝟙_ B.carrier := R.preimageIso
    (αᵣ g p b ≪≫ (MonoidalRightAction.actionRight Z.carrier b).mapIso r ≪≫
      BimoduleCategory.middleAssocIso a g b ≪≫
      (MonoidalLeftAction.actionLeft Z.carrier a).mapIso i ≪≫ j ≪≫ (ρᵣ g).symm)
  have hb : (tensorLeft b).IsEquivalence := isEquivalence_tensorLeft_of_iso k t
  have e : MonoidalRightAction.actionLeft B.carrier (g ⊙ᵣ b) ≅ tensorLeft b ⋙ R :=
    NatIso.ofComponents (fun c => (αᵣ g b c).symm) fun {c c'} f => by
      change (g ⊙ᵣ b) ⊴ᵣ f ≫ (αᵣ g b c').inv = (αᵣ g b c).inv ≫ g ⊴ᵣ (b ◁ f)
      simp
  have := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_iso
    ((MonoidalRightAction.curriedAction B.carrier Z.carrier).flip.mapIso i)

set_option backward.isDefEq.respectTransparency false in
/-- The dual of a bimodule category is free on the right on the duals of the left generators. -/
theorem isEquivalence_actionLeft_dualOp (g : Z.carrier)
    [(MonoidalLeftAction.actionRight A.carrier g).IsEquivalence] :
    (MonoidalRightAction.actionLeft A.carrier (D := Z.dualOp.carrier) (op g)).IsEquivalence := by
  have : (opLeftDual A.carrier).IsEquivalence :=
    (leftDualEquivalence A.carrier).isEquivalence_functor
  let F : A.carrier ⥤ Z.carrierᵒᵖ :=
    (opLeftDual A.carrier).rightOp ⋙ (MonoidalLeftAction.actionRight A.carrier g).op
  exact Functor.isEquivalence_of_iso (F := F) (NatIso.ofComponents (fun a => Iso.refl _)
    fun {a a'} f => (Category.comp_id _).trans (Category.id_comp _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- A bimodule category that is free of rank one on both sides on one object has its dual as an
inverse. -/
theorem exists_inverse_of_free (g : Z.carrier)
    [(MonoidalRightAction.actionLeft B.carrier g).IsEquivalence]
    [(MonoidalLeftAction.actionRight A.carrier g).IsEquivalence] :
    ∃ (N : FinBimodCat k B A) (Q : FinBimodCat k A A) (Q' : FinBimodCat k B B),
      Nonempty (Composite Z N Q) ∧ Nonempty (Composite N Z Q') ∧
        Nonempty (Bicategory.Equivalence Q (regular A)) ∧
        Nonempty (Bicategory.Equivalence Q' (regular B)) := by
  have : Z.HasExactInternalHom := ⟨Z.isRightExactBilinear_ihomFunctor_of_projective fun P m hP => by
    let F := MonoidalLeftAction.actionRight A.carrier g
    let a := F.objPreimage m
    let a' : A.carrier := aᘁ
    have : (tensorRight a').PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_adjunction (tensorRightAdjunction a' a'ᘁ)
    have : Projective (F.obj (P ⊗ a)) := (F.asEquivalence.map_projective_iff _).2
      ((tensorRightAdjunction a a').map_projective P hP)
    exact .of_iso (αₗ P a g ≪≫ (MonoidalLeftAction.actionLeft Z.carrier P).mapIso
      (F.objObjPreimageIso m)) this⟩
  let D := Z.dualOpDualPairing
  obtain ⟨Q, ⟨c⟩⟩ := exists_composite Z Z.dualOp
  obtain ⟨Q', ⟨c'⟩⟩ := exists_composite Z.dualOp Z
  let o : Z.dualOp.carrier := op g
  have : (MonoidalRightAction.actionLeft A.carrier o).IsEquivalence :=
    isEquivalence_actionLeft_dualOp g
  obtain ⟨H, e, he, -, -⟩ :=
    c.isRelativeDeligneProduct.exists_bimoduleFunctor_isBalancedComparison (R := D.hom)
      (regular A).isFiniteAbelian.abelian c.isBimoduleBalanced D.hom_isBimoduleBalanced
      (fun a => Q.leftAction_bilinear.1 a) (fun a => Q.rightAction_bilinear.1 a)
      (fun a => (regular A).leftAction_bilinear.1 a)
      (fun a => (regular A).rightAction_bilinear.1 a)
  obtain ⟨H', e', he', -, -⟩ :=
    c'.isRelativeDeligneProduct.exists_bimoduleFunctor_isBalancedComparison (R := D.cohom)
      (regular B).isFiniteAbelian.abelian c'.isBimoduleBalanced D.cohom_isBimoduleBalanced
      (fun a => Q'.leftAction_bilinear.1 a) (fun a => Q'.rightAction_bilinear.1 a)
      (fun a => (regular B).leftAction_bilinear.1 a)
      (fun a => (regular B).rightAction_bilinear.1 a)
  have hH : H.toFunctor.IsEquivalence := by
    let F := c.functor.functor.obj g
    have : F.IsEquivalence := isEquivalence_obj_of_free c.isRelativeDeligneProduct
      Z.dualOp.isFiniteAbelian.abelian Z.rightAction_bilinear Z.dualOp.leftAction_bilinear g
    have h : ((Composite.rightUnit Z.dualOp).functor.functor.obj (D.corep g)).IsEquivalence :=
      ‹(MonoidalRightAction.actionLeft A.carrier o).IsEquivalence›
    have : (D.hom.functor.obj g).IsEquivalence :=
      (D.homAdj' g).isEquivalence_right_of_isEquivalence_left
    have : (F ⋙ H.toFunctor).IsEquivalence := Functor.isEquivalence_of_iso
      (NatIso.ofComponents (fun n => e g n) fun f => he.2.1 g f).symm
    exact Functor.isEquivalence_of_comp_left F _
  have hH' : H'.toFunctor.IsEquivalence := by
    let F := c'.functor.functor.obj o
    have : F.IsEquivalence := isEquivalence_obj_of_free c'.isRelativeDeligneProduct
      Z.isFiniteAbelian.abelian Z.dualOp.rightAction_bilinear Z.leftAction_bilinear o
    have h : ((Composite.rightUnit Z).functor.functor.obj g).IsEquivalence :=
      ‹(MonoidalRightAction.actionLeft B.carrier g).IsEquivalence›
    have : (D.cohom.functor.obj o).IsEquivalence :=
      (D.cohomAdj' g).isEquivalence_left_of_isEquivalence_right
    have : (F ⋙ H'.toFunctor).IsEquivalence := Functor.isEquivalence_of_iso
      (NatIso.ofComponents (fun n => e' o n) fun f => he'.2.1 o f).symm
    exact Functor.isEquivalence_of_comp_left F _
  obtain ⟨K, ⟨η⟩, ⟨ε⟩⟩ := exists_inverse_of_isEquivalence H hH
  obtain ⟨K', ⟨η'⟩, ⟨ε'⟩⟩ := exists_inverse_of_isEquivalence H' hH'
  exact ⟨Z.dualOp, Q, Q', ⟨c⟩, ⟨c'⟩,
    ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε⟩,
    ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η'.symm ε'⟩⟩

end FusionFieldTheory.Dualizable
