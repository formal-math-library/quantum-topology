/-
Existence of products of small multifusion categories and of small semisimple bimodule categories.
-/
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.ProductBifunctor
import Canon.Lemmas.TensorCat.Dual.DenseBimoduleFunctor
import Canon.Lemmas.TensorCat.Dual.ProductAction
import Canon.Lemmas.TensorCat.Dual.ProductMonoidal
import Canon.Lemmas.TensorCat.KongZheng.ProductCentre.Diagonal
import Canon.TensorCat.TC.Product

/-!
# Existence of products of multifusion categories and of their bimodule categories

Over an algebraically closed field the lists of pairs of objects of two semisimple categories form
their Deligne tensor product. They inherit tensor products and actions from the factors.

* `FurtherTheorems.CentreMonoidality.exists_product`: two finite tensor categories that are
  multifusion have a product.
* `FurtherTheorems.CentreMonoidality.exists_externalProduct`: two semisimple bimodule categories over
  multifusion categories have a product.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace FurtherTheorems.CentreMonoidality

variable {k : Type w} [Field k]

/-- A functor of two variables that is right exact and linear in each variable is bilinear on
morphisms. -/
theorem isBilinearCurried_of_isRightExactBilinear {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] {E : Type u}
    [Category.{v} E] [Preadditive E] [Linear k E] {B : C ⥤ D ⥤ E} (h : IsRightExactBilinear k B) :
    IsBilinearCurried k B where
  add_left _ _ y := have := (h.2 y).1; (B.flip.obj y).map_add
  smul_left a f y := have := (h.2 y).2.1; (B.flip.obj y).map_smul a f
  add_right x _ _ _ _ := have := (h.1 x).1; (B.obj x).map_add
  smul_right x _ _ a g := have := (h.1 x).2.1; (B.obj x).map_smul a g

variable [IsAlgClosed k]

/-- Two multifusion categories have a product, which is a multifusion category. -/
theorem exists_product (C D : FinTensorCat.{w, v, u} k) [IsMultifusion k C.carrier]
    [IsMultifusion k D.carrier] :
    ∃ E : FinTensorCat.{w, v, u} k, Nonempty (FinTensorCat.Product C D E) := by
  let P := DeligneSum k C.carrier D.carrier
  let T := DeligneSum.box k C.carrier D.carrier
  have hT : IsDeligneProduct k T := DeligneSum.isDeligneProduct_box k _ _
  have : IsSemisimple C.carrier := IsMultifusion.toIsSemisimple (k := k)
  have : IsSemisimple D.carrier := IsMultifusion.toIsSemisimple (k := k)
  obtain ⟨_, _⟩ := isLocallyFinite_and_isSemisimple hT
  have hP : ∃ a : Abelian P, a.toPreadditive = _ := IsLocallyFinite.abelian (k := k)
  have := isBilinearCurried_of_isRightExactBilinear C.tensor_bilinear
  have := isBilinearCurried_of_isRightExactBilinear D.tensor_bilinear
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_productBifunctor hT hT hT (curriedTensor C.carrier)
    (curriedTensor D.carrier)
  have := IsLocallyFinite.hasFiniteBiproducts k C.carrier
  have := IsLocallyFinite.hasFiniteBiproducts k D.carrier
  let t : DenseTensorData T :=
    { tens := G
      μ := fun x y => (e.app x).app y
      μ_natural_left := fun f y => congrArg (fun t => t.app y) (e.hom.naturality f)
      μ_natural_right := fun x _ _ g => (e.hom.app x).naturality g }
  let d := t.denseMonoidalData (isRexDense_of_isDeligneProduct hT) hP hG
  let _ : MonoidalCategory P := d.monoidalCategory
  let _ : T.Monoidal := d.monoidal
  have := hT.isMultifusion
  exact ⟨{  carrier := P
            isFiniteAbelian := inferInstance
            tensor_bilinear := hG
            rigid := IsMultitensor.rigid (k := k) }, ⟨{ functor := T
                                                        isDeligneTensorProduct :=
                                                          hT.isDeligneTensorProduct }⟩⟩

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory

section Bimodule

variable {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k} (M : FinBimodCat k A₁ B₁)
  (N : FinBimodCat k A₂ B₂) [IsSemisimple M.carrier] [IsSemisimple N.carrier]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [IsLocallyFinite k P]
  [IsSemisimple P] {T : M.carrier × N.carrier ⥤ P}

omit [IsAlgClosed k] in
/-- The left actions on the factors give a functor of `A` and `P`, right exact and linear in each
variable, for Deligne products `A` of `A₁`, `A₂` and `P` of `M`, `N`. -/
theorem exists_denseLeftActionFunctor [IsSemisimple A₁.carrier] [IsSemisimple A₂.carrier]
    [IsSemisimple A.carrier] {S : A₁.carrier × A₂.carrier ⥤ A.carrier}
    (hS : IsDeligneProduct k S) (hT : IsDeligneProduct k T) :
    ∃ t : DenseLeftActionFunctor S T, IsRightExactBilinear k t.act := by
  have := isBilinearCurried_of_isRightExactBilinear M.leftAction_bilinear
  have := isBilinearCurried_of_isRightExactBilinear N.leftAction_bilinear
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_productBifunctor hS hT hT
    (MonoidalLeftAction.curriedAction A₁.carrier M.carrier)
    (MonoidalLeftAction.curriedAction A₂.carrier N.carrier)
  exact ⟨{  act := G
            φ := fun x y => (e.app x).app y
            φ_natural_left := fun f y => congrArg (fun t => t.app y) (e.hom.naturality f)
            φ_natural_right := fun x _ _ g => (e.hom.app x).naturality g }, hG⟩

omit [IsAlgClosed k] in
/-- The right actions on the factors give a functor of `B` and `P`, right exact and linear in each
variable, for Deligne products `B` of `B₁`, `B₂` and `P` of `M`, `N`. -/
theorem exists_denseRightActionFunctor [IsSemisimple B₁.carrier] [IsSemisimple B₂.carrier]
    [IsSemisimple B.carrier] {S : B₁.carrier × B₂.carrier ⥤ B.carrier}
    (hS : IsDeligneProduct k S) (hT : IsDeligneProduct k T) :
    ∃ t : DenseRightActionFunctor S T, IsRightExactBilinear k t.act := by
  have := isBilinearCurried_of_isRightExactBilinear M.rightAction_bilinear
  have := isBilinearCurried_of_isRightExactBilinear N.rightAction_bilinear
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_productBifunctor hS hT hT
    (MonoidalRightAction.curriedAction B₁.carrier M.carrier)
    (MonoidalRightAction.curriedAction B₂.carrier N.carrier)
  exact ⟨{  act := G
            φ := fun y x => (e.app x).app y
            φ_natural_left := fun g x => (e.hom.app x).naturality g
            φ_natural_right := fun y _ _ f => congrArg (fun t => t.app y) (e.hom.naturality f) },
    hG⟩

/-- Two semisimple bimodule categories over multifusion categories have a product. -/
theorem exists_externalProduct [IsMultifusion k A₁.carrier] [IsMultifusion k A₂.carrier]
    [IsMultifusion k B₁.carrier] [IsMultifusion k B₂.carrier]
    (TA : FinTensorCat.Product A₁ A₂ A) (TB : FinTensorCat.Product B₁ B₂ B) :
    ∃ P : FinBimodCat k A B, Nonempty (FinBimodCat.ExternalProduct M N TA TB P) := by
  have : IsSemisimple A₁.carrier := IsMultifusion.toIsSemisimple (k := k)
  have : IsSemisimple A₂.carrier := IsMultifusion.toIsSemisimple (k := k)
  have : IsSemisimple B₁.carrier := IsMultifusion.toIsSemisimple (k := k)
  have : IsSemisimple B₂.carrier := IsMultifusion.toIsSemisimple (k := k)
  have hA := isDeligneProduct_of_isDeligneTensorProduct TA.isDeligneTensorProduct
  have hB := isDeligneProduct_of_isDeligneTensorProduct TB.isDeligneTensorProduct
  obtain ⟨-, _⟩ := isLocallyFinite_and_isSemisimple hA
  obtain ⟨-, _⟩ := isLocallyFinite_and_isSemisimple hB
  let P := DeligneSum k M.carrier N.carrier
  let T : M.carrier ⥤ N.carrier ⥤ P := Functor.curry.obj (DeligneSum.box k M.carrier N.carrier)
  have hT : IsDeligneProduct k (Functor.uncurry.obj T) := by
    rw [Functor.uncurry_obj_curry_obj]
    exact DeligneSum.isDeligneProduct_box k _ _
  obtain ⟨_, _⟩ := isLocallyFinite_and_isSemisimple hT
  have hP : ∃ a : Abelian P, a.toPreadditive = _ := IsLocallyFinite.abelian (k := k)
  obtain ⟨tL, htL⟩ := exists_denseLeftActionFunctor M N hA hT
  obtain ⟨tR, htR⟩ := exists_denseRightActionFunctor M N hB hT
  have := IsLocallyFinite.hasFiniteBiproducts k A₁.carrier
  have := IsLocallyFinite.hasFiniteBiproducts k A₂.carrier
  have := IsLocallyFinite.hasFiniteBiproducts k B₁.carrier
  have := IsLocallyFinite.hasFiniteBiproducts k B₂.carrier
  have := IsLocallyFinite.hasFiniteBiproducts k M.carrier
  have := IsLocallyFinite.hasFiniteBiproducts k N.carrier
  have hU₁ := isRexDense_of_isDeligneProduct hA
  have hU₂ := isRexDense_of_isDeligneProduct hB
  have hV := isRexDense_of_isDeligneProduct hT
  let dL := tL.denseLeftActionData hU₁ hV hP A.tensor_bilinear htL
  let dR := tR.denseRightActionData hU₂ hV hP B.tensor_bilinear htR
  let _ : MonoidalLeftAction A.carrier P := dL.monoidalLeftAction
  let _ : MonoidalRightAction B.carrier P := dR.monoidalRightAction
  let dB : DenseBimoduleData TA.functor TB.functor (Functor.uncurry.obj T) :=
    tL.denseBimoduleData tR hU₁ hU₂ hV hP A.tensor_bilinear B.tensor_bilinear htL htR
  let _ : BimoduleCategory A.carrier B.carrier P := dB.bimoduleCategory
  refine ⟨{ carrier := P
            isFiniteAbelian := isFiniteAbelian_of_isDeligneProduct hT
            leftAction_bilinear := htL
            rightAction_bilinear := htR }, ⟨?_⟩⟩
  exact
    { functor := T
      isDeligneTensorProduct := (DeligneSum.isDeligneProduct_box k _ _).isDeligneTensorProduct
      leftIso := fun a₁ a₂ m n => (tL.φ (a₁, a₂) (m, n)).symm
      rightIso := fun m n b₁ b₂ => (tR.φ (m, n) (b₁, b₂)).symm
      leftIso_naturality := fun f₁ f₂ g h =>
        (Category.assoc _ _ _).symm.trans (tL.φ_inv_naturality (Prod.mkHom f₁ f₂) (Prod.mkHom g h))
      rightIso_naturality := fun g h f₁ f₂ =>
        (Category.assoc _ _ _).symm.trans (tR.φ_inv_naturality (Prod.mkHom g h) (Prod.mkHom f₁ f₂))
      leftIso_associativity := fun a₁ a₁' a₂ a₂' m n =>
        (Category.assoc _ _ _).symm.trans
          (dL.actionAssocIso_inv_app_comp (a₁, a₂) (a₁', a₂') (m, n))
      leftIso_unitality := fun m n => dL.actionUnitIso_inv_app_comp (m, n)
      rightIso_associativity := fun m n b₁ b₁' b₂ b₂' =>
        (Category.assoc _ _ _).symm.trans
          (dR.actionAssocIso_inv_app_comp (m, n) (b₁, b₂) (b₁', b₂'))
      rightIso_unitality := fun m n => dR.actionUnitIso_inv_app_comp (m, n)
      middle := fun a₁ a₂ m n b₁ b₂ =>
        (Category.assoc _ _ _).symm.trans (dB.middle_inv_app (a₁, a₂) (m, n) (b₁, b₂)) }

end Bimodule

end FurtherTheorems.CentreMonoidality
