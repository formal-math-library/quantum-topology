/-
Equivalences between products of module categories over a braided category.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.SwapProduct
import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct
import Canon.Lemmas.TensorCat.Picard.ModuleFunctorAssociator
import Canon.Lemmas.TensorCat.Picard.ModuleFunctorBasic
import Canon.Lemmas.TensorCat.Picard.ModuleFunctorInduced
import Canon.Lemmas.TensorCat.Picard.ModuleFunctors

/-!
# The product of module categories as a tensor product

The equivalences that make the relative product of module categories over a braided category a
tensor product are equivalences of module categories, not only of the bimodule categories that
the braiding gives.

* `FurtherTheory.ModuleProduct.exists_induced`: the product of two equivalences.
* `FurtherTheory.ModuleProduct.exists_associator`: the associativity equivalence.
* `FurtherTheory.ModuleProduct.exists_leftUnitor`, `exists_rightUnitor`: the unit laws.
* `FurtherTheory.ModuleProduct.productSelf M`: the product `M ⊠_C C = M`.
-/

noncomputable section

namespace FurtherTheory.ModuleProduct

open TensorCat TensorCat.SemisimpleModuleCat CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {M M' N N' K P P' Q X Y : SemisimpleModuleCat k C}

/-- The identity is a module equivalence. -/
theorem isEquivalence_id (M : SemisimpleModuleCat k C) :
    IsModuleFunctor (𝟙 M.toBimod) ∧ (𝟙 M.toBimod : M.toBimod ⟶ M.toBimod).toFunctor.IsEquivalence :=
  ⟨isModuleFunctor_id M, inferInstanceAs (𝟭 M.toBimod.carrier).IsEquivalence⟩

/-- Module equivalences compose. -/
theorem isEquivalence_comp {F : M.toBimod ⟶ N.toBimod} {G : N.toBimod ⟶ P.toBimod}
    (hF : IsModuleFunctor F ∧ F.toFunctor.IsEquivalence)
    (hG : IsModuleFunctor G ∧ G.toFunctor.IsEquivalence) :
    IsModuleFunctor (F ≫ G) ∧ (F ≫ G).toFunctor.IsEquivalence :=
  ⟨isModuleFunctor_comp hF.1 hG.1,
    @Functor.isEquivalence_trans _ _ _ _ _ _ F.toFunctor G.toFunctor hF.2 hG.2⟩

/-- Two module equivalences induce a module equivalence between products. -/
theorem exists_induced (c : Product M N P) (c' : Product M' N' P') {F : M.toBimod ⟶ M'.toBimod}
    {G : N.toBimod ⟶ N'.toBimod} (hF : IsModuleFunctor F ∧ F.toFunctor.IsEquivalence)
    (hG : IsModuleFunctor G ∧ G.toFunctor.IsEquivalence) :
    ∃ H : P.toBimod ⟶ P'.toBimod, (IsModuleFunctor H ∧ H.toFunctor.IsEquivalence) ∧
      c.1.IsInduced c'.1 F G H := by
  obtain ⟨H, h, hH⟩ := c.1.exists_isInduced_isEquivalence c'.1 F G hF.2 hG.2
  exact ⟨H, ⟨isModuleFunctor_of_isInduced c.2 c'.2 hF.1 hG.1 h, hH⟩, h⟩

/-- The associativity equivalence of products is a module equivalence. -/
theorem exists_associator (cP : Product M N P) (cX : Product P K X) (cQ : Product N K Q)
    (cY : Product M Q Y) :
    ∃ a : X.toBimod ⟶ Y.toBimod, (IsModuleFunctor a ∧ a.toFunctor.IsEquivalence) ∧
      FinBimodCat.Composite.IsAssociator cP.1 cX.1 cQ.1 cY.1 a := by
  obtain ⟨a, a', ha, ⟨η⟩, ⟨ε⟩⟩ :=
    FinBimodCat.Composite.exists_isAssociator cP.1 cX.1 cQ.1 cY.1
  exact ⟨a, ⟨isModuleFunctor_of_isAssociator cP.2 cX.2 cQ.2 cY.2 ha,
    Functor.IsEquivalence.mk' a'.toFunctor (FinBimodCat.toFunctorIso η).symm
      (FinBimodCat.toFunctorIso ε)⟩, ha⟩

section Unit

variable [IsSemisimple C.carrier]

/-- The product `C ⊠_C M = M` of module categories is the unit law of bimodule categories. -/
theorem isInduced_selfComposite (M : SemisimpleModuleCat k C) :
    (selfComposite M).IsInduced (FinBimodCat.Composite.leftUnit M.toBimod) (selfToRegular C)
      (𝟙 M.toBimod) (𝟙 M.toBimod) := by
  refine ⟨fun m n => Iso.refl _, ?_, fun (m : C.carrier) b (n : M.carrier) => ?_,
    fun a (m : C.carrier) (n : M.carrier) => ?_, fun (m : C.carrier) (n : M.carrier) c => ?_⟩
  · intro m m' n n' f g
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change ((β_ m b).inv ⊵ₗ n ≫ (αₗ m b n).hom) ≫ 𝟙 _ ≫ m ⊴ₗ 𝟙 (b ⊙ₗ n) =
      𝟙 _ ≫ (β_ m b).inv ⊵ₗ n ≫ (αₗ m b n).hom
    simp
  · change (αₗ a m n).hom ≫ 𝟙 _ ≫ a ⊴ₗ 𝟙 (m ⊙ₗ n) = 𝟙 _ ≫ 𝟙 (a ⊗ m) ⊵ₗ n ≫ (αₗ a m n).hom
    simp
  · have key : ∀ {A B : M.toBimod.carrier} (D : A ⟶ B) {p : B ⟶ B} {q : A ⟶ A} (_ : p = 𝟙 B)
        (_ : q = 𝟙 A), D ≫ 𝟙 B ≫ p = 𝟙 A ≫ q ≫ D := by
      rintro A B D p q rfl rfl
      simp
    exact key _ (MonoidalLeftAction.actionHomRight_id (C := C.carrier) c (m ⊙ₗ n))
      (MonoidalLeftAction.actionHomRight_id (C := C.carrier) m (c ⊙ₗ n))

/-- The product `M ⊠_C C = M` of module categories, through `(m, x) ↦ x ⊙ₗ m`. -/
def productSelf (M : SemisimpleModuleCat k C) : Product M (self C) M :=
  ⟨@swapComposite k _ C (reverseBraiding C.carrier) (self C) M M
      (@selfComposite k _ C (reverseBraiding C.carrier) _ M),
    @isModuleComposite_swapComposite k _ C (reverseBraiding C.carrier) (self C) M M _
      (@isModuleComposite_selfComposite k _ C (reverseBraiding C.carrier) _ M)⟩

/-- The product `M ⊠_C C = M` of module categories is the unit law of bimodule categories. -/
theorem isInduced_productSelf (M : SemisimpleModuleCat k C) :
    (productSelf M).1.IsInduced (FinBimodCat.Composite.rightUnit M.toBimod) (𝟙 M.toBimod)
      (selfToRegular C) (𝟙 M.toBimod) := by
  refine ⟨fun m n => Iso.refl _, ?_, fun (m : M.carrier) b (n : C.carrier) => ?_,
    fun a (m : M.carrier) (n : C.carrier) => ?_, fun (m : M.carrier) (n : C.carrier) c => ?_⟩
  · intro m m' n n' f g
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change ((αₗ n b m).inv ≫ (β_ b n).inv ⊵ₗ m) ≫ 𝟙 _ ≫ 𝟙 (b ⊗ n) ⊵ₗ m =
      𝟙 _ ≫ n ⊴ₗ 𝟙 (b ⊙ₗ m) ≫ (αₗ n b m).inv ≫ (β_ b n).inv ⊵ₗ m
    simp
  · change (((αₗ n a m).inv ≫ (β_ a n).inv ⊵ₗ m) ≫ (αₗ a n m).hom) ≫ 𝟙 _ ≫ a ⊴ₗ 𝟙 (n ⊙ₗ m) =
      𝟙 _ ≫ n ⊴ₗ 𝟙 (a ⊙ₗ m) ≫ (αₗ n a m).inv ≫ (β_ a n).inv ⊵ₗ m ≫ (αₗ a n m).hom
    simp
  · change (αₗ c n m).hom ≫ 𝟙 _ ≫ c ⊴ₗ 𝟙 (n ⊙ₗ m) =
      𝟙 _ ≫ (β_ n c).inv ⊵ₗ m ≫ (β_ n c).hom ⊵ₗ m ≫ (αₗ c n m).hom
    simp

/-- A product `C ⊠_C M` is `M`, by the module equivalence that the left action of `C`
induces. -/
theorem exists_leftUnitor (c : Product (self C) M P) :
    ∃ H : P.toBimod ⟶ M.toBimod, (IsModuleFunctor H ∧ H.toFunctor.IsEquivalence) ∧
      c.1.IsInduced (FinBimodCat.Composite.leftUnit M.toBimod) (selfToRegular C) (𝟙 M.toBimod)
        H := by
  obtain ⟨H, hH, h⟩ := exists_induced c ⟨selfComposite M, isModuleComposite_selfComposite M⟩
    (isEquivalence_id _) (isEquivalence_id _)
  exact ⟨H, hH, IsInducedFunctor.of_iso (Bicategory.rightUnitor H)
    (IsInducedFunctor.congr (FinBimodCat.Composite.leftUnit M.toBimod).isBimoduleBalanced
      (Bicategory.leftUnitor (selfToRegular C)) (Bicategory.leftUnitor (𝟙 M.toBimod))
      (IsInducedFunctor.comp h (isInduced_selfComposite M)))⟩

/-- A product `M ⊠_C C` is `M`, by the module equivalence that the right action `m ⊙ᵣ x = x ⊙ₗ m`
of `C` induces. -/
theorem exists_rightUnitor (c : Product M (self C) P) :
    ∃ H : P.toBimod ⟶ M.toBimod, (IsModuleFunctor H ∧ H.toFunctor.IsEquivalence) ∧
      c.1.IsInduced (FinBimodCat.Composite.rightUnit M.toBimod) (𝟙 M.toBimod) (selfToRegular C)
        H := by
  obtain ⟨H, hH, h⟩ := exists_induced c (productSelf M) (isEquivalence_id _) (isEquivalence_id _)
  exact ⟨H, hH, IsInducedFunctor.of_iso (Bicategory.rightUnitor H)
    (IsInducedFunctor.congr (FinBimodCat.Composite.rightUnit M.toBimod).isBimoduleBalanced
      (Bicategory.leftUnitor (𝟙 M.toBimod)) (Bicategory.leftUnitor (selfToRegular C))
      (IsInducedFunctor.comp h (isInduced_productSelf M)))⟩

end Unit

end FurtherTheory.ModuleProduct

end
