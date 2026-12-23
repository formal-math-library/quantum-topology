/-
Two composable 1-morphisms have a composite in the Morita 3-category of finitely cocomplete
categories.
-/
import Canon.Lemmas.SharedLemmasB.BimoduleCells.Proofs.CompactComposite
import Canon.Lemmas.CategoryTheory.IndDiagram.RelativeProduct
import Canon.Lemmas.Checks.HigherFusion.Proofs.ExternalProductExists
import Canon.Lemmas.Export.Category.IndCompletionCompact
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.Proofs.CompactComposite
import Canon.Lemmas.PrTensor.BimoduleCompositeExistence

/-!
# Existence of composites in `Alg₁(Cat_k)`

The composite of two bimodule categories is presented by a universal property. Composites exist: the
compact objects of a composite of the ind-completions are one.

* `Checks.BimodCatC.toCompactInd`: a bimodule category as the compact objects of its ind-completion.
* `HigherFusion.BimodCatC.exists_composite`: any two composable bimodule categories have a
  composite.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory HigherFusion SharedLemmasB
open CategoryTheory.IndDiagram SharedLemmasB.IndCompletions TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] Cardinal.fact_isRegular_aleph0 leftAction rightAction

/-- Idempotents split in a category with finite colimits. -/
theorem CategoryTheory.Idempotents.isIdempotentComplete_of_hasFiniteColimits (X : Type*)
    [Category* X] [HasFiniteColimits X] : IsIdempotentComplete X := by
  rw [← isIdempotentComplete_iff_opposite,
    isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
  intro X p _
  infer_instance

namespace Checks.BimodCatC

variable {k : Type u} [Field k] {A B : TensorCatC k}

/-- A bimodule category among the compact objects of its ind-completion. -/
noncomputable def toCompactInd (M : BimodCatC k A B) : M ⟶ compactPart (isCompactBimod_ind M) where
  toFunctor := toCompactPart (isCompactBimod_ind M) (G := indEmbed M)
    fun m => isIndCompletion_embed.isFinitelyPresentable_obj m
  leftLinear := leftLinearOfLineator _
    (fun b m => ObjectProperty.isoMk _ (embedLeftLinear.iso b m))
    (fun f m => ObjectProperty.hom_ext _ (embedLeftLinear.naturality_left f m))
    (fun b _ _ f => ObjectProperty.hom_ext _ (embedLeftLinear.naturality_right b f))
    (fun b b' m => ObjectProperty.hom_ext _ (embedLeftLinear.associativity b b' m))
    (fun m => ObjectProperty.hom_ext _ (embedLeftLinear.unitality m))
  rightLinear := rightLinearOfLineator _
    (fun m a => ObjectProperty.isoMk _ (embedRightLinear.iso m a))
    (fun m _ _ f => ObjectProperty.hom_ext _ (embedRightLinear.naturality_right m f))
    (fun f a => ObjectProperty.hom_ext _ (embedRightLinear.naturality_left f a))
    (fun m a a' => ObjectProperty.hom_ext _ (embedRightLinear.associativity m a a'))
    (fun m => ObjectProperty.hom_ext _ (embedRightLinear.unitality m))
  isRightExactLinear := by
    have := isLocallyFinitelyPresentable (M := M.carrier)
    let ι : (compactPart (isCompactBimod_ind M)).carrier ⥤ M.ind.carrier := compactι M.ind.carrier
    have : ι.Full := inferInstanceAs (compactι M.ind.carrier).Full
    have : ι.Faithful := inferInstanceAs (compactι M.ind.carrier).Faithful
    have : ι.Additive := inferInstanceAs (compactι M.ind.carrier).Additive
    have : ι.Linear k := inferInstanceAs ((compactι M.ind.carrier).Linear k)
    have h : IsRightExactLinear k (toCompactPart (isCompactBimod_ind M) (G := indEmbed M)
        (fun m => isIndCompletion_embed.isFinitelyPresentable_obj m) ⋙ ι) :=
      isRightExactLinear_embed k M.carrier
    exact isRightExactLinear_of_comp ι h
  middle b m a := ObjectProperty.hom_ext _ (IndDiagram.hom_ext fun _ => congrArg Point.mk
    (show (BimoduleCategory.middleAssocIso b m a).hom ≫ 𝟙 _ ≫ b ⊴ₗ 𝟙 (m ⊙ᵣ a) =
      𝟙 _ ≫ 𝟙 (b ⊙ₗ m) ⊵ᵣ a ≫ (BimoduleCategory.middleAssocIso b m a).hom by simp))

/-- The objects of a bimodule category are the compact objects of its ind-completion. -/
theorem exists_iso_toCompactInd (M : BimodCatC k A B)
    (X : (compactPart (isCompactBimod_ind M)).carrier) :
    ∃ m, Nonempty ((toCompactInd M).toFunctor.obj m ≅ X) := by
  have := Idempotents.isIdempotentComplete_of_hasFiniteColimits M.carrier
  obtain ⟨m, ⟨i⟩⟩ := (Export.isFinitelyPresentable_iff_exists_iso_obj
    isIndCompletion_embed X.obj).1 X.property
  exact ⟨m, ⟨ObjectProperty.isoMk _ i.symm⟩⟩

end Checks.BimodCatC

namespace HigherFusion.BimodCatC

open Checks.BimodCatC

variable {k : Type u} [Field k] {A B C : TensorCatC k}

/-- A property of the objects of a composite that is closed under finite colimits and holds for the
products of enough objects holds for all objects. -/
theorem Composite.prop_of_closed {M : BimodCatC k A B} {N : BimodCatC k B C} {P : BimodCatC k A C}
    (c : Composite M N P) (S : ObjectProperty P.carrier) [S.IsClosedUnderIsomorphisms]
    (hS : ∀ (J : Type u) [SmallCategory J] [FinCategory J], S.IsClosedUnderColimitsOfShape J)
    {ι κ : Type*} {f : ι → N.carrier} {g : κ → M.carrier} (hf : ∀ n, ∃ i, Nonempty (f i ≅ n))
    (hg : ∀ m, ∃ j, Nonempty (g j ≅ m)) (h : ∀ i j, S ((c.functor.functor.obj (f i)).obj (g j)))
    (X : P.carrier) : S X :=
  prop_of_isRelativeDeligneKellyProduct c.isRelativeDeligneKellyProduct S
    (fun J _ _ =>
      have := hS (ULiftHom.{u} (ULift.{u} J))
      .of_equivalence (ULiftHomULiftCategory.equiv J).symm)
    (fun n m =>
      let ⟨i, ⟨e⟩⟩ := hf n
      let ⟨j, ⟨e'⟩⟩ := hg m
      S.prop_of_iso ((c.functor.functor.mapIso e).app _ ≪≫ (c.functor.functor.obj n).mapIso e')
        (h i j)) X

/-- **Any two composable 1-morphisms have a composite** in the Morita 3-category of finitely
cocomplete linear categories. -/
theorem exists_composite (M : BimodCatC k A B) (N : BimodCatC k B C) :
    ∃ P : BimodCatC k A C, Nonempty (Composite M N P) := by
  have hM := isCompactBimod_ind M
  have hN := isCompactBimod_ind N
  have := hM.1
  have := hN.1
  have := B.isTensor_ind.1
  have := fun b : B.ind.carrier => (N.ind.rightAction_bilinear.1 b).2.2
  have := fun m : N.ind.carrier => (N.ind.rightAction_bilinear.2 m).2.2
  have := fun b : B.ind.carrier => (M.ind.leftAction_bilinear.1 b).2.2
  have := fun n : M.ind.carrier => (M.ind.leftAction_bilinear.2 n).2.2
  have := fun b : B.ind.carrier => (B.ind.isPrTensor.isCocontinuousBilinear_curriedTensor.1 b).2.2
  have := fun b : B.ind.carrier => (B.ind.isPrTensor.isCocontinuousBilinear_curriedTensor.2 b).2.2
  obtain ⟨Q, _, _, _, V, hV, hL⟩ :=
    exists_universalBalanced k B.ind.carrier N.ind.carrier M.ind.carrier
  obtain ⟨_, _, _, hl, hr, T, hT⟩ :=
    PrTensor.BimodCatB.exists_composite_of_isRelativeDeligneKellyProduct (M := N.ind)
      (N := M.ind) hV
  have hT' := T.isRelativeDeligneKellyProduct.isCocontinuousBilinear
  have key : ∀ {W : BalancedFunctor k B.ind.carrier N.ind.carrier M.ind.carrier Q}
      (hW : PrTensor.IsCocontinuousBilinear k W.functor), W = V →
      ∀ (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
        [HasColimitsOfSize.{u, u} L], (PrTensor.postcompBalanced k L W hW).IsEquivalence := by
    rintro W hW rfl L _ _ _ _
    exact hL L
  have hQ := isCompactBimod_of_composite B.isTensor_ind hN hM T
  let c := compactBimodComposite C.isTensor_ind B.isTensor_ind A.isTensor_ind hN hM hQ T
  have hA := isRightExactLinear_compactEmbed A
  have hB := isRightExactLinear_compactEmbed B
  have hC := isRightExactLinear_compactEmbed C
  let F : BalancedFunctor k B.carrier (compactPart hN).carrier (compactPart hM).carrier
    (compactPart hQ).carrier := c.restrictFunctor hA hB hC
  let B₀ : BalancedFunctor k B.carrier N.carrier M.carrier (compactPart hQ).carrier :=
    PrTensorLemmas.restrictBalanced F (toCompactInd N) (toCompactInd M)
  have := hQ.1
  have := hV.isLocallyPresentable
  let K : (compactPart hQ).carrier ⥤ Q := compactι Q
  have hK : IsRightExactLinear k K :=
    ⟨inferInstanceAs (compactι Q).Additive, inferInstanceAs ((compactι Q).Linear k),
      inferInstanceAs (PreservesFiniteColimits (compactι Q))⟩
  have hK' : PrTensor.IsIndCompletion K := Checks.CompactFunctors.isIndCompletion_ι
  let e : (PrTensorLemmas.restrictBalancedAlong Q (isRightExactLinear_embed k N.carrier)
      (isRightExactLinear_embed k M.carrier) embedRightLinear embedLeftLinear).obj
        ⟨T.functor, hT'⟩ ≅ B₀.postcomp K hK :=
    BalancedFunctor.isoMk (NatIso.ofComponents (fun n => NatIso.ofComponents (fun m =>
        Iso.refl ((T.functor.functor.obj (embed.obj n)).obj (embed.obj m)))
          fun g => (Category.comp_id _).trans (Category.id_comp _).symm)
        fun f => by ext m; exact (Category.comp_id _).trans (Category.id_comp _).symm)
      fun n b m => (Category.comp_id _).trans (Eq.trans (by rfl) (Category.id_comp _).symm)
  have hB₀ := isRelativeDeligneKellyProduct_of_embed N.rightAction_bilinear hT' (key hT' hT) hK' hK
    e fun S _ hS h =>
      let S' : ObjectProperty (compactBimod C.isTensor_ind A.isTensor_ind _ hQ).carrier := S
      have : S'.IsClosedUnderIsomorphisms := inferInstanceAs S.IsClosedUnderIsomorphisms
      c.prop_of_closed S' hS (exists_iso_toCompactInd N) (exists_iso_toCompactInd M) h
  let l (m : (compactPart hM).carrier) : Functor.LeftLinear (F.functor.flip.obj m) C.carrier :=
    c.leftLinear_restrictFunctor hA hB hC m
  let r (n : (compactPart hN).carrier) : Functor.RightLinear (F.functor.obj n) A.carrier :=
    c.rightLinear_restrictFunctor hA hB hC n
  exact ⟨compactPart hQ, ⟨⟨B₀, hB₀,
    PrTensorLemmas.restrictBalanced_leftLinear F (toCompactInd N) (toCompactInd M),
    PrTensorLemmas.restrictBalanced_rightLinear F (toCompactInd N) (toCompactInd M),
    PrTensorLemmas.restrictBalanced_isBimoduleBalanced _ _ _
      (c.isBimoduleBalanced_restrictFunctor hA hB hC)⟩⟩⟩

end HigherFusion.BimodCatC
