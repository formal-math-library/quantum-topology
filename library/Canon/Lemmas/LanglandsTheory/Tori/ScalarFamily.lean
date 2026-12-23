import Canon.LanglandsStatement.HeckeActionOperad.ScalarPart
import Canon.Lemmas.InfinityCat.NerveSubcomplex
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft

/-!
# Points over the operations of scalars

The spaces over the operations of scalars are products with the algebras, so they are left
fibrations over operations and algebras, and they lie among the spaces of every family with these
scalars.

## Main results

* `LanglandsTheory.leftFibrations_scalarPairs`: the left fibration.
* `LanglandsTheory.mono_of_scalarPoints`: scalar points among others.
-/

universe u

open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k]

/-- The dg points over the scalar operations form a left fibration over operations and algebras. -/
theorem leftFibrations_scalarPairs :
    leftFibrations (lift
      (pullback.fst (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
        (toAnimated k) ≫ fst _ _)
      (pullback.snd (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
        (toAnimated k))) := by
  have key : ∀ {s : nerve (Operation (𝟭 FinPtd.{u + 1})) ⊗ animatedAlgebras k ⟶
        animatedAlgebras k}
      {t : nerve (Operation (𝟭 FinPtd.{u + 1})) ⊗ animatedAlgebras k ⟶ _},
      𝟙 _ ≫ snd _ _ = s → 𝟙 _ ≫ fst _ _ = t →
      leftFibrations (lift (pullback.fst s (toAnimated k) ≫ t)
        (pullback.snd s (toAnimated k))) := by
    rintro _ _ rfl rfl
    exact leftFibrations_lift_dgPoints (𝟙 _) (toAnimated k)
      (MorphismProperty.of_isIso (leftHornInclusions.{u + 1}.rlp) _)
  exact key (Category.id_comp _) (Category.id_comp _)

/-- An operation with a scalar output is known from the operation that it is. -/
theorem scalarOperation_whole_injective :
    Function.Injective (KeptOperation.toWhole scalarEmbedding.{u + 1}).obj := by
  rintro ⟨a, b, f, r⟩ ⟨a', b', f', r'⟩ e
  obtain rfl : a = a' := congrArg Operation.src e
  obtain rfl : b = b' := congrArg Operation.tgt e
  obtain rfl : f = f' := eq_of_heq (congr_arg_heq Operation.hom e)
  obtain rfl : r = r' :=
    (scalarEmbedding.strictMono _).injective (eq_of_heq (congr_arg_heq Operation.root e))
  rfl

/-- A map of kept scalar points that lies over the operations and the dg algebras is injective. -/
theorem mono_of_scalarPoints {W' : SSet.{u + 1}}
    {ω : W' ⟶ nerve (Operation HeckeActionOperad.toFinPtd.{u + 1})}
    {β : W' ⟶ DGAlgebra k}
    (α : pullback (nerveMap (KeptOperation.toKept scalarEmbedding.{u + 1}))
      (pullback.fst (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
        (toAnimated k) ≫ fst _ _) ⟶ W')
    (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole scalarEmbedding.{u + 1}))
    (hβ : α ≫ β = pullback.snd _ _ ≫ pullback.snd _ _) : Mono α := by
  rw [NatTrans.mono_iff_mono_app]
  refine fun d => (mono_iff_injective _).2 fun x y h => ?_
  have : (KeptOperation.toWhole scalarEmbedding.{u + 1}).Faithful := ⟨fun {_ _} _ _ e => e⟩
  have h₁ := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app hω d) z
  have h₂ := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app hβ d) z
  have hfst := nerveMap_app_injective _ scalarOperation_whole_injective d (((h₁ x).symm.trans
    (congrArg (ω.app d) h)).trans (h₁ y))
  have hdg := ((h₂ x).symm.trans (congrArg (β.app d) h)).trans (h₂ y)
  have c := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := nerveMap (KeptOperation.toKept scalarEmbedding.{u + 1}))
    (g := pullback.fst (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
      (toAnimated k) ≫ fst _ _)) d) z
  have c' := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
    (g := toAnimated k)) d) z
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) hfst ?_
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (Prod.ext ?_ ?_) hdg
  · exact ((c x).symm.trans (congrArg
      ((nerveMap (KeptOperation.toKept scalarEmbedding.{u + 1})).app d) hfst)).trans (c y)
  · exact ((c' _).trans (congrArg ((toAnimated k).app d) hdg)).trans (c' _).symm

/-- The scalar family is an inner fibration over pointed finite sets. -/
theorem innerFibration_scalarFamily_proj (k : Type u) [Field k] [CharZero k] :
    InnerFibration (scalarFamily.proj k) :=
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  innerFibration_proj_of_leftFibration _ _ leftFibrations_scalarPairs
    (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)

end LanglandsTheory

end
