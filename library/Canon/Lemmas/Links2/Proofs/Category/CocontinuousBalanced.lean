import Canon.CategoryTheory.Monoidal.Module.Presentable
import Canon.Other.Proofs.Category.CocontinuousLinear

/-!
# Cocontinuous balanced functors: the proofs' version and the official one

A balanced functor out of a right module category `M` and a left module category `N` over a tensor
category `A` is a functor of two variables, linear and cocontinuous in each, with a coherent natural
isomorphism `F (m ⊙ a) n ≅ F m (a ⊙ n)`. The proofs define a category of them for all linear
categories, the official version the objects and the condition on their morphisms for locally
presentable linear categories. For locally presentable linear categories the two agree.

## Main results

* `cocontinuousBalancedFunctorEquiv`: the balanced functors correspond one to one, with the same
  functor and the same balancing.
* `cocontinuousBalancedFunctorHomEquiv`: so do their morphisms, the balanced natural
  transformations; the correspondence respects identities and composition.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace Published2.Links.Category

variable {k : Type w} [CommRing k] {A : Pr.{w, v, u} k} [MonoidalCategory A]
  [Pr.IsTensorCategory k A] {M N E : Pr.{w, v, u} k} [MonoidalRightAction A M]
  [MonoidalLeftAction A N] [Pr.IsRightModuleCategory k A M] [Pr.IsLeftModuleCategory k A N]

/-- The two conditions on a functor of two variables, to be linear and cocontinuous in each, are
the same. -/
theorem isCocontinuousBilinear_iff (F : M ⥤ N ⥤ E) :
    Canon.IsCocontinuousBilinear k F ↔ Pr.IsBilinearCocontinuous k F :=
  ⟨fun h => ⟨fun X => ⟨(h.1 X).1, (h.1 X).2, (h.1 X).3⟩,
      fun Y => ⟨(h.2 Y).1, (h.2 Y).2, (h.2 Y).3⟩⟩,
    fun h => ⟨fun X => ⟨(h.1 X).1, (h.1 X).2.1, (h.1 X).2.2⟩,
      fun Y => ⟨(h.2 Y).1, (h.2 Y).2.1, (h.2 Y).2.2⟩⟩⟩

variable (k A M N E) in
/-- The cocontinuous balanced functors of the proofs, between locally presentable linear categories,
correspond one to one to the official balanced functors, with the same functor of two variables and
the same balancing isomorphisms. -/
def cocontinuousBalancedFunctorEquiv :
    Canon.CocontinuousBalancedFunctor k A M N E ≃ Pr.BalancedFunctor A M N E where
  toFun F :=
    { functor := F.obj.toFunctor
      isBilinearCocontinuous := (isCocontinuousBilinear_iff _).1 F.property
      balancing := F.obj.balance
      naturality_left := F.obj.balance_naturality_left
      naturality_mid := F.obj.balance_naturality_middle
      naturality_right := F.obj.balance_naturality_right
      balancing_assoc := F.obj.pentagon
      balancing_unit := F.obj.triangle }
  invFun F :=
    { obj :=
        { toFunctor := F.functor
          rightExactLinear_left := fun m =>
            have h := (F.isBilinearCocontinuous.1 m).2.2
            ⟨(F.isBilinearCocontinuous.1 m).1, (F.isBilinearCocontinuous.1 m).2.1,
              PreservesColimitsOfSize.preservesFiniteColimits _⟩
          rightExactLinear_right := fun n =>
            have h := (F.isBilinearCocontinuous.2 n).2.2
            ⟨(F.isBilinearCocontinuous.2 n).1, (F.isBilinearCocontinuous.2 n).2.1,
              PreservesColimitsOfSize.preservesFiniteColimits _⟩
          balance := F.balancing
          balance_naturality_left := F.naturality_left
          balance_naturality_middle := F.naturality_mid
          balance_naturality_right := F.naturality_right
          pentagon := F.balancing_assoc
          triangle := F.balancing_unit }
      property := (isCocontinuousBilinear_iff _).2 F.isBilinearCocontinuous }

/-- The correspondence keeps the functor of two variables. -/
theorem cocontinuousBalancedFunctorEquiv_functor
    (F : Canon.CocontinuousBalancedFunctor k A M N E) :
    (cocontinuousBalancedFunctorEquiv k A M N E F).functor = F.obj.toFunctor :=
  rfl

/-- The correspondence keeps the balancing isomorphisms. -/
theorem cocontinuousBalancedFunctorEquiv_balancing
    (F : Canon.CocontinuousBalancedFunctor k A M N E) (m : M) (a : A) (n : N) :
    (cocontinuousBalancedFunctorEquiv k A M N E F).balancing m a n = F.obj.balance m a n :=
  rfl

/-- The morphisms between two cocontinuous balanced functors of the proofs are the natural
transformations that satisfy the official condition on morphisms of balanced functors. -/
def cocontinuousBalancedFunctorHomEquiv (F G : Canon.CocontinuousBalancedFunctor k A M N E) :
    (F ⟶ G) ≃ {η : F.obj.toFunctor ⟶ G.obj.toFunctor //
      Pr.IsBalancedNatTrans A η (cocontinuousBalancedFunctorEquiv k A M N E F).balancing
        (cocontinuousBalancedFunctorEquiv k A M N E G).balancing} where
  toFun η := ⟨η.hom.toNatTrans, η.hom.comm⟩
  invFun η := ⟨⟨η.1, η.2⟩⟩

/-- The correspondence of morphisms takes identities to identities. -/
theorem cocontinuousBalancedFunctorHomEquiv_id (F : Canon.CocontinuousBalancedFunctor k A M N E) :
    (cocontinuousBalancedFunctorHomEquiv F F (𝟙 F)).1 = 𝟙 F.obj.toFunctor :=
  rfl

/-- The correspondence of morphisms takes composites to composites. -/
theorem cocontinuousBalancedFunctorHomEquiv_comp
    {F G H : Canon.CocontinuousBalancedFunctor k A M N E} (η : F ⟶ G) (θ : G ⟶ H) :
    (cocontinuousBalancedFunctorHomEquiv F H (η ≫ θ)).1 =
      (cocontinuousBalancedFunctorHomEquiv F G η).1 ≫
        (cocontinuousBalancedFunctorHomEquiv G H θ).1 :=
  rfl

end Published2.Links.Category
