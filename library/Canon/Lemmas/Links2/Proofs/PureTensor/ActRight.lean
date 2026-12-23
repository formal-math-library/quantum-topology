/-
Actions on pure tensors of composites of bimodule categories.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.ZigzagObjects
import Canon.Lemmas.PrTensor.InheritedActionUnique
import Canon.Published2.PureTensor

/-!
# Actions on pure tensors

A composite `P` of two finite bimodule categories `M` and `N` is a relative tensor product with
outer actions that are part of the composite, and the isomorphisms `(m ⊠ n) ⊙ᵣ d ≅ m ⊠ (n ⊙ᵣ d)` and
`a ⊙ₗ (m ⊠ n) ≅ (a ⊙ₗ m) ⊠ n` of the proofs belong to these actions.  The official isomorphisms
belong to the actions on `P` that those on `N` and `M` induce.  There is exactly one isomorphism
between the two actions, as an isomorphism of module categories on the identity functor of `P`, that
takes the one isomorphism to the other.  Hence each version determines the other, for every
composite.
-/

universe w

open CategoryTheory MonoidalCategory PrTensor TensorCat TensorCat.FinBimodCat
  FusionFieldTheory.Dualizable

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

namespace Published2.Links.PureTensor

variable {k : Type w} [Field k] {A C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A C}
  {N : FinBimodCat k C D} {P : FinBimodCat k A D}

/-- The universal functor of a composite of finite bimodule categories is a relative tensor product
of finite categories. -/
theorem isModuleProduct (c : Composite M N P) : PureTensor.IsModuleProduct c.functor :=
  .inl ⟨M.isFiniteAbelian, N.isFiniteAbelian, P.isFiniteAbelian, c.isRelativeDeligneProduct⟩

/-- The objects of `D` act on a finite bimodule category by cocontinuous functors. -/
theorem isCocontinuousLinear_actionRight (N : FinBimodCat k C D) (d : D.carrier) :
    IsCocontinuousLinear k (MonoidalRightAction.actionRight N.carrier d) :=
  have := N.isFiniteAbelian
  (N.rightAction_bilinear.1 d).isCocontinuousLinear

/-- The objects of `A` act on a finite bimodule category by cocontinuous functors. -/
theorem isCocontinuousLinear_actionLeft (M : FinBimodCat k A C) (a : A.carrier) :
    IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M.carrier a) :=
  have := M.isFiniteAbelian
  (M.leftAction_bilinear.1 a).isCocontinuousLinear

variable (c : Composite M N P)

/-- For every composite there is exactly one isomorphism from the induced right action to the given
one, with which the official isomorphism `(m ⊠ n) ⊙ᵣ d ≅ m ⊠ (n ⊙ᵣ d)` is the one of the proofs. -/
theorem existsUnique_actRightIso_eq :
    ∃! T : @Functor.RightLinear P.carrier P.carrier _ _ (𝟭 P.carrier) D.carrier _ _
        ((isModuleProduct c).isUniversalFor.rightAction (isCocontinuousLinear_actionRight N)) _,
      ∀ (m : M.carrier) (n : N.carrier) (d : D.carrier),
        (PureTensor.actRightIso (isModuleProduct c) (isCocontinuousLinear_actionRight N) m n
          d).hom =
          @δᵣ P.carrier P.carrier _ _ (𝟭 P.carrier) D.carrier _ _
              ((isModuleProduct c).isUniversalFor.rightAction
                (isCocontinuousLinear_actionRight N)) _
              T.toOplaxRightLinear (pureTensor c m n) d ≫
            (pureTensorRightIso c m n d).hom :=
  (existsUnique_congr fun _ => forall₃_congr fun m n d =>
      (Iso.comp_inv_eq (pureTensorRightIso c m n d)).symm.trans eq_comm).2
    ((isModuleProduct c).isUniversalFor.existsUnique_rightLinear
      (isCocontinuousLinear_actionRight N) (isCocontinuousLinear_actionRight P)
      c.isBimoduleBalanced.2.1 c.isBimoduleBalanced.2.2.2.2)

/-- For every composite there is exactly one isomorphism from the induced left action to the given
one, with which the official isomorphism `a ⊙ₗ (m ⊠ n) ≅ (a ⊙ₗ m) ⊠ n` is the one of the proofs. -/
theorem existsUnique_actLeftIso_eq :
    ∃! T : @Functor.LeftLinear P.carrier P.carrier _ _ (𝟭 P.carrier) A.carrier _ _
        ((isModuleProduct c).isUniversalFor.leftAction (isCocontinuousLinear_actionLeft M)) _,
      ∀ (a : A.carrier) (m : M.carrier) (n : N.carrier),
        (PureTensor.actLeftIso (isModuleProduct c) (isCocontinuousLinear_actionLeft M) a m n).hom =
          @δₗ P.carrier P.carrier _ _ (𝟭 P.carrier) A.carrier _ _
              ((isModuleProduct c).isUniversalFor.leftAction (isCocontinuousLinear_actionLeft M)) _
              T.toOplaxLeftLinear a (pureTensor c m n) ≫
            (pureTensorLeftIso c a m n).hom :=
  (existsUnique_congr fun _ => forall₃_congr fun a m n =>
      (Iso.comp_inv_eq (pureTensorLeftIso c a m n)).symm.trans eq_comm).2
    ((isModuleProduct c).isUniversalFor.existsUnique_leftLinear
      (isCocontinuousLinear_actionLeft M) (isCocontinuousLinear_actionLeft P)
      c.isBimoduleBalanced.1 c.isBimoduleBalanced.2.2.2.1)

end Published2.Links.PureTensor
