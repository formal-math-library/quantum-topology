/-
Centered bimodule categories restricted to the product of two braided tensor categories.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.LeftRestriction
import Canon.Lemmas.Links2.Proofs.ModuleCategory.BimoduleTwist
import Canon.Published2.CentralRestriction.Basic

/-!
# Restriction of centered bimodule categories

The product of two braided tensor categories is a central algebra, and the central functor of every
other central algebra `D` extends to a monoidal functor from it to `D`. The proofs restrict the two
actions of a centered bimodule category along this extension, which is an official monoidal functor
of central algebras. The results are the official restrictions.

## Main results

* `Published2.Links.CentralRestriction.pairExtensionFunctor`: the functor of central algebras.
* `Published2.Links.CentralRestriction.restrictLeft_eq`, `restrictRight_eq`: the restrictions agree.
-/

open CategoryTheory MonoidalCategory PrTensor Functor.LaxMonoidal Functor.OplaxMonoidal
open BraidedDualizability BraidedDualizability.TwoCells

universe u

namespace Published2.Links.CentralRestriction

variable {k : Type u} [Field k]

section Bimodule

variable {A A' B B' : TensCat k}

/-- The bimodule categories with restricted left action agree. -/
theorem tensRestrictLeft_eq (F : A'.carrier ⥤ A.carrier) [F.Monoidal]
    (hF : IsCocontinuousLinear k F) (M : BimodCatB A B) :
    TensBridge.restrictLeft F hF M = M.twistLeft F hF := by
  have h := BimoduleTwist.restrictLeftAction_eq F M.carrier
  unfold TensBridge.restrictLeft BimodCatB.twistLeft
  congr 1
  unfold TensBridge.restrictLeftBimodule
  congr 1
  exact proof_irrel_heq _ _

/-- The bimodule categories with restricted right action agree. -/
theorem tensRestrictRight_eq (F : B'.carrier ⥤ B.carrier) [F.Monoidal]
    (hF : IsCocontinuousLinear k F) (M : BimodCatB A B) :
    TensBridge.restrictRight F hF M = M.twistRight F hF := by
  have h := BimoduleTwist.restrictRightAction_eq F M.carrier
  unfold TensBridge.restrictRight BimodCatB.twistRight
  congr 1
  unfold TensBridge.restrictRightBimodule
  congr 1
  exact proof_irrel_heq _ _

end Bimodule

/-- A monoidal transformation respects the inverses of the tensor structures. -/
theorem app_tensor_comp_δ {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G) [τ.IsMonoidal]
    (p q : C) : τ.app (p ⊗ q) ≫ δ G p q = δ F p q ≫ (τ.app p ⊗ₘ τ.app q) := by
  rw [← cancel_epi (μ F p q), NatTrans.IsMonoidal.tensor_assoc, Functor.Monoidal.μ_δ,
    Functor.Monoidal.μ_δ_assoc, Category.comp_id]

variable {X Y W : BrTensCat k} {π : BrTensCat.Product X Y.bop W} {C D : CentralAlg X Y}

/-- The extension of the central functor of `D` to the product as a monoidal functor of central
algebras. -/
noncomputable def pairExtensionFunctor (e : PairExtension π D.functor) :
    Published2.CentralRestriction.CentralAlgFunctor (productAlg π) D where
  functor := underlying e
  isCocontinuousLinear := e.isCocontinuousLinear
  iso := Functor.isoWhiskerRight e.iso (Center.forget D.carrier)
  iso_tensor p q := by
    have := e.isMonoidal_iso
    change (e.iso.hom.app (p ⊗ q)).f ≫ (δ D.functor p q).f =
      ((e.functor.map (δ π.functor p q ≫ 𝟙 _)).f ≫
        (δ e.functor (π.functor.obj p) (π.functor.obj q)).f ≫ 𝟙 _) ≫
          ((e.iso.hom.app p).f ⊗ₘ (e.iso.hom.app q).f)
    rw [Category.comp_id, Category.comp_id]
    exact congrArg Center.Hom.f (app_tensor_comp_δ e.iso.hom p q)
  iso_halfBraiding p c := by
    have h₁ := congrArg Center.Hom.f (e.map_braiding (π.functor.obj p) c)
    have h₂ := congrArg Center.Hom.f (Functor.Monoidal.μ_δ e.functor c (π.functor.obj p))
    refine Eq.trans ?_ ((e.iso.hom.app p).comm ((underlying e).obj c)).symm
    change ((𝟙 _ ≫ (μ e.functor (π.functor.obj p) c).f) ≫
        (e.functor.map (β_ (π.functor.obj p) c).hom).f ≫
          (δ e.functor c (π.functor.obj p)).f ≫ 𝟙 _) ≫ _ = _
    rw [Category.id_comp, Category.comp_id, ← Category.assoc (μ e.functor (π.functor.obj p) c).f]
    exact congrArg (· ≫ _) ((congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h₂).trans (Category.comp_id _))))

/-- **Restriction of the left action.** For every extension `e` of the central functor of `C` to the
product and every centered bimodule category `M` between `C` and `D`, the restriction of the left
action of `M` along `e` is the official one. -/
theorem restrictLeft_eq (e : PairExtension π C.functor) (M : CenteredBimod C D) :
    restrictLeft e M = Published2.CentralRestriction.restrictLeft (pairExtensionFunctor e) M := by
  have h := tensRestrictLeft_eq (underlying e) e.isCocontinuousLinear M.toBimodCatB
  unfold restrictLeft Published2.CentralRestriction.restrictLeft
  congr 1
  exact proof_irrel_heq _ _

/-- **Restriction of the right action.** For every extension `e` of the central functor of `D` to
the product and every centered bimodule category `M` between `C` and `D`, the restriction of the
right action of `M` along `e` is the official one. -/
theorem restrictRight_eq (e : PairExtension π D.functor) (M : CenteredBimod C D) :
    restrictRight e M = Published2.CentralRestriction.restrictRight (pairExtensionFunctor e) M := by
  have h := tensRestrictRight_eq (underlying e) e.isCocontinuousLinear M.toBimodCatB
  unfold restrictRight Published2.CentralRestriction.restrictRight
  congr 1
  exact proof_irrel_heq _ _

end Published2.Links.CentralRestriction
