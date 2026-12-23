import Canon.HigherCat.LaxTransformation
import Canon.HigherCat.TrivialTheory
import Canon.Lemmas.HigherCat.LaxArrowOrdered

/-!
# The identity lax transformation of a trivial theory

The constant functor at a unit has the lax transformation to itself all of whose components are
identities of the unit.

## Main definitions

* `HigherCat.LaxTransformation.ofPoint F Z`: that transformation.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The cells of a grid tensored with an arrow all sent to the identities of the unit. -/
def constGrid (F : pointGamma n ⟶ C) (m : SegalGamma) (l : Fin n → SimplexCategory) :
    (arrowGrid.{u} n).obj l ⟶ (C.obj m).extension where
  app K := SSet.const (((F.app m).app ((initFunctor n).op.obj K)).app (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 Δ[0])))
  naturality K K' g := by
    refine (SSet.comp_const _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    exact congrArg SSet.const (congrArg (fun t => t.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])))
      ((F.app m).naturality ((initFunctor n).op.map g)))

/-- The constant lax arrow at the unit. -/
def constArrow (F : pointGamma n ⟶ C) : pointGamma n ⟶ laxArrow C where
  app m :=
    { app := fun l => SSet.const (coherentNat.ofNatTrans (constGrid F m l.unop))
      naturality := fun l l' g => by
        refine (SSet.comp_const _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
        refine congrArg SSet.const (Subtype.ext (funext fun r => funext fun σ => ?_))
        ext s x
        rfl }
  naturality m m' φ := by
    ext l : 2
    refine (SSet.comp_const _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    refine congrArg SSet.const (Subtype.ext (funext fun r => funext fun σ => ?_))
    ext s ⟨x, t, y⟩
    have h := congrArg (fun t => ((t.app ((initFunctor n).op.obj σ.right)).app s)
      ((SSet.const (X := Δ[0]) (SSet.yonedaEquiv (𝟙 Δ[0]))).app s y)) (F.naturality φ)
    have e : ∀ (k : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
        (SSet.const (X := Δ[0]) (((F.app k).app K).app (op ⦋0⦌)
          (SSet.yonedaEquiv (𝟙 Δ[0])))).app s y =
          ((F.app k).app K).app s
            ((SSet.const (X := Δ[0]) (SSet.yonedaEquiv (𝟙 Δ[0]))).app s y) :=
      fun k K => congrArg (fun t => t.app s y) (SSet.const_comp _ ((F.app k).app K)).symm
    exact (e m' _).trans (h.trans (congrArg (((C.map φ).app _).app s) (e m _).symm))

/-- The ends of the constant lax arrow are the unit. -/
theorem constArrow_end (F : pointGamma n ⟶ C) (ε : Fin 2) :
    constArrow F ≫ laxArrowEnd ε C = F ≫ toLaxArrowEndsModel C := by
  ext m l q a
  refine Subtype.ext (funext fun r => funext fun σ => ?_)
  ext s ⟨x, t, y⟩
  refine Eq.trans ?_ (section_app_apply (C.obj m) l (((F.app m).app l).app q a) r σ x t y).symm
  have hy : ((SSet.yonedaEquiv.symm (((F.app m).app l).app q a)).app s y) =
      ((F.app m).app l).app s ((SSet.yonedaEquiv.symm a).app s y) :=
    congrArg (fun t => t.app s y) (SSet.yonedaEquiv_symm_comp a ((F.app m).app l)).symm
  rw [hy]
  have h := congrArg (fun t => t.app s ((SSet.yonedaEquiv.symm a).app s y))
    ((F.app m).naturality (((appendZeroInit n).app l.unop).op ≫
      (initFunctor n).op.map (x.down.op ≫ σ.hom)))
  refine Eq.trans ?_ h
  have : Subsingleton ((Δ[0] : SSet.{u}).obj s) :=
    ⟨fun a b => SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩
  refine Eq.trans ?_ (congrArg (((F.app m).app ((initFunctor n).op.obj σ.right)).app s)
    (this.elim ((SSet.const (X := Δ[0]) (SSet.yonedaEquiv (𝟙 Δ[0]))).app s
      ((SSet.yonedaEquiv.symm a).app s y)) _))
  exact congrArg (fun t => t.app s ((SSet.yonedaEquiv.symm a).app s y))
    (SSet.const_comp (X := Δ[0]) _ ((F.app m).app ((initFunctor n).op.obj σ.right))).symm

/-- The identity lax transformation of the theory constant at the unit. -/
def LaxTransformation.ofPoint {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (Z : A ⟶ pointGamma n)
    (F : pointGamma n ⟶ C) :
    LaxTransformation (symmMonoidalFun.ofNatTrans (Z ≫ F))
      (symmMonoidalFun.ofNatTrans (Z ≫ F)) where
  toLaxArrow := symmMonoidalFun.ofNatTrans (Z ≫ constArrow F)
  source_eq := by
    simp only [symmMonoidalFun.postcompObj_ofNatTrans, Category.assoc, constArrow_end]
  target_eq := by
    simp only [symmMonoidalFun.postcompObj_ofNatTrans, Category.assoc, constArrow_end]

end HigherCat
