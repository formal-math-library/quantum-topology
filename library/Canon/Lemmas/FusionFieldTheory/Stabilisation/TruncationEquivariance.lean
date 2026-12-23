/-
Restriction to a truncation and actions of simplicial groups.
-/
import Canon.HigherCat.MonoidalFunAction
import Canon.Lemmas.FusionFieldTheory.Rotation.Precomposition
import Canon.Lemmas.FusionFieldTheory.Stabilisation.TruncationPrecomp

/-!
# Restriction to a truncation is equivariant

A map into the truncation of a `Γ`-object that is equivariant along a homomorphism of simplicial
groups restricts symmetric monoidal functors to the truncation equivariantly along it.

## Main results

* `FusionFieldTheory.Stabilise.truncationPrecomp_smulApp`: the equivariance.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat

namespace FusionFieldTheory.Stabilise

variable {n : ℕ} {H G : SSet.{u}} [GrpObj H] [GrpObj G] (φ : H ⟶ G) [IsMonHom φ]
  {P : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
  {P' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  [∀ (m : SegalGamma) (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ), ModObj G ((P'.obj m).obj k)]
  [∀ (m : SegalGamma) (k k' : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (g : k ⟶ k'),
    IsModHom G ((P'.obj m).map g)]
  [∀ (m m' : SegalGamma) (f : m ⟶ m') (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ),
    IsModHom G ((P'.map f).app k)]
  [∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ), ModObj H ((P.obj m).obj k)]
  [∀ (m : SegalGamma) (k k' : (Fin n → SimplexCategory)ᵒᵖ) (g : k ⟶ k'),
    IsModHom H ((P.obj m).map g)]
  [∀ (m m' : SegalGamma) (f : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ),
    IsModHom H ((P.map f).app k)]
  (T : P ⟶ P' ⋙ NUpleSimplicialSpace.truncation n 1)
  (hT : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ) (h : H.obj c)
    (x : ((P.obj m).obj K).obj c),
      ((T.app m).app K).app c (smulApp H ((P.obj m).obj K) h x) =
        smulApp G ((P'.obj m).obj ((appendZeroFunctor n 1).op.obj K)) (φ.app c h)
          (((T.app m).app K).app c x))

include hT in
/-- **Restriction to a truncation is equivariant along the homomorphism.** -/
theorem truncationPrecomp_smulApp (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (c : SimplexCategoryᵒᵖ) (h : H.obj c) (Z : (symmMonoidalFun P' A).core.obj c) :
    (truncationPrecomp T A).app c (smulApp G (symmMonoidalFun P' A).core (φ.app c h) Z) =
      smulApp H (symmMonoidalFun P (A ⋙ NUpleSimplicialSpace.truncation n 1)).core h
        ((truncationPrecomp T A).app c Z) := by
  refine Subtype.ext (funext fun q => funext fun σ => ?_)
  ext c' ⟨⟨x, e⟩, a, k⟩
  refine congrArg (fun y => (Z.1 q (σ ⋙ appendZeroShape n)).app c'
    ((y, ((cellAppendZero n).app σ.left).app c' e), a, k)) ?_
  change smulApp G ((P'.obj σ.left.1).obj ((appendZeroFunctor n 1).op.obj σ.left.2))
      (invApp G ((SSet.yonedaEquiv.symm (φ.app c h)).app c' k))
      (((T.app σ.left.1).app σ.left.2).app c' x) =
    ((T.app σ.left.1).app σ.left.2).app c'
      (smulApp H _ (invApp H ((SSet.yonedaEquiv.symm h).app c' k)) x)
  rw [hT, Rotation.app_invApp]
  exact congrArg (fun g => smulApp G ((P'.obj σ.left.1).obj
      ((appendZeroFunctor n 1).op.obj σ.left.2)) (invApp G g) _)
    (congrArg (fun t => t.app c' k) (SSet.yonedaEquiv_symm_comp h φ)).symm

end FusionFieldTheory.Stabilise
