/-
The actions of the modules over the ground ring on the modules over an algebra are right exact.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Presentation
import Canon.Published2.ScalarAction
import Canon.TensorCat.LinearFunctor
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Right exactness of the actions on modules over an algebra

Let `k` be a field, `S` a commutative `k`-algebra and `A` a `k`-algebra that is an `S`-algebra, both
of finite dimension. The action `leftAction S A` of the finitely generated `S`-modules on the
finitely generated `A`-modules is right exact and `k`-linear in each variable, and so is the same
action from the right.
-/

open CategoryTheory MonoidalCategory TensorProduct TensorCat

universe w

namespace Published2.ScalarAction

attribute [local instance] scalars isScalarTower_scalars

variable (k S A : Type w) [Field k] [CommRing S] [Algebra k S] [Ring A] [Algebra k A]
  [Algebra S A] [IsScalarTower k S A] [Module.Finite k S] [Module.Finite k A]

/-- The action of the finitely generated `S`-modules on the finitely generated `A`-modules is right
exact and linear in each variable. -/
theorem isRightExactBilinear_leftAction : letI := leftAction S A
    IsRightExactBilinear k
      (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) (FGModuleCat.{w} A)) := by
  have := IsNoetherianRing.of_finite k S
  have := IsNoetherianRing.of_finite k A
  let := leftAction S A
  refine ⟨fun V => ?_, fun M => ?_⟩
  · have h : ((MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) (FGModuleCat.{w} A)).obj
        V).Additive := ⟨hom_ext <| ext_left fun _ => AddMonoidHom.ext fun _ => add_tmul _ _ _⟩
    refine ⟨h, ⟨fun _ _ => hom_ext <| ext_left fun _ => AddMonoidHom.ext fun _ => rfl⟩, ?_⟩
    refine FiniteModules.preservesFiniteColimits_of_exact _ fun r p hr hp => ?_
    exact ⟨rTensor_exact V (f := r.hom.hom.restrictScalars S) (g := p.hom.hom.restrictScalars S) hr hp,
      LinearMap.rTensor_surjective V (g := p.hom.hom.restrictScalars S) hp⟩
  · have h : ((MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) (FGModuleCat.{w} A)).flip.obj
        M).Additive := ⟨hom_ext <| ext_left fun _ => AddMonoidHom.ext fun _ => tmul_add _ _ _⟩
    refine ⟨h, ⟨fun g r => hom_ext <| ext_left fun m => AddMonoidHom.ext fun v => ?_⟩, ?_⟩
    · change m ⊗ₜ[S] (algebraMap k S r • g.hom.hom v) = (algebraMap k A r • m) ⊗ₜ[S] g.hom.hom v
      rw [← smul_tmul, IsScalarTower.algebraMap_apply k S A]
      rfl
    refine FiniteModules.preservesFiniteColimits_of_exact _ fun r p hr hp => ?_
    exact ⟨lTensor_exact M (f := r.hom.hom) (g := p.hom.hom) hr hp,
      LinearMap.lTensor_surjective M (g := p.hom.hom) hp⟩

/-- The same action from the right is right exact and linear in each variable. -/
theorem isRightExactBilinear_braidedRightAction :
    letI := leftAction S A
    letI := braidedRightAction (FGModuleCat.{w} S) (FGModuleCat.{w} A)
    IsRightExactBilinear k
      (MonoidalRightAction.curriedAction (FGModuleCat.{w} S) (FGModuleCat.{w} A)) :=
  isRightExactBilinear_leftAction k S A

end Published2.ScalarAction
