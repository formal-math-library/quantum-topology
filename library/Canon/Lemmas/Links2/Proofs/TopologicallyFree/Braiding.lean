/-
The braiding of topologically free modules of a Lie algebra in the proofs and the official one.
-/
import Canon.Lemmas.DrinfeldCategory.TwistFunctor
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Braided

/-!
# The braiding of topologically free modules

A topologically free module `Canon.FiniteType.TopologicallyFreeModule k g` of the proofs and an
official one, `TopologicallyFreeLieModule k g`, are the same data, a `k`-module `V` and an action
of the Lie algebra `g` on `V[[ℏ]]`; only the official `V` is free by definition.  The official
modules are in turn the topologically free modules over the algebra `U(g)[[ℏ]]`.

The series `Canon.FiniteType.TopologicallyFreeModule.braidingSeries X Y R` of the proofs, the
action of `R` followed by the flip, is the official braiding of `R` over `U(g)[[ℏ]]`, for every
`R` with `R Δ(a) = Δᵒᵖ(a) R`; for all other `R` the official braiding is `0` by convention.  For
`R = exp (ℏ t / 2)` it is also the official braiding of an invariant tensor `t`.

## Main statements

* `Published2.Links.TopologicallyFree.equiv`: the modules of the proofs with free `V` are the
  official ones.
* `Published2.Links.TopologicallyFree.hadic_braidHom_eq_braidingSeries`: the braiding of an
  element `R`.
* `Published2.Links.TopologicallyFree.braidHom_eq_braidingSeries`: the braiding of an invariant
  tensor `t`.
-/

universe u

open CategoryTheory PowerSeries
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published2.Links.TopologicallyFree

open Canon.FiniteType (TopologicallyFreeModule EnvelopingPower)

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- A module of the proofs with free `V`, as an official module: the same `V` and the same
action. -/
noncomputable def toOfficial (X : TopologicallyFreeModule k g) [Module.Free k X.space] :
    TopologicallyFreeLieModule k g :=
  .ofFormalAction X.space X.action

/-- The modules of the proofs with free `V` are the official modules, with the same action. -/
noncomputable def equiv :
    {X : TopologicallyFreeModule k g // Module.Free k X.space} ≃
      TopologicallyFreeLieModule k g where
  toFun X := have := X.2; toOfficial X.1
  invFun X := ⟨⟨X.V, X.ρ⟩, X.free⟩
  left_inv X := by
    obtain ⟨@⟨V, _, _, ρ⟩, hX⟩ := X
    refine Subtype.ext ?_
    change TopologicallyFreeModule.mk V _ = TopologicallyFreeModule.mk V ρ
    exact congrArg _ (TopologicallyFreeLieModule.ρ_ofFormalAction V ρ)
  right_inv X := by
    obtain @⟨V, _, _, _, a, ha, ha'⟩ := X
    change TopologicallyFreeLieModule.mk V _ _ _ = TopologicallyFreeLieModule.mk V a ha ha'
    congr 1
    exact AddMonoidHom.ext fun x => FormalHom.Series.endEquiv.apply_symm_apply (a x)

variable (X Y : TopologicallyFreeModule k g) [Module.Free k X.space] [Module.Free k Y.space]

/-- An element of `g` in the enveloping algebra acts on `V[[ℏ]]` as in the proofs. -/
theorem act_toOfficial_ι (x : g) :
    (toOfficial X).act (UniversalEnvelopingAlgebra.ι k x) = X.action x :=
  (TopologicallyFreeLieModule.act_ι _ x).trans
    (TopologicallyFreeLieModule.ρ_ofFormalAction_apply _ _ x)

/-- The two actions of `U(g) ⊗ U(g)` on `(V ⊗ W)[[ℏ]]`, one factor on `V` and one on `W`, are
equal. -/
theorem pairAction_eq_act₂ :
    TopologicallyFreeModule.pairAction X Y =
      TopologicallyFreeLieModule.act₂ (toOfficial X) (toOfficial Y) := by
  refine UniversalEnvelopingAlgebra.tensorPower_algHom_ext fun i x => ?_
  have h : TopologicallyFreeModule.pairAction X Y (Canon.FiniteType.leg i x) =
      ![TopologicallyFreeModule.actionFirst X Y, TopologicallyFreeModule.actionSecond X Y] i x := by
    rw [TopologicallyFreeModule.pairAction, EnvelopingPower.lift_leg]
  have h' : TopologicallyFreeLieModule.act₂ (toOfficial X) (toOfficial Y)
      (UniversalEnvelopingAlgebra.legι k g 2 i x) =
        TopologicallyFreeLieModule.actLeg₂ (toOfficial X) (toOfficial Y) i
          (UniversalEnvelopingAlgebra.ι k x) := by
    rw [UniversalEnvelopingAlgebra.legι_apply, TopologicallyFreeLieModule.act₂,
      PiTensorProduct.liftCommute_single]
  refine h.trans (Eq.trans ?_ h'.symm)
  fin_cases i
  · exact congrArg (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.space Y.space))
      (act_toOfficial_ι X x).symm
  · exact congrArg (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.space X.space))
      (act_toOfficial_ι Y x).symm

/-- The official action of a series `R`, followed by the flip, is the series of the proofs. -/
theorem comm_comp_actSeries₂ (R : PowerSeries (EnvelopingPower k g 2)) :
    FormalHom.comp
        (FormalHom.const (TensorProduct.comm k (toOfficial X).V (toOfficial Y).V).toLinearMap)
        (FormalHom.ofSeries
          (TopologicallyFreeLieModule.actSeries₂ (toOfficial X) (toOfficial Y) R)) =
      TopologicallyFreeModule.braidingSeries X Y R := by
  rw [FormalHom.const_comp]
  funext N
  refine congrArg (TensorProduct.comm k X.space Y.space).toLinearMap.comp
    (?_ : coeff N (TopologicallyFreeLieModule.actSeries₂ (toOfficial X) (toOfficial Y) R) =
      TopologicallyFreeModule.actSeries (TopologicallyFreeModule.pairAction X Y) R N)
  rw [pairAction_eq_act₂]
  exact PowerSeries.coeff_extend _ R N

/-- Let `Δ` be a coproduct on `U(g)[[ℏ]]` and `R` an element of `U(g)[[ℏ]] ⊗̂ U(g)[[ℏ]]` with
`R Δ(a) = Δᵒᵖ(a) R` for all `a`.  On two topologically free modules of `g`, as modules over
`U(g)[[ℏ]]`, the official braiding of `R` is the series of the proofs for `R`, written as a series
over `U(g) ⊗ U(g)`. -/
theorem hadic_braidHom_eq_braidingSeries
    (Δ : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
      Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))
    {R : Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))}
    (hR : ∀ a, R * Δ a = Hadic.completedTensorComm k _ _ (Δ a) * R) :
    (Hadic.TopologicallyFreeModule.braidHom Δ R
        ((TopologicallyFreeLieModule.toModule k g).obj (toOfficial X))
        ((TopologicallyFreeLieModule.toModule k g).obj (toOfficial Y))).1 =
      TopologicallyFreeModule.braidingSeries X Y (Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) R)) := by
  rw [← comm_comp_actSeries₂, ← TopologicallyFreeLieModule.toPowerSeries_tensorAction_toModule]
  change FormalHom.comp _ (FormalHom.ofSeries (Hadic.FormalSeries.toPowerSeries
    (Hadic.TopologicallyFreeModule.tensorAction _ _
      (Hadic.TopologicallyFreeModule.braidElement Δ R)))) = _
  rw [Hadic.TopologicallyFreeModule.braidElement_of_forall Δ hR]
  rfl

/-- On two topologically free modules of `g`, the official braiding of an invariant tensor `t` is
the series of the proofs for `R = exp (ℏ t / 2)`. -/
theorem braidHom_eq_braidingSeries [Algebra ℚ k] {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0) :
    (TopologicallyFreeLieModule.braidHom k g t (toOfficial X) (toOfficial Y)).1 =
      TopologicallyFreeModule.braidingSeries X Y (Canon.FiniteType.halfExp t) := by
  have hR : UniversalEnvelopingAlgebra.expHalf k g t = Canon.FiniteType.halfExp t := by
    refine PowerSeries.ext fun n => ?_
    rw [UniversalEnvelopingAlgebra.expHalf, Canon.FiniteType.halfExp, coeff_mk, coeff_mk,
      one_div, inv_pow, mul_inv, div_eq_mul_inv]
    rfl
  rw [← comm_comp_actSeries₂, ← hR]
  change FormalHom.comp _ (FormalHom.ofSeries (TopologicallyFreeLieModule.actSeries₂ _ _
    (UniversalEnvelopingAlgebra.expHalf k g (TopologicallyFreeLieModule.braidTensor t)))) = _
  rw [TopologicallyFreeLieModule.braidTensor, if_pos ht]
  rfl

end Published2.Links.TopologicallyFree
