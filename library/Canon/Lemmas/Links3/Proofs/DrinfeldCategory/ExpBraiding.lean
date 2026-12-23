import Canon.Bridge.Proofs.DrinfeldCategory.Coherence

/-!
# The exponential braiding of formal representations

`Canon.WeightRepresentation.IsExpBraiding B V W c` says that `c` is the exchange of the factors of
two weight representations over formal power series after `exp (ℏ t / 2)`, where the action of the
Casimir tensor `t` is characterised through the Casimir operators of the form `B`.  For the formal
representations of a complex reductive group this morphism is the official braiding
`TopologicallyFreeLieModule.braidHom` of the Casimir tensor.

## Main results

* `Published3.Links.ExpBraiding.isExpBraiding_iff`
-/

noncomputable section

open CategoryTheory LinearAlgebraicGroup TopologicallyFreeLieModule Bridge.FormalRep

open scoped TensorProduct Matrix.Norms.L2Operator
open TensorProduct.AlgebraTensorModule (distribBaseChange)

namespace Published3.Links.ExpBraiding

open Canon.WeightRepresentation (IsExpBraiding)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Canon.WeightRepresentation.endAlgebra

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
  {I : Type} [DecidableEq I] {D : Canon.CartanDatum I} {Y : Type} [AddCommGroup Y]
  {T : Subgroup (GL n ℂ)} {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {R : Canon.RootDatum D Y}
  {B : Y →ₗ[ℤ] Y →ₗ[ℤ] ℂ} {φ : Y →+ Module.Dual ℂ (lieSubalgebra G T)}
  {Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}

/-- **The exponential braiding.** For a reductive group `G` with its root datum `R` and an
invariant form, let `V`, `W` be formal representations of `G`.  A morphism `V ⊗ W ⟶ W ⊗ V` of the
weight representations that belong to them is the exponential braiding of the multiple `s • B` of
the form on the weights if and only if it is the official braiding of the multiple `s • t` of the
Casimir tensor. -/
theorem isExpBraiding_iff (h : IsGroupMatch G T κ R B φ Ψ)
    (hw : ∀ X, IsFormalRep G X → IsWeightDiagonal φ (classicalAction X)) {s : ℂ} (hs0 : s ≠ 0)
    (ht : ∀ x : lieAlgebra G, ⁅x, s • LieAlgebra.casimirTensor κ⁆ = 0)
    (V W : (IsFormalRep G).FullSubcategory)
    (c : Canon.WeightRepresentation.tensor ((h.toWeightFunctor hw).obj V)
        ((h.toWeightFunctor hw).obj W) ⟶
      Canon.WeightRepresentation.tensor ((h.toWeightFunctor hw).obj W)
          ((h.toWeightFunctor hw).obj V)) :
    IsExpBraiding (s • B) ((h.toWeightFunctor hw).obj V) ((h.toWeightFunctor hw).obj W) c ↔
      c = (h.tensorIso hw V W).hom ≫ (h.toWeightFunctor hw).map
        (ObjectProperty.homMk (braidHom ℂ (lieAlgebra G) (s • LieAlgebra.casimirTensor κ)
          V.obj W.obj) : Bridge.FormalRep.tensorObj V W ⟶ Bridge.FormalRep.tensorObj W V) ≫
          (h.tensorIso hw W V).inv := by
  refine ⟨fun hc => ?_, ?_⟩
  · rw [← Iso.inv_comp_eq, Iso.eq_comp_inv, Category.assoc]
    exact (h.map_braiding hw hs0 ht V W c hc).symm
  · rintro rfl
    set t := s • LieAlgebra.casimirTensor κ with htdef
    have : Module.Finite ℂ (TopologicallyFreeLieModule.tensorObj V.obj W.obj).V :=
      (Bridge.FormalRep.tensorObj V W).property.1
    have : Module.Finite ℂ (TopologicallyFreeLieModule.tensorObj W.obj V.obj).V :=
      (Bridge.FormalRep.tensorObj W V).property.1
    refine ⟨_, (distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V).conj (Canon.seriesEnd ℂ _
      (actSeries₂ V.obj W.obj (UniversalEnvelopingAlgebra.expHalf ℂ (lieAlgebra G) t))),
      h.isCasimirTensorAction_pairOp (hw _ V.property) (hw _ W.property) hs0, ?_, ?_⟩
    · exact isAdicSum_expTerm_braid V.property W.property
        (E := ((h.toWeightFunctor hw).obj V).space ⊗[PowerSeries ℂ]
          ((h.toWeightFunctor hw).obj W).space)
        (distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V) t
    · refine LinearMap.ext fun y => ?_
      obtain ⟨z, rfl⟩ := (distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V).surjective y
      have h1 : seriesHom (braidHom ℂ (lieAlgebra G) t V.obj W.obj).1 z =
          (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap.baseChange (PowerSeries ℂ)
            (Canon.seriesEnd ℂ _ (actSeries₂ V.obj W.obj
              (UniversalEnvelopingAlgebra.expHalf ℂ (lieAlgebra G) t)) z) := by
        refine LinearMap.congr_fun (f := seriesHom (braidHom ℂ (lieAlgebra G) t V.obj W.obj).1)
          (show _ = _ by
            change seriesHom (M := V.obj.V ⊗[ℂ] W.obj.V) (N := W.obj.V ⊗[ℂ] V.obj.V)
              (FormalHom.comp (FormalHom.const (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap)
                (FormalHom.ofSeries (actSeries₂ V.obj W.obj
                  (UniversalEnvelopingAlgebra.expHalf ℂ (lieAlgebra G) (braidTensor t))))) = _
            rw [show braidTensor t = t from if_pos ht]
            exact seriesHom_const_comp_ofSeries
              (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap (actSeries₂ V.obj W.obj
                (UniversalEnvelopingAlgebra.expHalf ℂ (lieAlgebra G) t))) z
      have h2 := (LinearEquiv.symm_apply_eq _).1 ((comm_distrib (V := V.obj.V) (W := W.obj.V)
        (Canon.seriesEnd ℂ _ (actSeries₂ V.obj W.obj
          (UniversalEnvelopingAlgebra.expHalf ℂ (lieAlgebra G) t)) z)).trans h1.symm)
      refine Eq.trans ?_ (h2.symm.trans (congrArg _ (apply_eq_conj_apply
        (distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V) _ z)))
      exact congrArg (fun y => distribBaseChange ℂ (PowerSeries ℂ) W.obj.V V.obj.V
        (seriesHom (braidHom ℂ (lieAlgebra G) t V.obj W.obj).1 y))
        (LinearEquiv.symm_apply_apply (distribBaseChange ℂ (PowerSeries ℂ) V.obj.V W.obj.V) z)

end Published3.Links.ExpBraiding
