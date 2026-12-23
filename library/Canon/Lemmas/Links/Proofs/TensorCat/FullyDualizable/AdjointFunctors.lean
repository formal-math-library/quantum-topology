import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.Lemmas.TensorCat.Dual.ZigzagSemisimple
import Canon.Other.Proofs.HigherCategory.TensorMorita.Adjunction

/-!
# Adjunctions of bimodule functors

Adjunctions in the bicategory of finite bimodule categories and right exact bimodule functors are
adjunctions of functors whose units and counits are bimodule transformations.

## Main results

* `Published.Links.IsFullyDualizable.functorAdjunction`
* `Published.Links.IsFullyDualizable.hasAdjointChain_toOtherFunctor`
-/

namespace Published.Links.IsFullyDualizable

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

universe w

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}

/-- An adjunction in the bicategory of finite bimodule categories is an adjunction of bimodule
functors. -/
noncomputable def functorAdjunction {f : M ⟶ N} {g : N ⟶ M} (adj : Bicategory.Adjunction f g) :
    Canon.BimoduleFunctorAdjunction (toOtherFunctor f) (toOtherFunctor g) where
  adj := Adjunction.mkOfUnitCounit
    { unit := adj.unit.1
      counit := adj.counit.1
      left_triangle := by
        ext x
        have h := adjunction_left_triangle_app adj x
        simp only [NatTrans.comp_app, Functor.associator_hom_app, Category.id_comp,
          NatTrans.id_app']
        exact h
      right_triangle := by
        ext x
        have h := adjunction_right_triangle_app adj x
        simp only [NatTrans.comp_app, Functor.associator_inv_app, Category.id_comp,
          NatTrans.id_app']
        exact h }
  unit := toOtherTransformation adj.unit
  counit := toOtherTransformation adj.counit
  unit_toNatTrans := rfl
  counit_toNatTrans := rfl

/-- Chains of adjunctions of bimodule functors agree in the two senses. -/
theorem hasAdjointChain_toOtherFunctor {f : M ⟶ N} (h : HasAdjointChain f) :
    (toOtherFunctor f).HasAdjointChain := by
  obtain ⟨F, G, rfl, h⟩ := h
  exact ⟨fun n => toOtherFunctor (F n), fun n => toOtherFunctor (G n), rfl, fun n =>
    ⟨(h n).1.map functorAdjunction, (h n).2.map functorAdjunction⟩⟩

end Published.Links.IsFullyDualizable
