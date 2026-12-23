/-
Operators with further unknowns and equations side by side.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Bordered

/-!
# Operators side by side

The direct sum of two operators with further unknowns and equations, with the unknowns and the
equations put together.  Its relative signs are products.

## Main definition

* `FurtherProofs.InstantonKnot.beside S₁ S₂`: the direct sum.

## Main results

* `FurtherProofs.InstantonKnot.relSign_beside`: relative signs.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E₁ F₁ U₁ W₁ E₂ F₂ U₂ W₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup U₁] [NormedSpace ℝ U₁]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]

/-- The direct sum of two operators with further unknowns and equations. -/
noncomputable def beside (S₁ : E₁ × U₁ →L[ℝ] F₁ × W₁) (S₂ : E₂ × U₂ →L[ℝ] F₂ × W₂) :
    (E₁ × E₂) × (U₁ × U₂) →L[ℝ] (F₁ × F₂) × (W₁ × W₂) :=
  (ContinuousLinearEquiv.prodProdProdComm ℝ F₁ W₁ F₂ W₂ : _ →L[ℝ] _) ∘L (S₁.prodMap S₂) ∘L
    (ContinuousLinearEquiv.prodProdProdComm ℝ E₁ E₂ U₁ U₂ : _ →L[ℝ] _)

variable {S₁ S₁' : E₁ × U₁ →L[ℝ] F₁ × W₁} {S₂ S₂' : E₂ × U₂ →L[ℝ] F₂ × W₂}

theorem beside_apply (S₁ : E₁ × U₁ →L[ℝ] F₁ × W₁) (S₂ : E₂ × U₂ →L[ℝ] F₂ × W₂)
    (x : (E₁ × E₂) × (U₁ × U₂)) : beside S₁ S₂ x =
      (((S₁ (x.1.1, x.2.1)).1, (S₂ (x.1.2, x.2.2)).1),
        (S₁ (x.1.1, x.2.1)).2, (S₂ (x.1.2, x.2.2)).2) := rfl

theorem corner_beside :
    corner (E := E₁ × E₂) (F := F₁ × F₂) (U := U₁ × U₂) (W := W₁ × W₂) (beside S₁ S₂) =
      (corner S₁).prodMap (corner S₂) :=
  ContinuousLinearMap.ext fun x => by
    rw [corner_apply, beside_apply]
    rfl

theorem isInvertible_beside (h₁ : S₁.IsInvertible) (h₂ : S₂.IsInvertible) :
    (beside S₁ S₂).IsInvertible :=
  ContinuousLinearMap.IsInvertible.comp ⟨_, rfl⟩
    ((h₁.prodMap h₂).comp ⟨_, rfl⟩)

/-- **Relative signs of operators side by side** are products. -/
theorem relSign_beside (h₁ : S₁.IsInvertible) (h₁' : S₁'.IsInvertible) (h₂ : S₂.IsInvertible)
    (h₂' : S₂'.IsInvertible) (hS₁ : S₁' - S₁ ∈ approximable (E₁ × U₁) (F₁ × W₁))
    (hS₂ : S₂' - S₂ ∈ approximable (E₂ × U₂) (F₂ × W₂)) :
    relSign (beside S₁ S₂) (beside S₁' S₂') = relSign S₁ S₁' * relSign S₂ S₂' := by
  have h := prodMap_mem_approximable hS₁ hS₂
  rw [beside, beside, relSign_comp_left ⟨_, rfl⟩, relSign_comp_right (h₁.prodMap h₂)
    (h₁'.prodMap h₂') h ⟨_, rfl⟩, relSign_prodMap h₁ h₁' hS₁ h₂ h₂' hS₂]

theorem HasCompactBorder.beside (h₁ : HasCompactBorder S₁) (h₂ : HasCompactBorder S₂) :
    HasCompactBorder (E' := E₁ × E₂) (F' := F₁ × F₂) (U := U₁ × U₂) (W := W₁ × W₂)
      (beside S₁ S₂) := by
  have h3 := prodMap_mem_approximable h₁.1 h₂.1
  have h4 := prodMap_mem_approximable h₁.2 h₂.2
  refine ⟨?_, ?_⟩
  · convert h3 using 1
    exact ContinuousLinearMap.ext fun x => rfl
  · convert h4 using 1
    exact ContinuousLinearMap.ext fun x => rfl

theorem beside_sub_mem (hS₁ : S₁' - S₁ ∈ approximable (E₁ × U₁) (F₁ × W₁))
    (hS₂ : S₂' - S₂ ∈ approximable (E₂ × U₂) (F₂ × W₂)) :
    beside S₁' S₂' - beside S₁ S₂ ∈
      approximable ((E₁ × E₂) × (U₁ × U₂)) ((F₁ × F₂) × (W₁ × W₂)) := by
  have h := comp_mem_approximable
    (ContinuousLinearEquiv.prodProdProdComm ℝ F₁ W₁ F₂ W₂).toContinuousLinearMap
      (mem_approximable_comp (prodMap_mem_approximable hS₁ hS₂)
        (ContinuousLinearEquiv.prodProdProdComm ℝ E₁ E₂ U₁ U₂).toContinuousLinearMap)
  convert h using 1
  exact ContinuousLinearMap.ext fun x => rfl

end FurtherProofs.InstantonKnot
