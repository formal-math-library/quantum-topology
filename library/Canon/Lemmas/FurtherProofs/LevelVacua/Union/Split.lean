/-
The vacua of a pointed curve on a disjoint union.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Split
import Canon.Lemmas.FurtherProofs.LevelVacua.Components.Union
import Canon.Lemmas.FurtherProofs.LevelVacua.Union.ProductForm

/-!
# Vacua on disjoint unions

The vacua of a pointed curve on a disjoint union are the products of vacua of its restrictions to
the two summands.

## Main results

* `LevelVacua.exists_vacua_equiv_of_isSplit`: the vacua of a split curve.
-/

open Set Filter Function Topology BordismB CFT LieAlgebra FarTopology.ConformalBlocks
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace LevelVacua

variable {S T : MarkedSurface} {m₁ m₂ n : ℕ}

variable {c : PointedCurve (S.union T) n} {v : Fin m₁ ⊕ Fin m₂ ≃ Fin n} {D : LevelData}

/-- The identification of modules of equal weights is the identity up to the equation. -/
theorem heq_moduleCast {w w' : D.Label} (h : w = w') (x : D.module w) :
    HEq x (moduleCast D h x) := by
  subst h
  rfl

variable {l : (S.union T).points → D.Label}
  {l₁ : S.points → D.Label} {l₂ : T.points → D.Label}
  (hl₁ : ∀ p, l (MarkedSurface.sumInl S T p) = l₁ p)
  (hl₂ : ∀ p, l (MarkedSurface.sumInr S T p) = l₂ p)

/-- **Products of vacua of the two restrictions are the vacua of a split curve.** -/
theorem exists_vacua_equiv_of_isSplit (hv : IsSplit c v) :
    ∃ E : vacua D hv.left l₁ ⊗[ℂ] vacua D hv.right l₂ ≃ₗ[ℂ] vacua D c l,
      ∀ φ ψ, (E (φ ⊗ₜ ψ)).1 = productForm D hl₁ hl₂ v (φ.1 ⊗ₜ ψ.1) := by
  unfold vacua
  let := Classical.decEq (PointIndex S m₁)
  let := Classical.decEq (PointIndex T m₂)
  let := Classical.decEq (PointIndex (S.union T) n)
  let g₁ : hv.left.complexStructure.Curve → c.complexStructure.Curve := fun y => Sum.inl y
  let g₂ : hv.right.complexStructure.Curve → c.complexStructure.Curve := fun y => Sum.inr y
  have hpt₁ : ∀ i, g₁ (hv.left.insertion.point i) =
      c.insertion.point (splitIndex S T v (.inl i)) := fun i => by
    rw [splitIndex_inl]
    exact (isPiece_inl S T).map_point hv.mem_range_inl_iff i
  have hpt₂ : ∀ i, g₂ (hv.right.insertion.point i) =
      c.insertion.point (splitIndex S T v (.inr i)) := fun i => by
    rw [splitIndex_inr]
    exact (isPiece_inr S T).map_point hv.mem_range_inr_iff i
  obtain ⟨E, hE⟩ := exists_dualAnnihilator_equiv_union D c.insertion hv.left.insertion
    hv.right.insertion (splitIndex S T v) (g₁ := g₁) (g₂ := g₂)
    ((isPiece_inl S T).mdifferentiable c.complexStructure)
    ((isPiece_inr S T).mdifferentiable c.complexStructure)
    Sum.inl_injective Sum.inr_injective isCompl_range_inl_range_inr hpt₁ hpt₂
    (fun i => by rw [splitIndex_inl]; exact .of_eq rfl)
    (fun i => by rw [splitIndex_inr]; exact .of_eq rfl)
    (pointWeight D l) (pointWeight D l₁) (pointWeight D l₂)
    (funext fun i => (pointWeight_splitIndex_inl hl₁ v i).symm)
    (funext fun i => (pointWeight_splitIndex_inr hl₂ v i).symm)
  refine ⟨E, fun φ ψ => PiTensorProduct.ext (MultilinearMap.ext fun w => ?_)⟩
  exact (hE φ ψ _ _ w (fun i => heq_moduleCast _ _) fun i => heq_moduleCast _ _).trans
    (productForm_tprod D hl₁ hl₂ v φ.1 ψ.1 w).symm

end LevelVacua

end
