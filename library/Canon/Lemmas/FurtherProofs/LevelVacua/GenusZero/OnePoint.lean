/-
The vacua of a simple Lie algebra at one point of a surface of genus zero.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Propagation.Blocks

/-!
# One point in genus zero

On a compact connected Riemann surface without holomorphic forms, one point with a weight other than
`0` has no vacua, and for the weight `0` a form is given by its value at the highest vector.

## Main results

* `LevelVacua.eq_bot_of_unique`.
* `LevelVacua.exists_equiv_of_unique`.
-/

noncomputable section

open scoped Manifold ContDiff
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable (D : LevelData) {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [CompactSpace X] [ConnectedSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
  (hX : RiemannSurface.holomorphicOneForms X = ⊥) (P : InsertionData X ι) (lab : ι → D.Label)

include hX

/-- **One point in genus zero, weight not `0`**: there are no vacua. -/
theorem eq_bot_of_unique (hne : (lab default).1 ≠ 0) :
    conformalBlocks P (fun i => D.rep (lab i)) = ⊥ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have h := D.isIntegrable (lab default)
  exact conformalBlocks_eq_bot_of_unique hX P (v := D.highestVector (lab default))
    (fun r hr x => h.pos r x fun k hk => hr k (by omega)) (Nat.cast_ne_zero.2 hi) (h.weight i)
    (eq_top_of_loop_apply_mem D _)

/-- **One point in genus zero, weight `0`**: the value at the highest vector identifies the vacua
with `ℂ`. -/
theorem exists_equiv_of_unique (h0 : (lab default).1 = 0) :
    ∃ e : conformalBlocks P (fun i => D.rep (lab i)) ≃ₗ[ℂ] ℂ,
      ∀ ψ, e ψ = ψ.1 (PiTensorProduct.tprod ℂ fun i => D.highestVector (lab i)) := by
  obtain ⟨e, he⟩ := CFT.Propagation.exists_conformalBlocks_equiv_of_unique
    (ρ := fun i => D.rep (lab i)) hX P D.datum.E_lie_E_lie D.datum.form_E_E
    (op_highestVector_eq_zero h0) (eq_top_of_loop_apply_mem D _)
    fun N _ _ π u hu hk => exists_hom_of_weight_zero h0 π hu hk
  refine ⟨e, fun ψ => (he ψ).trans (congrArg (fun v => ψ.1 (PiTensorProduct.tprod ℂ v)) ?_)⟩
  funext i
  obtain rfl : i = default := Unique.eq_default i
  exact uniqueElim_default _

end LevelVacua

end
