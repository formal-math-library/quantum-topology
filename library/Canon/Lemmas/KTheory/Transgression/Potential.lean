/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.LoopValues

/-!
# Potentials of one-cocycles of a product

A singular one-cocycle of a product `Z × W` with a path connected space `W` that vanishes on paths
in `Z × {w₀}` and on the loops at `w₀` in each `{z} × W` is the difference of the values of a
function at the ends of paths.

## Main results

* `Supplements.map_arc_square`: the values of a cocycle on the sides of a square.
* `Supplements.exists_potential`: the function.
-/

open AlgebraicTopology CategoryTheory Opposite Simplicial SingularCochain SingularSimplex

noncomputable section

namespace Supplements

universe u

variable {X Z W : Type u} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace W] {A : Type*}
  [AddCommGroup A]

/-- The two ways around a square have equal values. -/
theorem map_arc_square {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A} (hφ : φ ∈ oneCocycles X A)
    (F : C(unitInterval × unitInterval, X)) :
    φ (arc ⟨fun t => F (t, 0), by fun_prop⟩) + φ (arc ⟨fun t => F (1, t), by fun_prop⟩) =
      φ (arc ⟨fun t => F (0, t), by fun_prop⟩) + φ (arc ⟨fun t => F (t, 1), by fun_prop⟩) :=
  (map_arc_diagonal hφ F).symm.trans (map_arc_diagonal hφ (F.comp ⟨Prod.swap, continuous_swap⟩))

/-- **The potential** of a cocycle of a product that vanishes along one factor and on loops in the
other. -/
theorem exists_potential [PathConnectedSpace W]
    {D : (TopCat.toSSet.obj (TopCat.of (Z × W))) _⦋1⦌ → A} (hD : D ∈ oneCocycles (Z × W) A) (w₀ : W)
    (h₁ : ∀ z : C(unitInterval, Z), D (arc (z.prodMk (.const _ w₀))) = 0)
    (h₂ : ∀ (z : Z) (w : Path w₀ w₀),
      D (arc ((ContinuousMap.const _ z).prodMk w.toContinuousMap)) = 0) :
    ∃ E : Z × W → A, (∀ z, E (z, w₀) = 0) ∧
      ∀ f : C(unitInterval, Z × W), D (arc f) = E (f 1) - E (f 0) := by
  let p : ∀ w : W, Path w₀ w := fun w => PathConnectedSpace.somePath w₀ w
  let E : Z × W → A := fun q => D (ofPath ((Path.refl q.1).prod (p q.2)))
  have hp : ∀ (z : Z) {w w' : W} (γ : Path w w'),
      arc ((ContinuousMap.const _ z).prodMk γ.toContinuousMap) = ofPath ((Path.refl z).prod γ) :=
    fun z _ _ γ => arc_toContinuousMap ((Path.refl z).prod γ)
  have key : ∀ (z : Z) {w w' : W} (γ : Path w w'),
      D (ofPath ((Path.refl z).prod γ)) = E (z, w') - E (z, w) := fun z w w' γ => by
    have h := h₂ z (((p w).trans γ).trans (p w').symm)
    have e : (Path.refl z).prod (((p w).trans γ).trans (p w').symm) =
        (((Path.refl z).prod (p w)).trans ((Path.refl z).prod γ)).trans
          ((Path.refl z).prod (p w')).symm := by
      have e₀ : ((Path.refl z).prod (p w')).symm = (Path.refl z).prod (p w').symm := rfl
      rw [e₀, Path.trans_prod_eq_prod_trans, Path.trans_prod_eq_prod_trans, Path.refl_trans_refl,
        Path.refl_trans_refl]
    rw [hp, e, map_ofPath_trans hD, map_ofPath_trans hD, map_ofPath_symm hD] at h
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← h]
    abel
  refine ⟨E, fun z => (congrArg D (hp z (p w₀))).symm.trans (h₂ z (p w₀)), fun f => ?_⟩
  have e₁ := map_arc_diagonal hD
    (⟨fun q => ((f q.1).1, (f q.2).2), by fun_prop⟩ : C(unitInterval × unitInterval, Z × W))
  have e₂ := map_arc_square hD (⟨fun q => ((f q.1).1, p (f 0).2 q.2), by fun_prop⟩ :
    C(unitInterval × unitInterval, Z × W))
  have e₃ : (⟨fun t => ((f t).1, p (f 0).2 0), by fun_prop⟩ : C(unitInterval, Z × W)) =
      (ContinuousMap.fst.comp f).prodMk (.const _ w₀) :=
    ContinuousMap.ext fun t => Prod.ext rfl (p (f 0).2).source
  have e₄ : (⟨fun t => ((f t).1, p (f 0).2 1), by fun_prop⟩ : C(unitInterval, Z × W)) =
      ⟨fun t => ((f t).1, (f 0).2), by fun_prop⟩ :=
    ContinuousMap.ext fun t => Prod.ext rfl (p (f 0).2).target
  have e₅ := key (f 1).1 (⟨⟨fun t => (f t).2, by fun_prop⟩, rfl, rfl⟩ : Path (f 0).2 (f 1).2)
  rw [← hp] at e₅
  have e₂ : D (arc ⟨fun t => ((f t).1, p (f 0).2 0), by fun_prop⟩) +
        D (arc ((ContinuousMap.const _ (f 1).1).prodMk (p (f 0).2).toContinuousMap)) =
      D (arc ((ContinuousMap.const _ (f 0).1).prodMk (p (f 0).2).toContinuousMap)) +
        D (arc ⟨fun t => ((f t).1, p (f 0).2 1), by fun_prop⟩) := e₂
  rw [e₃, h₁, zero_add, e₄, hp, hp] at e₂
  have e₈ : D (arc ⟨fun t => ((f t).1, (f 0).2), by fun_prop⟩) =
      E ((f 1).1, (f 0).2) - E (f 0) := eq_sub_of_add_eq' e₂.symm
  exact e₁.trans ((congrArg₂ (· + ·) e₈ e₅).trans (by abel))

end Supplements
