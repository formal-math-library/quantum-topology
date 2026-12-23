/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.KOrientedBundle.Product
import Canon.Lemmas.KTheory.ThomClass.FibreCoordinates

/-!
# Equivariant vector bundles over a point

The equivariant real vector bundles over a one-point space are the finite-dimensional real
representations of the group.

## Main results

* `KTheory.exists_equivariantVectorBundle_iff`
-/

open Topology

namespace KTheory

/-- **Equivariant vector bundles over a point.** Let the topological group `G` act on a real vector
space `V` with a topology. Then `V` is the total space of an equivariant vector bundle over a
one-point space exactly when it is a finite-dimensional representation of `G`: its topology is the
one of `ℝⁿ`, and the action is continuous and linear. -/
theorem exists_equivariantVectorBundle_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [MulAction G V] :
    (∃ (E : EquivariantVectorBundle G PUnit.{1}) (f : E.Total ≃ₜ V),
      (∀ (g : G) t, f (g • t) = g • f t) ∧ ∀ x, IsLinearMap ℝ fun v : E.Fibre x => f ⟨x, v⟩) ↔
    (∃ n, Nonempty (V ≃L[ℝ] (Fin n → ℝ))) ∧ ContinuousSMul G V ∧
      ∀ g : G, IsLinearMap ℝ fun v : V => g • v := by
  constructor
  · rintro ⟨E, f, hf, hl⟩
    have hs : ∀ v, f ⟨.unit, (f.symm v).2⟩ = v := f.apply_symm_apply
    let e : E.Fibre .unit ≃L[ℝ] V :=
      { (hl .unit).mk' _ with
        invFun := fun v => (f.symm v).2
        left_inv := fun v => Bundle.TotalSpace.mk_injective (F := ℝ) _ (f.symm_apply_apply _)
        right_inv := hs
        continuous_toFun := f.continuous.comp continuous_induced_dom
        continuous_invFun := continuous_induced_rng.2 f.symm.continuous }
    refine ⟨(E.exists_fibreCoordinates .unit).imp fun n ⟨c⟩ => ⟨e.symm.trans c⟩,
      f.symm.isInducing.continuousSMul continuous_id fun {g v} => f.symm_apply_eq.2 ?_, fun g => ?_⟩
    · rw [hf, f.apply_symm_apply, id]
    · obtain ⟨L, hL⟩ := E.exists_linearMap_smul g .unit
      have h : (fun v : V => g • v) = fun v => e (L (e.symm v)) := funext fun v =>
        (congrArg (g • ·) (hs v).symm).trans ((hf g _).symm.trans (congrArg f (hL _)))
      exact h ▸ (e.toLinearMap ∘ₗ L ∘ₗ e.symm.toLinearMap).isLinear
  · rintro ⟨⟨n, ⟨e⟩⟩, _, hl⟩
    have : IsTopologicalAddGroup V := e.toHomeomorph.isInducing.topologicalAddGroup e
    have : ContinuousSMul ℝ V :=
      e.toHomeomorph.isInducing.continuousSMul continuous_id (map_smul e _ _)
    have : T2Space V := e.toHomeomorph.isEmbedding.t2Space
    exact ⟨.product _ e.toLinearEquiv.symm.finiteDimensional fun g => ⟨(hl g).mk' _, fun _ => rfl⟩,
      (EquivariantVectorBundle.productHomeomorph _ _ _).trans (.punitProd V), fun _ _ => rfl,
      fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

end KTheory
