/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.KOrientedBundle

/-!
# Coordinates of the fibres of an equivariant vector bundle

A local trivialisation identifies a fibre, with the topology of a subspace of the total space, with
the space `ℝⁿ`.

## Main results

* `KTheory.EquivariantVectorBundle.exists_fibreCoordinates`: the coordinates.
-/

noncomputable section

open Bundle

namespace KTheory.EquivariantVectorBundle

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] (E : EquivariantVectorBundle G X)

/-- **Every fibre has coordinates**, which are continuous. -/
theorem exists_fibreCoordinates (x : X) : ∃ n, Nonempty (E.Fibre x ≃L[ℝ] (Fin n → ℝ)) := by
  obtain ⟨n, e, hx, he⟩ := E.exists_trivialization x
  have hs (w : Fin n → ℝ) : (e.toOpenPartialHomeomorph.symm (x, w)).1 = x := e.proj_symm_apply' hx
  have hm (w : Fin n → ℝ) : (⟨x, E.vector _ (hs w)⟩ : E.Total) =
      e.toOpenPartialHomeomorph.symm (x, w) := E.mk_vector _ _
  refine ⟨n, ⟨{ (he x hx).mk' _ with
    invFun := fun w => E.vector _ (hs w)
    left_inv := fun v => TotalSpace.mk_injective (F := ℝ) x ((hm _).trans ?_)
    right_inv := fun w => ?_
    continuous_toFun := ?_
    continuous_invFun := continuous_induced_rng.2 ?_ }⟩⟩
  · have hv : (⟨x, v⟩ : E.Total) ∈ e.source := e.mem_source.2 hx
    have h : (x, (e ⟨x, v⟩).2) = e ⟨x, v⟩ := Prod.ext (e.coe_fst hv).symm rfl
    exact (congrArg e.toOpenPartialHomeomorph.symm h).trans (e.left_inv hv)
  · exact (congrArg (fun z => (e z).2) (hm w)).trans (congrArg Prod.snd (e.apply_symm_apply' hx))
  · exact continuous_snd.comp (e.continuousOn_toFun.comp_continuous continuous_induced_dom
      fun v => e.mem_source.2 hx)
  · refine (e.continuousOn_invFun.comp_continuous (Continuous.prodMk_right x)
      fun w => e.mem_target.2 hx).congr fun w => (hm w).symm

end KTheory.EquivariantVectorBundle
