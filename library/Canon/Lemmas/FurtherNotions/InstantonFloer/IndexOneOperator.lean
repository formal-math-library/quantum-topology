/-
Operators of index one on the decaying sections over a cylinder.
-/
import Canon.InstantonFloer.Closed.Complex

/-!
# Operators of index one

A trajectory has index one when its linearised operator has, on the exponentially decaying sections.
The property makes sense for every operator on the paths of pairs and is carried by the linear
equivalences which keep these sections.

## Main definitions

* `FurtherNotions.InstantonFloer.IsIndexOneOperator e D`: the operator `D` has index one.

## Main results

* `FurtherNotions.InstantonFloer.IsIndexOneOperator.congr`: intertwined operators.
-/

open scoped Manifold ContDiff
open Set InstantonFloer.Closed

namespace FurtherNotions.InstantonFloer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {D D' : PairPath M → PairPath M}

variable (e) in
/-- The operator `D` has Fredholm index one on the exponentially decaying sections: its kernel and
its cokernel have finite dimension, and the first exceeds the second by one. -/
def IsIndexOneOperator (D : PairPath M → PairPath M) : Prop :=
  ∃ (m : ℕ) (v : Fin (m + 1) → PairPath M) (z : Fin m → PairPath M),
    LinearIndependent ℝ v ∧ (∀ j, v j ∈ sections e ∧ D (v j) = 0) ∧
      (∀ u ∈ sections e, D u = 0 → u ∈ Submodule.span ℝ (range v)) ∧
      (∀ j, z j ∈ sections e) ∧
      ∀ w ∈ sections e, ∃! c : Fin m → ℝ, ∃ u ∈ sections e, D u + ∑ j, c j • z j = w

/-- A linear equivalence of the paths of pairs which keeps the decaying sections carries index one
from an operator to the one with which it is intertwined. -/
theorem IsIndexOneOperator.congr (h : IsIndexOneOperator e D) (C : PairPath M ≃ₗ[ℝ] PairPath M)
    (hC : ∀ u ∈ sections e, C u ∈ sections e) (hC' : ∀ u ∈ sections e, C.symm u ∈ sections e)
    (hD : ∀ u ∈ sections e, D' (C u) = C (D u)) : IsIndexOneOperator e D' := by
  obtain ⟨m, v, z, hli, hv, hker, hz, hsol⟩ := h
  have hop : ∀ u ∈ sections e, D' u = C (D (C.symm u)) := fun u hu => by
    simpa using hD _ (hC' u hu)
  refine ⟨m, fun j => C (v j), fun j => C (z j), hli.map' C.toLinearMap C.ker, fun j =>
    ⟨hC _ (hv j).1, ?_⟩, fun u hu h0 => ?_, fun j => hC _ (hz j), fun w hw => ?_⟩
  · rw [hop _ (hC _ (hv j).1), C.symm_apply_apply, (hv j).2, map_zero]
  · rw [hop u hu, C.map_eq_zero_iff] at h0
    have h' := Submodule.mem_map_of_mem (f := C.toLinearMap) (hker _ (hC' u hu) h0)
    rw [Submodule.map_span, ← range_comp] at h'
    simpa [Function.comp_def] using h'
  · obtain ⟨c, ⟨u, hu, huc⟩, hc⟩ := hsol _ (hC' w hw)
    refine ⟨c, ⟨C u, hC u hu, ?_⟩, fun c' hc' => hc c' ?_⟩
    · rw [hop _ (hC u hu), C.symm_apply_apply, ← C.apply_symm_apply w, ← huc]
      simp [map_add, map_sum, map_smul]
    · obtain ⟨u', hu', huc'⟩ := hc'
      refine ⟨C.symm u', hC' u' hu', C.injective ?_⟩
      rw [C.apply_symm_apply, ← huc', hop u' hu']
      simp [map_add, map_sum, map_smul]

end FurtherNotions.InstantonFloer
