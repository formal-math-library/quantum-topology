/-
Kernel and cokernel of operators between spaces of good sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.IndexCount

/-!
# Kernel and cokernel of realised maps

A linear map of good sections which is realised by a Fredholm operator has the kernel and the
cokernel of this operator, by finitely many good sections.

## Main result

* `FurtherProofs.InstantonKnot.WeakSpaces.Realises.exists_mem_kernel_cokernel`.
-/

open Set
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Submodule ℝ X} {P : WeakSpaces U E F} {D : X → X}
  {L : E →L[ℝ] F}

/-- Kernel and cokernel of a realised map, in the whole space. -/
theorem WeakSpaces.Realises.exists_mem_kernel_cokernel (h : P.Realises D L) (hL : IsFredholm L) :
    ∃ (k m : ℕ) (v : Fin k → X) (z : Fin m → X), (k : ℤ) - m = L.toLinearMap.index ∧
      LinearIndependent ℝ v ∧ (∀ j, v j ∈ U ∧ D (v j) = 0) ∧
      (∀ u ∈ U, D u = 0 → u ∈ Submodule.span ℝ (range v)) ∧ (∀ j, z j ∈ U) ∧
      ∀ y ∈ U, ∃! c : Fin m → ℝ, ∃ u ∈ U, D u + ∑ j, c j • z j = y := by
  obtain ⟨k, m, v, z, hk, hv, hv0, hs, hy⟩ := h.exists_kernel_cokernel hL
  refine ⟨k, m, fun j => v j, fun j => z j, hk, hv.map' U.subtype (Submodule.ker_subtype _),
    fun j => ⟨(v j).2, hv0 j⟩, fun u hu h0 => ?_, fun j => (z j).2, fun y hyU => ?_⟩
  · have h1 := Submodule.mem_map_of_mem (f := U.subtype) (hs ⟨u, hu⟩ h0)
    rwa [Submodule.map_span, ← range_comp] at h1
  · refine (existsUnique_congr fun c => ?_).1 (hy ⟨y, hyU⟩)
    have h1 : ((⟨y, hyU⟩ - ∑ j, c j • z j : U) : X) = y - ∑ j, c j • (z j : X) := by simp
    simp only [h1, eq_sub_iff_add_eq, Subtype.exists, exists_prop]

end FurtherProofs.InstantonKnot
