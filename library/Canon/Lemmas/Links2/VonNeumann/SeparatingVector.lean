/-
A vector is separating for a von Neumann algebra exactly when it is cyclic for the commutant.
-/
import Canon.Lemmas.VonNeumann.TracialVector
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Separating vectors of a von Neumann algebra
-/

namespace Published2.SeparatingVector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The vectors `r ξ` with `r` in the commutant of `M`. -/
def orbit (M : VonNeumannAlgebra H) (ξ : H) : Submodule ℂ H where
  carrier := {v | ∃ r ∈ M.commutant, r ξ = v}
  add_mem' := by
    rintro _ _ ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
    exact ⟨r + s, add_mem hr hs, rfl⟩
  zero_mem' := ⟨0, zero_mem _, rfl⟩
  smul_mem' := by
    rintro c _ ⟨r, hr, rfl⟩
    exact ⟨c • r, M.commutant.toStarSubalgebra.smul_mem hr c, rfl⟩

/-- A vector is separating for a von Neumann algebra exactly when it is cyclic for the commutant. -/
theorem eq_zero_iff_dense (M : VonNeumannAlgebra H) (ξ : H) :
    (∀ x ∈ M, x ξ = 0 → x = 0) ↔ Dense {v : H | ∃ r ∈ M.commutant, r ξ = v} := by
  constructor
  · intro h
    let W := (orbit M ξ).topologicalClosure
    have : CompleteSpace W := (orbit M ξ).isClosed_topologicalClosure.completeSpace_coe
    have hW : W.starProjection ∈ M := by
      rw [VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection]
      intro y hy
      rw [Module.End.mem_invtSubmodule_iff_mapsTo, Submodule.range_starProjection]
      refine Set.MapsTo.closure ?_ y.continuous
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨y * r, mul_mem hy hr, rfl⟩
    have hξ : ξ ∈ W := subset_closure ⟨1, one_mem _, rfl⟩
    have h1 : 1 - W.starProjection = 0 := h _ (sub_mem (one_mem _) hW) (by
      rw [sub_apply, Submodule.starProjection_eq_self_iff.mpr hξ]
      exact sub_self ξ)
    have h2 : W = ⊤ := by
      rw [← Submodule.range_starProjection W, ← sub_eq_zero.mp h1]
      exact LinearMap.range_id
    exact dense_iff_closure_eq.mpr (congrArg ((↑) : Submodule ℂ H → Set H) h2)
  · intro h x hx
    exact TracialVector.IsCyclic.eq_zero_of_apply_eq_zero (P := M.commutant) h
      (by rwa [VonNeumannAlgebra.commutant_commutant])

end Published2.SeparatingVector
