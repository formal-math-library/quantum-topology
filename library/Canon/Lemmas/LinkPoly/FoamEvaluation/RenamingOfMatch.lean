/-
Bijections of the plane through given points.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamRename
import Mathlib.Logic.Equiv.Fintype

/-!
# Bijections of the plane through given points

* `GlFoam.exists_equiv_comp_eq`: two finite families of points that agree in the same way differ
  by a bijection of the plane.
-/

namespace GlFoam

/-- Two finite families of points that agree in the same way differ by a bijection of the
plane. -/
theorem exists_equiv_comp_eq {ι : Type*} [Finite ι] (pt pt' : ι → ℝ × ℝ)
    (h : ∀ i j, pt i = pt j ↔ pt' i = pt' j) : ∃ π : ℝ × ℝ ≃ ℝ × ℝ, ∀ i, π (pt i) = pt' i := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (Subtype.val : Set.range pt → ℝ × ℝ)
    (pt' ∘ Set.rangeSplitting pt) Subtype.val_injective fun x y hxy => Subtype.ext <| by
      rw [← Set.apply_rangeSplitting pt x, ← Set.apply_rangeSplitting pt y]
      exact (h _ _).2 hxy
  exact ⟨π, fun i => (hπ ⟨pt i, i, rfl⟩).trans ((h _ _).1 (Set.apply_rangeSplitting pt _))⟩

end GlFoam
