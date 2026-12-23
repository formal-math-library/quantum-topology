/-
Definitions and first lemmas: complex structures on the plane of a covector.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-!
# Complex structures on the plane of a covector: definitions and first lemmas
-/

open Module Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace GaugeAnalysis.Plane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The covector and the skew pairing are those of a contact form at a point. -/
structure IsContactPair (a : E →L[ℝ] ℝ) (η : E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  self : ∀ v, η v v = 0
  nondeg : ∀ u, a u = 0 → (∀ w, η u w = 0) → u = 0
  exists_reeb : ∃ R, a R = 1 ∧ ∀ w, η R w = 0

/-- The pairing `(v, u) ↦ η (v, u) + a v a u`, as a map to the dual. -/
def pairing (a : E →L[ℝ] ℝ) (η : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  η.flip + a.smulRight a

variable {a : E →L[ℝ] ℝ} {η : E →L[ℝ] E →L[ℝ] ℝ} {D : E →L[ℝ] V}

omit [FiniteDimensional ℝ E] in
/-- The pairing evaluated on two vectors. -/
theorem pairing_apply (u v : E) : pairing a η u v = η v u + a u * a v := by
  simp [pairing]

omit [FiniteDimensional ℝ E] in
/-- A pairing that vanishes on the diagonal is skew. -/
theorem IsContactPair.skew (h : IsContactPair a η) (u v : E) : η u v = -η v u := by
  have h1 := h.self (u + v)
  simp only [map_add, add_apply, h.self, zero_add, add_zero] at h1
  linarith

/-- The pairing is invertible. -/
theorem IsContactPair.isInvertible (h : IsContactPair a η) : (pairing a η).IsInvertible := by
  obtain ⟨R, hR, hη⟩ := h.exists_reeb
  have hinj : Function.Injective (pairing a η) := by
    refine (injective_iff_map_eq_zero (pairing a η).toLinearMap).2 fun u hu => ?_
    have hu' : ∀ v, η v u + a u * a v = 0 := fun v => by
      rw [← pairing_apply]
      exact ContinuousLinearMap.ext_iff.1 hu v
    have ha : a u = 0 := by simpa [hR, hη u] using hu' R
    exact h.nondeg u ha fun w => by
      have := hu' w
      rw [ha, zero_mul, add_zero] at this
      rw [h.skew, this, neg_zero]
  have hrank : finrank ℝ E = finrank ℝ (E →L[ℝ] ℝ) :=
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq).symm.trans
      (Subspace.dual_finrank_eq) |>.symm
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (pairing a η).toLinearMap hinj
    hrank).toContinuousLinearEquiv, rfl⟩

end GaugeAnalysis.Plane

end
