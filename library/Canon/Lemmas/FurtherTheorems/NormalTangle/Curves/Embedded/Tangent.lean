/-
The velocities of framed curves.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Embedded.Basic
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Completion

/-!
# The velocities of framed curves

## Main results

* `FurtherTheorems.FramedCurves.IsCubeTangle.exists_smul_cross`: the velocities of framed curves are
  the multiples of the cross product of the basis of the normal space.
-/

open scoped Manifold RealInnerProductSpace
open FieldTheoryResults.FramedCurves

namespace FurtherTheorems.FramedCurves

variable {k : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 1) W]
  {f : W → EuclideanSpace ℝ (Fin (k + 2))}
  {e : W → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- The vectors orthogonal to a hyperplane are multiples of the cross product of a basis. -/
theorem exists_eq_smul_cross {n : ℕ} {V : Fin n → EuclideanSpace ℝ (Fin (n + 1))}
    (hV : LinearIndependent ℝ V) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : ∀ j, ⟪V j, u⟫ = 0) :
    ∃ c : ℝ, u = c • cross V := by
  refine ⟨⟪cross V, u⟫ / ⟪cross V, cross V⟫, sub_eq_zero.1 (by_contra fun h0 => ?_)⟩
  refine inner_cross_ne_zero hV h0 (fun j => ?_) ?_
  · rw [inner_sub_left, real_inner_smul_left, inner_cross_apply, mul_zero, sub_zero,
      real_inner_comm, hu]
  · rw [inner_sub_right, real_inner_smul_right,
      div_mul_cancel₀ _ (real_inner_self_pos.2 (cross_ne_zero hV)).ne', sub_self]

/-- The velocities of framed curves are multiples of the cross product of the basis of the normal
space. -/
theorem IsCubeTangle.exists_smul_cross (h : IsCubeTangle f e) (w : W) (v : TangentSpace (𝓡∂ 1) w) :
    ∃ c : ℝ, mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) f w v = c • cross (e w) :=
  exists_eq_smul_cross (h.linearIndependent w) (h.inner_eq_zero w v)

end FurtherTheorems.FramedCurves
